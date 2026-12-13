import ChaplyginBlowup.SlabSpatialWeakPullbackC1
import ChaplyginBlowup.SlabOrderedSpatialCoefficientsC1
import ChaplyginBlowup.SlabSpatialWeakPullback
import ChaplyginBlowup.SpatialWeakOperator
import ChaplyginBlowup.OrderedJetProduct
import ChaplyginBlowup.SlabOrderedSpatialCoefficients

/-! The order-n chain rule differentiates the first Jacobian at most
n - 1 times. This is the qualitative pullback used with finite Sobolev
flow data, where one more bounded displacement derivative is unavailable. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 15500000 in
private theorem exists_slabPullback_spatialJets_predecessor {T : ℝ}
    (X : ℝ → Space ≃ₜ Space) (P : SlabEndomorphism T)
    (hP : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P u t x = u t (X t x))
    (hX : ∀ᵐ t ∂timeMeasure T,
      ContDiff ℝ ∞ (X t : Space → Space) ∧ ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det) :
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((fderiv ℝ (X z.1 : Space → Space) z.2) e i) • ContinuousLinearMap.id ℝ Space
    ∀ (hA : ∀ e i, MemLp (A e i) ⊤ (labelSlabMeasure T))
      (B : Space → Fin 3 → List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T),
    (∀ e i, B e i [] = spaceFirstSlabMultiplier (hA e i)) →
    ∀ n : ℕ, (∀ e i (l : List Space), l.length+1 < n →
      ∀ d w, Tendsto (fun k => spatialDifferenceCommutator d (differenceStep k) (B e i l) w)
      atTop (𝓝 (B e i (d::l) w))) →
    ∀ (u : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo n u →
    ∃ v : List Space → spaceFirstL2 T,
      v [] = slabSpatialSlices T (P ((slabSpatialSlices T).symm (u []))) ∧
      HasSpatialWeakDerivativesTo n v := by
  intro A hA B hB n
  let S := slabSpatialSlices T
  let Q (w : spaceFirstL2 T) := S (P (S.symm w))
  have hFirst {u : List Space → spaceFirstL2 T} (hu : HasSpatialWeakDerivativesTo 1 u) (e : Space) :
      IsSpatialWeakDerivative e (Q (u [])) (∑ i : Fin 3, B e i [] (Q (u [axis i]))) := by
    let a := S.symm (u [])
    let d (i : Fin 3) := S.symm (u [axis i])
    have hD (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative (axis i) (a t) (d i t) := by
      apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
      have h := hu [] (axis i) (by simp)
      simpa only [a,d,S,LinearIsometryEquiv.apply_symm_apply] using h
    let N (i : Fin 3) := lpNorm (A e i) ⊤ (labelSlabMeasure T)
    let M := ∑ i : Fin 3, N i
    have hN (i : Fin 3) : 0 ≤ N i := lpNorm_nonneg
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hN i
    have hBd (i : Fin 3) : ∀ᵐ z ∂labelSlabMeasure T, ‖A e i z‖ ≤ M :=
      (ae_le_lpNorm_exponent_top (hA e i)).mono fun _ hi =>
        hi.trans (Finset.single_le_sum (fun j _ => hN j) (Finset.mem_univ i))
    obtain ⟨w,hw,_,hW,_⟩ := exists_slabSpatialWeakDerivative_pullback X P hP hX e a d
      hD (hA e) hM hBd
    simp only [hB]
    rw [hW] at hw
    exact hw
  induction n with
  | zero =>
    intro _ u _
    exact ⟨fun l => Q (u l),rfl,fun l e h => (Nat.not_lt_zero l.length h).elim⟩
  | succ n ih =>
    intro hReg u hu
    have hA' : HasSpatialWeakDerivativesTo 1 u :=
      fun l e hl => hu l e (hl.trans_le (Nat.succ_le_succ (Nat.zero_le n)))
    have hShift (i : Fin 3) : HasSpatialWeakDerivativesTo n (fun l => u (l++[axis i])) := by
      intro l e hl
      apply hu (l++[axis i]) e
      simp only [List.length_append,List.length_singleton]
      omega
    have hTail : ∀ i : Fin 3, ∃ Qᵢ : List Space → spaceFirstL2 T,
        Qᵢ [] = Q (u [axis i]) ∧ HasSpatialWeakDerivativesTo n Qᵢ :=
      fun i => ih (fun e j l hl => hReg e j l (hl.trans (Nat.lt_succ_self n)))
        (fun l => u (l++[axis i])) (hShift i)
    choose U hU hDer using hTail
    let D (e : Space) (l : List Space) := ∑ i : Fin 3, orderedJetProduct (B e i) (U i) l
    have hD₀ (e : Space) : D e [] = ∑ i : Fin 3, B e i [] (Q (u [axis i])) := by
      simp only [D,orderedJetProduct_nil,hU]
    have hD (e : Space) : HasSpatialWeakDerivativesTo n (D e) := by
      intro l d hl
      have hEach (i : Fin 3) : IsSpatialWeakDerivative d (orderedJetProduct (B e i) (U i) l)
          (orderedJetProduct (B e i) (U i) (d::l)) := by
        apply orderedJetProduct_weakDerivative (B e i) (U i) l d d
        intro p hp
        have hLen := derivativePartitions_length hp
        have h := hDer i p.2 d (by omega)
        rw [add_comm]
        exact h.operator_of_commutator (B e i p.1) (B e i (d::p.1))
          (hReg e i p.1 (by omega) d (U i p.2))
      intro φ
      change inner ℝ (∑ i : Fin 3, orderedJetProduct (B e i) (U i) (d::l)) (spatialTestL2 φ) =
        -inner ℝ (∑ i : Fin 3, orderedJetProduct (B e i) (U i) l)
          (spatialTestL2 (TestFunction.lineDerivCLM ℝ d φ))
      rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hEach i φ
    let v (l : List Space) := match l.reverse with
      | [] => Q (u [])
      | e::r => D e r.reverse
    have hv (e : Space) (l : List Space) : v (l++[e]) = D e l := by
      simp [v,List.reverse_append]
    refine ⟨v,rfl,?_⟩
    intro l d hl
    rcases List.eq_nil_or_concat' l with rfl | ⟨ls,e,rfl⟩
    · change IsSpatialWeakDerivative d (Q (u [])) (v ([]++[d]))
      rw [hv,hD₀]
      exact hFirst hA' d
    · change IsSpatialWeakDerivative d (v (ls++[e])) (v ((d::ls)++[e]))
      rw [hv e ls,hv e (d::ls)]
      have ht : ls.length < n := by
        simp only [List.length_append,List.length_singleton] at hl
        omega
      exact hD e ls d ht

set_option maxHeartbeats 15000000 in
theorem exists_finite_slabPullback_spatialJets_of_C1 {T : ℝ} (n : ℕ)
    (X : ℝ → Space ≃ₜ Space)
    (hX : ∀ z ∈ (slabInterior T : Set SpaceTime), DifferentiableAt ℝ (fun z : SpaceTime => X z.1 z.2) z)
    (hXm : Measurable (fun z : SpaceTime => X z.1 z.2))
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (X t : Space → Space))
    {m : ℝ} (hm : 0 < m)
    (hLow : ∀ t ∈ Ioo 0 T, ∀ a, m ≤ (Piola.jacobian (X t : Space → Space) a).det)
    (hInv : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ a, 0 < (fderiv ℝ ((X t).symm : Space → Space) a).det) :
    let S : Set SpaceTime := slabInterior T
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian (fun w : SpaceTime => X w.1 w.2) z) e i) • ContinuousLinearMap.id ℝ Space
    let d (e : Space) (i : Fin 3) (l : List Space) :=
      orderedDerivative (l.map fun a => ((0,a) : SpaceTime)) (A e i)
    (∀ e i l, ContDiffOn ℝ 1 (d e i l) S) →
    (∀ e i (l : List Space), l.length ≤ n-1 → ∃ C : ℝ≥0, ∀ z ∈ S, ‖d e i l z‖ ≤ C) →
    (∀ e i (l : List Space), l.length < n-1 → ∃ C : ℝ≥0, ∀ z ∈ S,
      ‖(fderiv ℝ (d e i l) z).comp (inr ℝ ℝ Space)‖ ≤ C) →
    ∃ P : SlabEndomorphism T, ‖P‖ ≤ Real.sqrt (m⁻¹) ∧
      (∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        P u t a = u t (X t a)) ∧
      ∀ (u : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo n u →
        ∃ v : List Space → spaceFirstL2 T,
          v [] = slabSpatialSlices T (P ((slabSpatialSlices T).symm (u []))) ∧
          HasSpatialWeakDerivativesTo n v := by
  intro S A d hWord hBound hSlope
  obtain ⟨P,hP,hRep⟩ := exists_slabTimeSlicePullback_of_spatialSlices X hX hXm hXs hm hLow
  have hFlow : ∀ᵐ t ∂timeMeasure T,
      ContDiff ℝ ∞ (X t : Space → Space) ∧ ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
        ∀ a, 0 < (fderiv ℝ ((X t).symm : Space → Space) a).det :=
    (ae_timeInterior T).mono fun t ht => ⟨hXs t ht,hInv t ht⟩
  have hC (e : Space) (i : Fin 3) :=
    exists_orderedSpatialSlabCoefficients_of_C1 (n-1) (F := A e i) (hWord e i) (hBound e i) (hSlope e i)
  choose C hCeq hCmeas hCMem hCder using hC
  have hB (e : Space) (i : Fin 3) := exists_slabCoefficientDerivativeMultipliers (n-1) (C e i)
    (hCMem e i) (fun l _ => hCmeas e i l) (hCder e i)
  choose B hB₀ hBder using hB
  have hAeq (e : Space) (i : Fin 3) : C e i [] =ᵐ[labelSlabMeasure T] A e i := by
    change C e i [] =ᵐ[(timeMeasure T).prod (volume : Measure Space)] A e i
    rw [← slabVolume_eq_prod T]
    exact (ae_restrict_mem (isOpen_Ioo.prod isOpen_univ).measurableSet).mono
      (fun z hz => hCeq e i [] hz)
  have hAMem (e : Space) (i : Fin 3) : MemLp (A e i) ⊤ (labelSlabMeasure T) :=
    (memLp_congr_ae (hAeq e i)).mp (hCMem e i [] (Nat.zero_le (n-1)))
  have hBrep (e : Space) (i : Fin 3) : B e i [] = spaceFirstSlabMultiplier (hAMem e i) := by
    rw [hB₀ e i [] (Nat.zero_le (n-1))]
    apply ContinuousLinearMap.ext
    intro w
    let L := spaceFirstSlabEquiv T
    let u := L.symm w
    change L (boundedL2Multiplier (hCMem e i [] (Nat.zero_le (n-1))) u) =
      L (boundedL2Multiplier (hAMem e i) u)
    apply congrArg L
    apply Lp.ext
    filter_upwards [boundedL2Multiplier_ae (hCMem e i [] (Nat.zero_le (n-1))) u,
      boundedL2Multiplier_ae (hAMem e i) u,hAeq e i] with z h₁ h₂ hz
    rw [h₁,h₂,hz]
  exact ⟨P,hP,hRep,exists_slabPullback_spatialJets_predecessor X P hRep hFlow hAMem B hBrep n
    (fun e i l hl => hBder e i l (by omega))⟩

end ChaplyginBlowup.Acoustic
