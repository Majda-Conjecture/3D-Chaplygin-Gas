import ChaplyginBlowup.JacobiEulerianKinematicsTrace
import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.PiolaPhysicalSourceReadout

/-! The tame time-continuous Sobolev estimates for the matrix product
in the fixed Piola right hand side. Both orders use the same product
trace supplied by the projected equation. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 14500000 in
theorem exists_jacobiMatrixTrace_Sobolev_twoOrders :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T) {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (A : Icc (0:ℝ) T → Space → Space →L[ℝ] Space) (hA : ∀ t, ContDiff ℝ ∞ (A t))
      (Afar : Space →L[ℝ] Space) (s : List Space → ℝ)
      (hs : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ s l),
    ∀ (S Q : List Space → Trace T SpatialL2),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    (∀ l : List Space, l.length ≤ m → ∀ t,
      let M := spatialOrderedMultiplier (hA t) s (hs t)
      Q l t = M [] (S l t)+spatialWeakCommutator M (fun j => S j t) l) →
    let E := EuclideanSpace.basisFun (Fin 3) ℝ
    let a (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries E (A t x-Afar))
    (∀ t l, l.length ≤ m → MemLp (a t l) 2 (volume : Measure Space)) →
    ∀ {B₀ A₀ A₁ : ℝ}, 0 ≤ B₀ → 0 < A₀ → 0 ≤ A₁ →
    (∀ I : List (Fin 3), I.length ≤ b → s (I.map axis) ≤ B₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ b → lpNorm (a t (I.map axis)) 2 volume ≤ A₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ m → lpNorm (a t (I.map axis)) 2 volume ≤ A₁) →
    let U (k : ℕ) := ‖spatialSobolevTraceSize S k‖
    ‖spatialSobolevTraceSize Q b‖ ≤ (2:ℝ)^b*((1+(2:ℝ)^b)*B₀*U b) ∧
    ‖spatialSobolevTraceSize Q m‖ ≤ (2:ℝ)^m*((2+(2:ℝ)^b)*B₀*U m+
      (2:ℝ)^m*C*(A₁*U b+A₀*U m)) := by
  obtain ⟨C,hC,hMatrix⟩ := exists_tame_jacobiMatrixTraceWord_bound
  refine ⟨C,hC,?_⟩
  intro T hT b m hb hbm A hA Afar s hs S Q hS hProduct E a hMem B₀ A₀ A₁ hB₀ hA₀ hA₁ hsBound hAlo hAhi U
  have hU (k : ℕ) : 0 ≤ U k := norm_nonneg _
  have hs₀ : 0 ≤ s [] := (norm_nonneg _).trans (hs (⟨0,le_rfl,hT⟩ : Icc (0:ℝ) T) [] 0)
  have hSB : s [] ≤ B₀ := hsBound [] (by simp)
  have hUword (k : ℕ) (I : List (Fin 3)) (hI : I.length ≤ k) : ‖S (I.map axis)‖ ≤ U k := by
    simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize S hI I.get
  have hMax (t : Icc (0:ℝ) T) {j k : ℕ} (hj : j ≤ k) :
      spatialWordMaximum (fun l => S l t) j ≤ U k := by
    apply sup'_le
    intro w _
    exact ((S ((List.ofFn w).map axis)).norm_coe_le_norm t).trans
      (norm_coordinate_traceWord_le_sobolevTraceSize S hj w)
  let V₀ := (1+(2:ℝ)^b)*B₀*U b
  let V₁ := (2+(2:ℝ)^b)*B₀*U m+(2:ℝ)^m*C*(A₁*U b+A₀*U m)
  have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; exact mul_nonneg (by positivity) (hU b)
  have hV₁ : 0 ≤ V₁ := by
    have hb' := hU b
    have hm' := hU m
    dsimp only [V₁]
    positivity
  have hLo (I : List (Fin 3)) (hI : I.length ≤ b) : ‖Q (I.map axis)‖ ≤ V₀ := by
    apply (ContinuousMap.norm_le _ hV₀).mpr
    intro t
    let M := spatialOrderedMultiplier (hA t) s (hs t)
    let l := I.map axis
    have hl : l.length ≤ m := by simpa only [l,List.length_map] using hI.trans hbm
    have hLead : ‖M [] (S l t)‖ ≤ B₀*U b :=
      ((M []).le_of_opNorm_le ((spatialOrderedMultiplier_norm_le (hA t) s (hs t) []).trans hSB) _).trans
        (mul_le_mul_of_nonneg_left (((S l).norm_coe_le_norm t).trans (hUword b I hI)) hB₀)
    have hR := norm_spatialWeakCommutator_le_of_operatorBound M (fun j => S j t) I hB₀ (hU b)
      (fun J _ hJ => (spatialOrderedMultiplier_norm_le (hA t) s (hs t) (J.map axis)).trans (hsBound J (hJ.trans hI)))
      (fun j hj => hMax t (hj.le.trans hI))
    change ‖Q l t‖ ≤ V₀
    rw [hProduct l hl t]
    calc
      _ ≤ B₀*U b+(2:ℝ)^I.length*B₀*U b := (norm_add_le _ _).trans (add_le_add hLead hR)
      _ ≤ B₀*U b+(2:ℝ)^b*B₀*U b := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hI) hB₀) (hU b))
      _ = _ := by dsimp only [V₀]; ring
  have hHi (I : List (Fin 3)) (hI : I.length ≤ m) : ‖Q (I.map axis)‖ ≤ V₁ := by
    by_cases hIb : I.length ≤ b
    · have hMono := norm_spatialSobolevTraceSize_monotone S hbm
      have hBudget : V₀ ≤ (1+(2:ℝ)^b)*B₀*U m :=
        mul_le_mul_of_nonneg_left hMono (by positivity)
      have hBound : (1+(2:ℝ)^b)*B₀*U m ≤ (2+(2:ℝ)^b)*B₀*U m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB₀) (hU m)
      have hExtra : 0 ≤ (2:ℝ)^m*C*(A₁*U b+A₀*U m) := by
        have hUb := hU b
        have hUm := hU m
        positivity
      exact (hLo I hIb).trans (hBudget.trans (hBound.trans (le_add_of_nonneg_right
        hExtra)))
    have hIb' : b < I.length := lt_of_not_ge hIb
    apply le_of_forall_pos_le_add
    intro ε hε
    let K := (2:ℝ)^m*C*A₁
    let δ := ε/(1+K)
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hOneK : 0 < 1+K := by linarith
    have hδ : 0 < δ := div_pos hε hOneK
    have hM := hMatrix I b hb hIb' A hA Afar s hs₀ hs S Q
      (fun t l e hl => hS t l e (hl.trans_le hI))
      (hProduct (I.map axis) (by simpa only [List.length_map] using hI))
      (fun t l hl => hMem t l (hl.trans hI))
      hA₀ hA₁ (add_pos_of_nonneg_of_pos (hU b) hδ) (hU m)
      hAlo (fun t l hl => hAhi t l (hl.trans hI))
      (fun t j hj => (hMax t hj).trans (le_add_of_nonneg_right hδ.le))
      (fun t j hj => hMax t (hj.trans ((Nat.sub_le _ _).trans hI)))
    have hLead := mul_le_mul hSB (hUword m I hI) (norm_nonneg _) hB₀
    have hCoeff : 0 ≤ A₁*(U b+δ)+A₀*U m := by
      have := hU b
      have := hU m
      positivity
    have hFactor := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hI) hC.le) hCoeff
    have hSmall : K*δ ≤ ε := calc
      _ ≤ (1+K)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := by dsimp only [δ]; field_simp [hOneK.ne']
    have hSkip : B₀*U m ≤ (2+(2:ℝ)^b)*B₀*U m := by
      have hPow : 0 ≤ (2:ℝ)^b := by positivity
      have hP : 1 ≤ 2+(2:ℝ)^b := by linarith only [hPow]
      exact (le_mul_of_one_le_left (mul_nonneg hB₀ (hU m)) hP).trans_eq (by ring)
    calc
      _ ≤ B₀*U m+(2:ℝ)^m*C*(A₁*(U b+δ)+A₀*U m) :=
        hM.trans (add_le_add hLead hFactor)
      _ = B₀*U m+(2:ℝ)^m*C*(A₁*U b+A₀*U m)+K*δ := by dsimp only [K]; ring
      _ ≤ _ := add_le_add (add_le_add hSkip le_rfl) hSmall
  exact ⟨spatialSobolevTraceSize_le_of_wordBounds b Q hV₀ (fun k hk I =>
      hLo (List.ofFn I) (by simpa only [List.length_ofFn] using hk)),
    spatialSobolevTraceSize_le_of_wordBounds m Q hV₁ (fun k hk I =>
      hHi (List.ofFn I) (by simpa only [List.length_ofFn] using hk))⟩

set_option maxHeartbeats 5700000 in
/-- If d₀ is the first source of the fixed projected equation, the
matrix product bound applies to its own time-continuous representative.
The identification is at every differentiated order of d₀. -/
theorem exists_piolaJacobiSource_valueTrace_twoOrders_of_pullback :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 < T) {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {X G₁ : SpaceTime → Space} (S : List Space → Trace T SpatialL2)
      (d₀ : List Space → spaceFirstL2 T),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    HasSpatialWeakDerivativesTo m d₀ →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      traceExtension hT.le (S []) t a = G₁ (flowLift X (t,a))) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (d₀ []) t a =
        (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a)))) →
    let A (t : Icc (0:ℝ) T) (a : Space) := (velocityJacobian X (t,a)).adjoint
    ∀ (hA : ∀ t, ContDiff ℝ ∞ (A t)) (s : List Space → ℝ)
      (hs : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ s l),
    (∀ l : List Space, l.length ≤ m → Continuous (fun t => spatialOrderedMultiplier (hA t) s (hs t) l)) →
    let E := EuclideanSpace.basisFun (Fin 3) ℝ
    let a (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries E (A t x-1))
    (∀ t l, l.length ≤ m → MemLp (a t l) 2 (volume : Measure Space)) →
    ∀ {B₀ A₀ A₁ : ℝ}, 0 ≤ B₀ → 0 < A₀ → 0 ≤ A₁ →
    (∀ I : List (Fin 3), I.length ≤ b → s (I.map axis) ≤ B₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ b → lpNorm (a t (I.map axis)) 2 volume ≤ A₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ m → lpNorm (a t (I.map axis)) 2 volume ≤ A₁) →
    let U (k : ℕ) := ‖spatialSobolevTraceSize S k‖
    ∃ Q : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Q l t)) ∧
      (∀ l : List Space, l.length ≤ m → slabSpatialSlices T (traceToLp hT.le (Q l)) = d₀ l) ∧
      ‖spatialSobolevTraceSize Q b‖ ≤ (2:ℝ)^b*((1+(2:ℝ)^b)*B₀*U b) ∧
      ‖spatialSobolevTraceSize Q m‖ ≤ (2:ℝ)^m*((2+(2:ℝ)^b)*B₀*U m+
        (2:ℝ)^m*C*(A₁*U b+A₀*U m)) := by
  obtain ⟨C,hC,hMatrix⟩ := exists_jacobiMatrixTrace_Sobolev_twoOrders
  refine ⟨C,hC,?_⟩
  intro T hT b m hb hbm X G₁ S d₀ hS hd₀ hRep hD₀ A hA s hs hCont E a hMem
    B₀ A₀ A₁ hB₀ hA₀ hA₁ hCap hLow hHigh U
  obtain ⟨Q,hQ,hEq,hProduct⟩ := exists_piolaJacobiSource_valueTraceJets_of_pullback
    hT m S hS hRep d₀ hd₀ hD₀ hA s hs hCont
  exact ⟨Q,hQ,fun l hl => (hEq l hl).1,
    hMatrix hT.le hb hbm A hA 1 s hs S Q hS hProduct hMem hB₀ hA₀ hA₁ hCap hLow hHigh⟩

end ChaplyginBlowup.Acoustic
