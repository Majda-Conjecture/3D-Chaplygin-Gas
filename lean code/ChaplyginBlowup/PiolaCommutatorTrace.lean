import ChaplyginBlowup.PiolaCommutatorCoefficientBounds
import ChaplyginBlowup.JacobiSlabKinematics
import ChaplyginBlowup.TimeSobolevTrace
import ChaplyginBlowup.SpatialOperatorEntries
import ChaplyginBlowup.WeakMultiplierTameNorm
import ChaplyginBlowup.PiolaSpatialKineticTrace

/-! The continuous kinetic commutator is the exact pointwise Leibniz
sum of the same label derivative traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12500000 in
theorem exists_piolaMultiplierCommutator_trace {T : ℝ} (hT : 0 < T) (n : ℕ)
    {G : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (K : ℝ → List Space → SpatialL2 →L[ℝ] SpatialL2)
    (hK : ∀ l : List Space, l.length ≤ n → ContinuousOn (fun t => K t l) (Icc 0 T))
    (hPhys : ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
      ∀ u : SpatialL2, ∀ᵐ x ∂(volume : Measure Space), K t l u x = G l (t,x) (u x))
    (V : List Space → Trace T SpatialL2) {l : List Space} (hl : l.length ≤ n) :
    let e := slabSpatialSlices T
    let p (j : List Space) := e (traceToLp hT.le (V j))
    ∃ R : Trace T SpatialL2,
      e (traceToLp hT.le R) = spatialWeakCommutator (piolaSlabMultiplierTo n hG) p l ∧
      ∀ t : Icc (0:ℝ) T, R t = spatialWeakCommutator (K t) (fun j => V j t) l := by
  intro e p
  let I := Icc (0:ℝ) T
  let N := piolaSlabMultiplierTo n hG
  have hTerm (a b : List Space) (ha : a.length ≤ n) :
      ∃ Z : Trace T SpatialL2,
        e (traceToLp hT.le Z) = N a (p b) ∧ ∀ t : I, Z t = K t a (V b t) := by
    obtain ⟨L,hL⟩ := exists_timeOperator_action (fun t => K t a) (hK a ha)
    have hA : ActsAsSlabCoefficient L (G a) := by
      intro w
      filter_upwards [hL w,hPhys a ha] with t ht hs
      change L w t = K t a (w t) at ht
      rw [ht]
      exact hs (w t)
    let v := traceToLp hT.le (V b)
    let Z : Trace T SpatialL2 := ⟨fun t => K t a (V b t), (hK a ha).domRestrict.clm_apply (V b).continuous⟩
    refine ⟨Z,?_,fun _ => rfl⟩
    have hZ : traceToLp hT.le Z = L v := by
      apply Lp.ext
      filter_upwards [traceToLp_ae hT.le Z,traceToLp_ae hT.le (V b),hL v,
        (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with t hz hv ha' ht
      let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
      have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
      change traceToLp hT.le Z t = Z (projIcc 0 T hT.le t) at hz
      change v t = V b (projIcc 0 T hT.le t) at hv
      change L v t = K t a (v t) at ha'
      rw [hz,ha',hv,hs] <;> rfl
    rw [hZ]
    simpa only [N,piolaSlabMultiplierTo,dif_pos ha,p,v] using slabSpatialSlices_coefficient (hG a ha) L hA v
  have hSum (s : List (List Space × List Space))
      (hs : ∀ i ∈ s, i ∈ commutatorPartitions l) :
      ∃ R : Trace T SpatialL2, e (traceToLp hT.le R) = (s.map (fun i => N i.1 (p i.2))).sum ∧
        ∀ t : I, R t = (s.map (fun i => K t i.1 (V i.2 t))).sum := by
    induction s with
    | nil =>
      refine ⟨0,by simp,fun _ => rfl⟩
    | cons i s ih =>
      have hi := derivativePartitions_length (List.mem_filter.mp (hs i List.mem_cons_self)).1
      obtain ⟨Z,hZ,hZrep⟩ := hTerm i.1 i.2 (by omega)
      obtain ⟨R,hR,hRrep⟩ := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
      exact ⟨Z+R,by simp only [List.map_cons,List.sum_cons,map_add,hZ,hR],
        fun t => by simp only [List.map_cons,List.sum_cons,ContinuousMap.add_apply,hZrep,hRrep]⟩
  exact hSum (commutatorPartitions l) (fun _ h => h)

private theorem norm_trace_le_of_ae {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (R : Trace T SpatialL2) (h : ∀ᵐ t ∂timeMeasure T, ‖traceExtension hT.le R t‖ ≤ C) :
    ‖R‖ ≤ C := by
  let f (t : ℝ) := ‖traceExtension hT.le R t‖
  let g (t : ℝ) := min (f t) C
  have hf : Continuous f := (R.continuous.comp continuous_projIcc).norm
  have hae : f =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] g := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact h.mono fun t ht => (min_eq_left (show f t ≤ C from ht)).symm
  have hEq := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hae hf.continuousOn
    (hf.min continuous_const).continuousOn
  apply (ContinuousMap.norm_le _ hC).mpr
  intro t
  calc
    ‖R t‖ = f t := by simp only [f,traceExtension,projIcc_of_mem _ t.property,Subtype.eta]
    _ = g t := hEq t.property
    _ ≤ C := min_le_right _ _

set_option maxHeartbeats 13500000 in
theorem exists_tame_piolaTraceCommutator_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (hT : 0 < T) (I : List (Fin 3)) (b : ℕ),
    let m := I.length
    let Q := Icc (0:ℝ) T
    4 ≤ b → b < m →
    ∀ (K : Q → List Space → SpatialL2 →L[ℝ] SpatialL2)
      (Y : List Space → Trace T SpatialL2)
      (a : Q → List Space → Space → SpatialMatrixEntries)
      (A : Q → List Space → HilbertSpatialL2 SpatialMatrixEntries),
    (∀ t j, ContDiff ℝ ∞ (a t j)) →
    (∀ t j i x, fderiv ℝ (a t j) x (axis i) = a t (axis i::j) x) →
    (∀ t j, j.length ≤ m → (A t j : Space → SpatialMatrixEntries) =ᵐ[volume] a t j) →
    (∀ t j, j.length < m → ∀ e, IsSpatialWeakDerivative e (A t j) (A t (e::j))) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun j => Y j t)) →
    (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t
      ∀ j : List (Fin 3), j ≠ [] → j.length ≤ m → ∀ u : SpatialL2,
        (K s (j.map axis) u : Space → Space) =ᵐ[volume]
          fun x => spatialMatrixAction (a s (j.map axis) x) (u x)) →
    ∀ {A₀ A₁ U₀ U₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 < U₀ → 0 ≤ U₁ →
    (∀ t k, k ≤ b → spatialWordMaximum (A t) k ≤ A₀) →
    (∀ t k, k ≤ m → spatialWordMaximum (A t) k ≤ A₁) →
    (∀ t k, k ≤ b → spatialWordMaximum (fun j => Y j t) k ≤ U₀) →
    (∀ t k, k ≤ m-1 → spatialWordMaximum (fun j => Y j t) k ≤ U₁) →
    ∀ R : Trace T SpatialL2,
      (∀ t, R t = spatialWeakCommutator (K t) (fun j => Y j t) (I.map axis)) →
      ‖R‖ ≤ (2:ℝ)^m*(C*‖spatialMatrixAction‖*max (A₁*U₀) (A₀*U₁)) := by
  obtain ⟨C,hC,hTame⟩ := exists_multiplierCommutator_wordSum_bound
    (K := SpatialMatrixEntries) (L := Space) (E := Space)
  refine ⟨C,hC,?_⟩
  intro T hT I b m Q hb hm K Y a A ha hd hRep hA hY hK A₀ A₁ U₀ U₁ hA₀ hA₁ hU₀ hU₁
    hLowA hHighA hLowY hHighY R hR
  apply norm_trace_le_of_ae hT (by positivity) R
  filter_upwards [hK] with t ht
  let s := projIcc 0 T hT.le t
  let V (j : List Space) := Y j s
  have hBound := hTame (a s) (A s) V (ha s) (hd s) I b hb hm
    (hRep s) (hA s) (fun l hl e => hY s l e (by omega)) hA₀ hU₀
    (hLowA s) (hLowY s) (hHighA s) (hHighY s) spatialMatrixAction
  let F (j : List (Fin 3) × List (Fin 3)) (x : Space) :=
    spatialMatrixAction (a s (j.1.map axis) x) (V (j.2.map axis) x)
  have hValue : (spatialWeakCommutator (K s) V (I.map axis) : Space → Space) =ᵐ[volume]
      ((commutatorPartitions I).map F).sum := by
    unfold spatialWeakCommutator
    rw [commutatorPartitions_map,List.map_map]
    apply spatialL2_coe_listSum
    intro j hj
    obtain ⟨hp,hn⟩ := List.mem_filter.mp hj
    have hNonempty : j.1 ≠ [] := by
      intro he
      simp [he] at hn
    have hLen := derivativePartitions_length hp
    exact ht j.1 hNonempty (by omega) (V (j.2.map axis))
  change ‖R s‖ ≤ _
  rw [hR s,Lp.norm_def,eLpNorm_congr_ae hValue,toReal_eLpNorm hBound.1.1]
  exact hBound.2

set_option maxHeartbeats 10500000 in
/-- Read the differentiated kinetic trace of the same projected velocity.
The kinetic commutator is a continuous time trace, whereas the drift
commutator is measured in space-time (L^2). -/
theorem exists_piolaSpatialKineticTrace_with_commutators {T κ : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (n : ℕ)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (K : ℝ → List Space → SpatialL2 →L[ℝ] SpatialL2)
    (hK : ∀ l : List Space, l.length ≤ n → ContinuousOn (fun t => K t l) (Icc 0 T))
    (hPhys : ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
      ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space), K t l u a = G l (t,a) (u a))
    (hCo : ∀ t ∈ Icc 0 T, ∀ u ∈ PiolaSolenoidal, κ*‖u‖^2 ≤ ⟪K t [] u,u⟫)
    (p d₀ d₁ : List Space → spaceFirstL2 T) (Q : List Space → Trace T SpatialL2)
    (hp : HasSpatialWeakDerivativesTo n p)
    (hQ : ∀ l : List Space, l.length ≤ n → slabSpatialSlices T (traceToLp hT.le (Q l)) = d₀ l)
    (hEq : ∀ l : List Space, l.length ≤ n →
      let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
      let W := slabSpatialPiolaSubspace hT
      let A := piolaSpatialOperatorsTo hT.le n hG hD
      p l ∈ W ∧ W.starProjection (A [] (p l)) =
        W.starProjection (d₀ l+I (d₁ l)-spatialWeakCommutator A p l)) :
    let N := piolaSlabMultiplierTo n hG
    let M := piolaSlabMultiplierTo n hD
    ∃ Y : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => Y l t)) ∧
      ∀ l : List Space, l.length ≤ n →
        slabSpatialSlices T (traceToLp hT.le (Y l)) = p l ∧
        ∃ R : Trace T SpatialL2,
          (∀ t : Icc (0:ℝ) T, R t = spatialWeakCommutator (K t) (fun j => Y j t) l) ∧
          κ*‖Y l‖ ≤
            2*(‖Q l‖+‖R‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+
              ‖M []‖*‖p l‖))+(T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖) := by
  intro N M
  obtain ⟨Y,hY,hTrace⟩ := exists_piolaSpatialKineticTrace hT hκ n hG hD K hK hPhys hCo
    p d₀ d₁ Q hp hQ hEq
  refine ⟨Y,hY,?_⟩
  intro l hl
  have hOrd := hTrace l hl
  obtain ⟨R,hR,hRValue⟩ := exists_piolaMultiplierCommutator_trace hT n hG K hK hPhys Y hl
  have hR' : slabSpatialSlices T (traceToLp hT.le R) = spatialWeakCommutator N p l := by
    rw [hR]
    change ((commutatorPartitions l).map (fun j =>
      N j.1 (slabSpatialSlices T (traceToLp hT.le (Y j.2))))).sum =
        ((commutatorPartitions l).map (fun j => N j.1 (p j.2))).sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [(hTrace j.2 ((commutatorPartitions_right_length hj).le.trans hl)).1]
  refine ⟨hOrd.1,R,hRValue,(hOrd.2.2 R hR').trans ?_⟩
  have hDrift : ‖d₁ l-spatialWeakCommutator M p l-M [] (p l)‖ ≤
      ‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ((M []).le_opNorm _))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDrift (Real.sqrt_nonneg _))) (by norm_num))
    (mul_le_mul_of_nonneg_left ((N []).le_opNorm _) (by positivity))

end ChaplyginBlowup.Acoustic
