import ChaplyginBlowup.PiolaKineticTimeTrace
import ChaplyginBlowup.PiolaJacobiOriginalRegularity
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.TimeSpatialWeakGraph

/-! Continuous time traces of the actual finite spatial derivatives
obtained from the two-source Jacobi equation. Only the kinetic
commutator and the second source need continuous time representatives.
The first source and the entire drift are integrated in time. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 18500000 in
theorem exists_piolaSpatialKineticTrace {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (n : ℕ)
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
    ∃ Y : List Space → Trace T SpatialL2, (∀ t, HasSpatialWeakDerivativesTo n (fun l => Y l t)) ∧
      ∀ l : List Space, l.length ≤ n →
        slabSpatialSlices T (traceToLp hT.le (Y l)) = p l ∧ (∀ t, Y l t ∈ PiolaSolenoidal) ∧
        let N := piolaSlabMultiplierTo n hG
        let M := piolaSlabMultiplierTo n hD
        ∀ R : Trace T SpatialL2,
          slabSpatialSlices T (traceToLp hT.le R) = spatialWeakCommutator N p l →
          κ*‖Y l‖ ≤ 2*(‖Q l‖+‖R‖+
            Real.sqrt T*‖d₁ l-spatialWeakCommutator M p l-M [] (p l)‖)+
            (T⁻¹*Real.sqrt T)*‖N [] (p l)‖ := by
  classical
  let e := slabSpatialSlices T
  let τ := timeMeasure T
  let W := meanZeroTimeSubspace hT.le PiolaSolenoidal
  let S := slabSpatialPiolaSubspace hT
  let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
  let N := piolaSlabMultiplierTo n hG
  let M := piolaSlabMultiplierTo n hD
  let residual (l : List Space) := d₁ l-spatialWeakCommutator M p l-M [] (p l)
  let traceBound (l : List Space) (Y : Trace T SpatialL2) :=
    ∀ R : Trace T SpatialL2,
      e (traceToLp hT.le R) = spatialWeakCommutator N p l →
      κ*‖Y‖ ≤ 2*(‖Q l‖+‖R‖+Real.sqrt T*‖residual l‖)+(T⁻¹*Real.sqrt T)*‖N [] (p l)‖
  have hMult (l : List Space) (hl : l.length ≤ n) :
      ∃ L : SlabEndomorphism T,
        (∀ u : TimeL2 T SpatialL2, (L u : ℝ → SpatialL2) =ᵐ[τ] fun t => K t l (u t)) ∧
        ∀ u : TimeL2 T SpatialL2, e (L u) = N l (e u) := by
    obtain ⟨L,hL⟩ := exists_timeOperator_action (fun t => K t l) (hK l hl)
    refine ⟨L,hL,?_⟩
    have hL' : ActsAsSlabCoefficient L (G l) := by
      intro u
      filter_upwards [hL u,hPhys l hl] with t ht hp
      change (L u) t = K t l (u t) at ht
      rw [ht]
      exact hp (u t)
    intro u
    simpa only [N,piolaSlabMultiplierTo,dif_pos hl] using slabSpatialSlices_coefficient (hG l hl) L hL' u
  have hProduct (l : List Space) (hl : l.length ≤ n) (V : Trace T SpatialL2) :
      ∃ Z : Trace T SpatialL2, e (traceToLp hT.le Z) = N l (e (traceToLp hT.le V)) := by
    obtain ⟨L,hL,hCompose⟩ := hMult l hl
    let Z : Trace T SpatialL2 := ⟨fun t => K t l (V t), (hK l hl).domRestrict.clm_apply V.continuous⟩
    let v := traceToLp hT.le V
    refine ⟨Z,?_⟩
    rw [← hCompose v]
    apply congrArg e
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le Z,traceToLp_ae hT.le V,hL v,
      ae_restrict_mem measurableSet_Ioc] with t hz hv ha ht
    let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change traceToLp hT.le Z t = Z (projIcc 0 T hT.le t) at hz
    change v t = V (projIcc 0 T hT.le t) at hv
    change (L v) t = K t l (v t) at ha
    change traceToLp hT.le Z t = (L v) t
    rw [hz,ha,hv,hs] <;> rfl
  have hIntegral (u : spaceFirstL2 T) :
      ∃ V : Trace T SpatialL2, e (traceToLp hT.le V) = I u ∧ ‖V‖ ≤ Real.sqrt T*‖u‖ := by
    let v := e.symm u
    refine ⟨ContinuousMap.const _ (totalTimeIntegral hT.le v)-primitiveTrace hT.le v,?_,?_⟩
    · rw [traceToLp_sub_primitiveTrace,slabSpatialSlices_timeBackwardIntegral]
      exact congrArg I (e.apply_symm_apply u)
    · simpa only [v,e.symm.norm_map] using norm_backwardIntegral_trace_le hT.le v
  have hSeparate (l : List Space) (hl : l.length ≤ n) :
      S.starProjection (N [] (p l)) =
        S.starProjection (d₀ l-spatialWeakCommutator N p l+
          I (d₁ l-spatialWeakCommutator M p l-M [] (p l))) := by
    have h0 : ([] : List Space).length ≤ n := Nat.zero_le _
    have he := (hEq l hl).2
    rw [piolaSpatialOperatorsTo_commutator_eq hT.le n hG hD p hl] at he
    simp only [piolaSpatialOperatorsTo,dif_pos h0,piolaSpatialCoefficientOperator,
      add_apply,comp_apply] at he
    change S.starProjection (N [] (p l)+I (M [] (p l))) =
      S.starProjection (d₀ l+I (d₁ l)-(spatialWeakCommutator N p l+I (spatialWeakCommutator M p l))) at he
    calc
      _ = S.starProjection (N [] (p l)+I (M [] (p l)))-S.starProjection (I (M [] (p l))) := by
        rw [map_add,add_sub_cancel_right]
      _ = _ := by rw [he]; simp only [map_add,map_sub]; abel
  have hPass (l : List Space) (hl : l.length ≤ n)
      (hc : ∃ R : Trace T SpatialL2, e (traceToLp hT.le R) = spatialWeakCommutator N p l) :
      ∃ Y : Trace T SpatialL2, e (traceToLp hT.le Y) = p l ∧
        (∀ t, Y t ∈ PiolaSolenoidal) ∧ traceBound l Y := by
    obtain ⟨R,hR⟩ := hc
    obtain ⟨F,hF,hFn⟩ := hIntegral (residual l)
    obtain ⟨L,hL,hLift⟩ := hMult [] (Nat.zero_le _)
    let y := e.symm (p l)
    let B := Q l-R+F
    have hy : y ∈ W := (mem_slabSpatialPiolaSubspace hT (p l)).mp (hEq l hl).1
    have hB : e (traceToLp hT.le B) = d₀ l-spatialWeakCommutator N p l+
        I (d₁ l-spatialWeakCommutator M p l-M [] (p l)) := by
      have hQ' : e (traceToLp hT.le (Q l)) = d₀ l := hQ l hl
      simp only [B,map_add,map_sub,hQ',hR,hF,residual]
    have hProjection : W.starProjection (L y) = W.starProjection (traceToLp hT.le B) := by
      apply e.injective
      rw [slabSpatialPiolaSubspace_starProjection,slabSpatialPiolaSubspace_starProjection,
        hLift,e.apply_symm_apply,hB]
      exact hSeparate l hl
    obtain ⟨Y,hY,hMem,_⟩ := exists_piolaKineticTimeTrace hT hκ (fun t => K t [])
      (hK [] (Nat.zero_le _)) hCo hy (hL y) B hProjection
    have hNorm := piolaKineticTrace_norm_le hT hκ (fun t => K t []) (hK [] (Nat.zero_le _))
      hCo hy (hL y) B Y hY hProjection
    have hNormZ : ‖L y‖ = ‖N [] (p l)‖ := by
      rw [← e.norm_map (L y),hLift,e.apply_symm_apply]
    refine ⟨Y,by rw [hY,e.apply_symm_apply],hMem,?_⟩
    intro R' hR'
    have hEqR : R = R' := piolaKineticTrace_eq_of_toLp_eq hT (e.injective (hR.trans hR'.symm))
    have hNormB : ‖B‖ ≤ ‖Q l‖+‖R'‖+Real.sqrt T*‖residual l‖ := by
      change ‖Q l-R+F‖ ≤ _
      rw [hEqR]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hFn)
    rw [hNormZ] at hNorm
    have hTwice := mul_le_mul_of_nonneg_left hNormB (show (0:ℝ) ≤ 2 by norm_num)
    exact hNorm.trans (add_le_add hTwice le_rfl)
  have hInd (k : ℕ) : ∀ l : List Space, l.length = k → k ≤ n →
      ∃ Y : Trace T SpatialL2, e (traceToLp hT.le Y) = p l ∧
        (∀ t, Y t ∈ PiolaSolenoidal) ∧ traceBound l Y := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro l hlen hl
      apply hPass l (by omega)
      let term (pair : List Space × List Space) := N pair.1 (p pair.2)
      have hSum (s : List (List Space × List Space)) (hs : ∀ pair ∈ s, pair ∈ commutatorPartitions l) :
          ∃ R : Trace T SpatialL2, e (traceToLp hT.le R) = (s.map term).sum := by
        induction s with
        | nil => exact ⟨0,by simp⟩
        | cons pair s ihs =>
          have hp := hs pair List.mem_cons_self
          have hs' : pair.2.length < k := (commutatorPartitions_right_length hp).trans_eq hlen
          have hf := derivativePartitions_length (List.mem_filter.mp hp).1
          obtain ⟨Y,hY,_⟩ := ih pair.2.length hs' pair.2 rfl (hs'.le.trans hl)
          obtain ⟨Z,hZ⟩ := hProduct pair.1 (by omega) Y
          obtain ⟨R,hR⟩ := ihs (fun pair hp => hs pair (List.mem_cons_of_mem _ hp))
          exact ⟨Z+R,by simp only [List.map_cons,List.sum_cons,map_add,hZ,hY,hR,term]⟩
      exact hSum (commutatorPartitions l) (fun _ hp => hp)
  choose Y hY using fun l (hl : l.length ≤ n) => hInd l.length l rfl hl
  let Z (l : List Space) := if hl : l.length ≤ n then Y l hl else 0
  have hZ (l : List Space) (hl : l.length ≤ n) :
      e (traceToLp hT.le (Z l)) = p l ∧ (∀ t, Z l t ∈ PiolaSolenoidal) ∧ traceBound l (Z l) := by
    simpa only [Z,dif_pos hl] using hY l hl
  refine ⟨Z,?_,hZ⟩
  intro t l a hl
  apply traceToLp_isSpatialWeakDerivative hT (Z l) (Z (a::l)) _ t
  apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
  have hNext : (a::l).length ≤ n := hl
  rw [(hZ l hl.le).1,(hZ (a::l) hNext).1]
  exact hp l a hl

end ChaplyginBlowup.Acoustic
