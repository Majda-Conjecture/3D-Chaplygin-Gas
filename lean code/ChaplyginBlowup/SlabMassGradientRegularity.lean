import ChaplyginBlowup.MassGradientSpatialRegularity
import ChaplyginBlowup.SlabSpatialTranslation
import ChaplyginBlowup.SlabJointCoefficientDifference
import ChaplyginBlowup.AcousticMassSourceSplits
import ChaplyginBlowup.SlabLipschitzCoefficientDifference

/-! Apply the fixed gradient projection to the actual square-integrable
time trajectory. The single slab solution supplies measurable spatial
derivatives and the exact differentiated mass equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev Variational

private theorem densityProjectedEquation_integrand_ae {ρ : Space → ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space))
    (H G : SpatialL2) (φ : ScalarTest) :
    let M := spatialCoefficientL2 (densityOperator_memLp hρ)
    (fun x => ⟪M (H-G) x,gradient φ x⟫_ℝ) =ᵐ[volume]
      fun x => ρ x*⟪H x-G x,gradient φ x⟫_ℝ := by
  intro M
  filter_upwards [spatialCoefficientL2_ae (densityOperator_memLp hρ) (H-G),
    Lp.coeFn_sub H G] with x h₁ h₂
  change M (H-G) x = densityOperator ρ x ((H-G) x) at h₁
  rw [h₁,h₂]
  simp only [densityOperator,smul_apply,one_apply_eq_self,Pi.sub_apply,real_inner_smul_left]

set_option maxHeartbeats 5800000 in
theorem SolvesMassEquation.densityProjectedEquation {ρ : Space → ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space))
    {H : SpatialL2} {g : gradientSpace (volume : Measure Space)}
    (hG : SolvesMassEquation ρ H (potentialOf g,g.val)) :
    let W := gradientSpace (volume : Measure Space)
    let M := spatialCoefficientL2 (densityOperator_memLp hρ)
    W.starProjection (M g.val) = W.starProjection (M H) := by
  intro W M
  have hh : W.starProjection (M (H-g.val)) = 0 := by
    change projection volume (M (H-g.val)) = 0
    apply (projection_eq_zero_iff_weak_divergence (M (H-g.val))).mpr
    intro φ
    exact (integral_congr_ae (densityProjectedEquation_integrand_ae hρ H g.val φ)).trans (hG.2 φ)
  rw [map_sub,map_sub] at hh
  exact (sub_eq_zero.mp hh).symm

set_option maxHeartbeats 5800000 in
theorem solvesMassEquation_of_densityProjectedEquation {ρ : Space → ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space))
    {H : SpatialL2} {g : gradientSpace (volume : Measure Space)} :
    let W := gradientSpace (volume : Measure Space)
    let M := spatialCoefficientL2 (densityOperator_memLp hρ)
    W.starProjection (M g.val) = W.starProjection (M H) →
      SolvesMassEquation ρ H (potentialOf g,g.val) := by
  intro W M hG
  refine ⟨potentialOf_mem g,fun φ => ?_⟩
  have hh : W.starProjection (M (H-g.val)) = 0 := by
    rw [map_sub,map_sub,hG,sub_self]
  change projection volume (M (H-g.val)) = 0 at hh
  exact (integral_congr_ae (densityProjectedEquation_integrand_ae hρ H g.val φ)).symm.trans
    ((projection_eq_zero_iff_weak_divergence (M (H-g.val))).mp hh φ)

set_option maxHeartbeats 7200000 in
theorem massSource_slabProjected_slices {T : ℝ}
    {ρ : ℝ → Space → ℝ} {J : SpaceTime → Space} {S : Variables ℝ}
    (hS : IsMassSource (timeMeasure T) ρ J S)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (F G : TimeL2 T SpatialL2)
    (hF : ∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] F t)
    (hG : ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x)) =ᵐ[volume] G t) :
    let W := gradientSpace (volume : Measure Space)
    let M (t : ℝ) := spatialCoefficientL2 (densityOperator_memLp (hρ t))
    ∀ᵐ t ∂timeMeasure T, G t ∈ W ∧ W.starProjection (M t (G t)) = W.starProjection (M t (F t)) := by
  intro W M
  filter_upwards [hS,hF,hG] with t ht hf hg
  obtain ⟨H,g,hsol,hH,hg₀,_⟩ := ht
  have hF₀ : F t = H := Lp.ext (hf.symm.trans hH)
  have hG₀ : G t = g.val := Lp.ext (hg.symm.trans hg₀)
  rw [hF₀,hG₀]
  exact ⟨g.property,hsol.densityProjectedEquation (hρ t)⟩

theorem massSource_of_slabProjected_slices {T : ℝ}
    {ρ : ℝ → Space → ℝ} {J : SpaceTime → Space} {S : Variables ℝ}
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hS : S.Sobolev (timeMeasure T)) (F G : TimeL2 T SpatialL2)
    (hF : ∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] F t)
    (hG : ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x)) =ᵐ[volume] G t) :
    let W := gradientSpace (volume : Measure Space)
    let M (t : ℝ) := spatialCoefficientL2 (densityOperator_memLp (hρ t))
    (∀ᵐ t ∂timeMeasure T, W.starProjection (M t (G t)) = W.starProjection (M t (F t))) →
      IsMassSource (timeMeasure T) ρ J S := by
  intro W M hEq
  unfold IsMassSource
  filter_upwards [hEq,hS.slices,hF,hG] with t ht hs hf hg
  obtain ⟨g,hq,hpot⟩ := hs
  have he : G t = g.val := Lp.ext (hg.symm.trans hq)
  rw [he] at ht
  exact ⟨F t,g,solvesMassEquation_of_densityProjectedEquation (hρ t) ht,hf,hq,hpot⟩

private def spatialGradientSlab (T : ℝ) : Submodule ℝ (spaceFirstL2 T) :=
  ((1-(timeSubspace (gradientSpace (volume : Measure Space)) T).starProjection).comp
    (slabSpatialSlices T).symm.toLinearIsometry.toContinuousLinearMap).ker

private instance (T : ℝ) : CompleteSpace (spatialGradientSlab T) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

set_option maxHeartbeats 1800000 in
private theorem mem_spatialGradientSlab {T : ℝ} (u : spaceFirstL2 T) :
    u ∈ spatialGradientSlab T ↔
      (slabSpatialSlices T).symm u ∈ timeSubspace (gradientSpace (volume : Measure Space)) T := by
  change (slabSpatialSlices T).symm u-
    (timeSubspace (gradientSpace (volume : Measure Space)) T).starProjection ((slabSpatialSlices T).symm u) = 0 ↔ _
  rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]

set_option maxHeartbeats 3000000 in
private theorem spatialGradientSlab_projection {T : ℝ} (u : TimeL2 T SpatialL2) :
    (spatialGradientSlab T).starProjection (slabSpatialSlices T u) =
      slabSpatialSlices T (pointwiseTimeProjection (gradientSpace (volume : Measure Space)) T u) := by
  let S := spatialGradientSlab T
  let W := timeSubspace (gradientSpace (volume : Measure Space)) T
  let e := slabSpatialSlices T
  let r := W.starProjection u
  have hr : e r ∈ S := by
    apply (mem_spatialGradientSlab (e r)).mpr
    rw [e.symm_apply_apply]
    exact W.starProjection_apply_mem u
  rw [pointwiseTimeProjection_eq_starProjection]
  change S.starProjection (e u) = e r
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hr
  intro v hv
  have hW : e.symm v ∈ W := (mem_spatialGradientSlab v).mp hv
  calc
    _ = ⟪e (u-r),e (e.symm v)⟫_ℝ := by rw [map_sub,e.apply_symm_apply]
    _ = ⟪u-r,e.symm v⟫_ℝ := e.inner_map_map _ _
    _ = 0 := W.starProjection_inner_eq_zero u _ hW

set_option maxHeartbeats 3700000 in
private theorem spatialGradientSlab_projection_translate {T : ℝ} (d : Space) (u : spaceFirstL2 T) :
    (spatialGradientSlab T).starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d ((spatialGradientSlab T).starProjection u) := by
  obtain ⟨w,rfl⟩ := (slabSpatialSlices T).surjective u
  let W := gradientSpace (volume : Measure Space)
  let P := pointwiseTimeProjection W T
  let A := (translateSpatialL2 (E := Space) d).toLinearIsometry.toContinuousLinearMap
  let τ := slabSpatialTranslate T d
  have hComm : P (τ w) = τ (P w) := by
    apply Lp.ext
    filter_upwards [W.starProjection.coeFn_compLpL (τ w),A.coeFn_compLpL w,
      A.coeFn_compLpL (P w),W.starProjection.coeFn_compLpL w] with t h₁ h₂ h₃ h₄
    change P (τ w) t = W.starProjection (τ w t) at h₁
    change τ w t = translateSpatialL2 d (w t) at h₂
    change τ (P w) t = translateSpatialL2 d (P w t) at h₃
    change P w t = W.starProjection (w t) at h₄
    calc
      _ = W.starProjection (τ w t) := h₁
      _ = W.starProjection (translateSpatialL2 d (w t)) := congrArg W.starProjection h₂
      _ = translateSpatialL2 d (W.starProjection (w t)) := gradientProjection_translate d (w t)
      _ = translateSpatialL2 d (P w t) := congrArg (translateSpatialL2 d) h₄.symm
      _ = _ := h₃.symm
  rw [← slabSpatialSlices_translate d w,spatialGradientSlab_projection,spatialGradientSlab_projection,hComm,
    slabSpatialSlices_translate]

set_option maxHeartbeats 23000000 in
theorem exists_slabMassGradient_spatialJets {T κ : ℝ} (n : ℕ) (hκ : 0 < κ)
    (ρ : ℝ → Space → ℝ) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (B : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
    (hB₀ : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T,
      (slabSpatialSlices T).symm (B [] (slabSpatialSlices T u)) t =
        spatialCoefficientL2 (densityOperator_memLp (hρ t)) (u t))
    (hB : ∀ l : List Space, l.length < n → ∀ e : Space, ∃ C : ℝ, 0 ≤ C ∧
      (∀ h ∈ Ioc (0:ℝ) 1, ∀ u : spaceFirstL2 T,
        ‖spatialDifferenceCommutator e h (B l) u‖ ≤ C*‖u‖) ∧
      ∀ u : spaceFirstL2 T, Tendsto (fun j => spatialDifferenceCommutator e (differenceStep j) (B l) u)
        atTop (𝓝 (B (e::l) u)))
    (q : List Space → spaceFirstL2 T) (hq : HasSpatialWeakDerivativesTo n q)
    (Y : TimeL2 T SpatialL2) :
    let W := gradientSpace (volume : Measure Space)
    let L := slabSpatialSlices T
    (∀ᵐ t ∂timeMeasure T, Y t ∈ W ∧
      W.starProjection (spatialCoefficientL2 (densityOperator_memLp (hρ t)) (Y t)) =
        W.starProjection (spatialCoefficientL2 (densityOperator_memLp (hρ t)) (L.symm (q []) t))) →
    ∃ U : List Space → spaceFirstL2 T, U [] = L Y ∧ HasSpatialWeakDerivativesTo n U ∧
      ∀ l : List Space, l.length ≤ n →
        let G := B [] (q l)+spatialWeakCommutator B (fun k => q k-U k) l
        (κ*‖U l‖ ≤ ‖(spatialGradientSlab T).starProjection G‖) ∧
        U l ∈ spatialGradientSlab T ∧
        (spatialGradientSlab T).starProjection (B [] (U l)) =
          (spatialGradientSlab T).starProjection G ∧
        ∀ᵐ t ∂timeMeasure T,
          let W := gradientSpace (volume : Measure Space)
          let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
          W.starProjection (M ((slabSpatialSlices T).symm (U l) t)) =
            W.starProjection ((slabSpatialSlices T).symm G t) := by
  intro W L hY
  let V := spatialGradientSlab T
  letI : CompleteSpace V := inferInstanceAs (CompleteSpace (spatialGradientSlab T))
  have hMem : L Y ∈ V := by
    apply (mem_spatialGradientSlab (L Y)).mpr
    rw [L.symm_apply_apply]
    exact (mem_timeSubspace_iff W Y).mpr (hY.mono fun _ h => h.1)
  have hProj (u : spaceFirstL2 T) :
      ∀ᵐ t ∂timeMeasure T, L.symm (V.starProjection u) t = W.starProjection (L.symm u t) := by
    obtain ⟨z,rfl⟩ := L.surjective u
    rw [spatialGradientSlab_projection,L.symm_apply_apply,L.symm_apply_apply]
    exact W.starProjection.coeFn_compLpL z
  have hCo (u : spaceFirstL2 T) (_ : u ∈ V) : κ*‖u‖^2 ≤ ⟪B [] u,u⟫_ℝ := by
    let v := L.symm u
    let w := L.symm (B [] u)
    have hRep : ∀ᵐ t ∂timeMeasure T, w t = spatialCoefficientL2 (densityOperator_memLp (hρ t)) (v t) := by
      have h := hB₀ v
      rw [show slabSpatialSlices T v = u from L.apply_symm_apply u] at h
      exact h
    calc
      _ = ∫ t, κ*⟪v t,v t⟫_ℝ ∂timeMeasure T := by
        rw [integral_const_mul,← L2.inner_def,real_inner_self_eq_norm_sq,L.symm.norm_map]
      _ ≤ ∫ t, ⟪w t,v t⟫_ℝ ∂timeMeasure T := by
        apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) v v).const_mul κ) (L2.integrable_inner w v)
        filter_upwards [hRep,hPos] with t ht hpos
        rw [ht,real_inner_self_eq_norm_sq]
        exact densityOperator_coercive (hρ t) hpos (v t)
      _ = _ := by rw [← L2.inner_def,L.symm.inner_map_map]
  let S (l : List Space) := B [] (q l)+spatialWeakCommutator B q l
  have hS : HasSpatialWeakDerivativesTo n S := hq.operatorProduct B (fun l hl e => by
    obtain ⟨_,_,_,hLim⟩ := hB l hl e
    exact hLim)
  have hEq : V.starProjection (B [] (L Y)) = V.starProjection (S []) := by
    rw [show S [] = B [] (q []) by simp only [S,spatialWeakCommutator_nil,add_zero]]
    apply L.symm.injective
    apply Lp.ext
    have hq₀ := hB₀ (L.symm (q []))
    rw [L.apply_symm_apply] at hq₀
    filter_upwards [hProj (B [] (L Y)),hProj (B [] (q [])),hB₀ Y,hq₀,hY]
      with t h₁ h₂ h₃ h₄ ht
    rw [h₁,h₂,h₃,h₄]
    exact ht.2
  have hJets := exists_fixedProjection_spatialWeakDerivatives_of_commutators
    n V spatialGradientSlab_projection_translate B hB hκ hCo S hS hMem hEq
  rcases hJets with ⟨U,hU₀,hU,hUbd⟩
  refine ⟨U,hU₀,hU,fun l hl => ?_⟩
  have hG : S l-spatialWeakCommutator B U l =
      B [] (q l)+spatialWeakCommutator B (fun k => q k-U k) l := by
    rw [spatialWeakCommutator_sub]
    exact add_sub_assoc _ _ _
  rw [← hG]
  let F := S l-spatialWeakCommutator B U l
  obtain ⟨hGrad,hFixed,hBound⟩ := hUbd l hl
  refine ⟨hBound,hGrad,hFixed,?_⟩
  have hBRep := hB₀ (L.symm (U l))
  rw [L.apply_symm_apply] at hBRep
  filter_upwards [hProj (B [] (U l)),hProj F,hBRep] with t hLeft hRight hM
  dsimp only
  change W.starProjection (spatialCoefficientL2 (densityOperator_memLp (hρ t)) (L.symm (U l) t)) =
    W.starProjection (L.symm F t)
  rw [← hM,← hLeft,← hRight]
  exact congrArg (fun y : spaceFirstL2 T => L.symm y t) hFixed

set_option maxHeartbeats 15200000 in
theorem exists_physicalProjectedGradient_slabJets {T κ : ℝ} (n : ℕ) (hκ : 0 < κ)
    {ρ : ℝ → Space → ℝ}
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (q : List Space → spaceFirstL2 T) (hq : HasSpatialWeakDerivativesTo n q)
    (Y : TimeL2 T SpatialL2)
    (hEq : ∀ᵐ t ∂timeMeasure T,
      let W := gradientSpace (volume : Measure Space)
      let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
      Y t ∈ W ∧ W.starProjection (M (Y t)) =
        W.starProjection (M ((slabSpatialSlices T).symm (q []) t))) :
    let A (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ hA : ∀ l, MemLp (A l) ∞ (labelSlabMeasure T),
      (∀ l, StronglyMeasurable (A l)) →
      (∀ l, ∃ C : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x : Space => A l (t,x))) →
      ∃ U : List Space → spaceFirstL2 T, U [] = slabSpatialSlices T Y ∧ HasSpatialWeakDerivativesTo n U ∧
        ∀ l : List Space, l.length ≤ n →
          let B (j : List Space) := spaceFirstSlabMultiplier (hA j)
          let G := B [] (q l)+spatialWeakCommutator B (fun k => q k-U k) l
          (κ*‖U l‖ ≤ ‖(spatialGradientSlab T).starProjection G‖) ∧
          U l ∈ spatialGradientSlab T ∧
          (spatialGradientSlab T).starProjection (B [] (U l)) =
            (spatialGradientSlab T).starProjection G ∧
          ∀ᵐ t ∂timeMeasure T,
            let W := gradientSpace (volume : Measure Space)
            let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
            W.starProjection (M ((slabSpatialSlices T).symm (U l) t)) =
              W.starProjection ((slabSpatialSlices T).symm G t) := by
  intro A hA hAM hLip
  let B (l : List Space) := spaceFirstSlabMultiplier (hA l)
  let L := slabSpatialSlices T
  let E := slabL2Slices T
  have hB₀ (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, L.symm (B [] (L u)) t =
        spatialCoefficientL2 (densityOperator_memLp (hρ t)) (u t) := by
    let f := E.symm u
    have hf : E f = u := E.apply_symm_apply _
    let z := boundedL2Multiplier (hA []) f
    have hAct : B [] (L u) = L (E z) := by
      rw [← hf]
      exact spaceFirstSlabMultiplier_apply (hA []) f
    rw [hAct,L.symm_apply_apply]
    have hSlice : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E z t x = densityOperator (ρ t) x (u t x) := by
      have hv := slabL2Slices_ae f
      rw [hf] at hv
      filter_upwards [slabL2Slices_ae z,Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae (hA []) f),hv]
        with t h₁ h₂ h₃
      filter_upwards [h₁,h₂,h₃] with x h₁ h₂ h₃
      change E z t x = z (t,x) at h₁
      change z (t,x) = densityOperator (ρ t) x (f (t,x)) at h₂
      exact h₁.trans (h₂.trans (congrArg (densityOperator (ρ t) x) h₃.symm))
    filter_upwards [hSlice] with t ht
    apply Lp.ext
    filter_upwards [ht,spatialCoefficientL2_ae (densityOperator_memLp (hρ t)) (u t)] with x hx hy
    exact hx.trans hy.symm
  have hB (l : List Space) (_ : l.length < n) (e : Space) :
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ h ∈ Ioc (0:ℝ) 1, ∀ u : spaceFirstL2 T,
          ‖spatialDifferenceCommutator e h (B l) u‖ ≤ C*‖u‖) ∧
        ∀ u : spaceFirstL2 T, Tendsto (fun j => spatialDifferenceCommutator e (differenceStep j) (B l) u)
          atTop (𝓝 (B (e::l) u)) := by
    obtain ⟨C,hC⟩ := hLip l
    have hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        A (e::l) (t,a) = fderiv ℝ (fun x : Space => A l (t,x)) a e :=
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
    obtain ⟨hA',hLim⟩ := slabLipschitzCoefficient_commutator_bounds
      (hA l) (hAM l) (hAM (e::l)) hC e hRep
    refine ⟨(C:ℝ)*‖e‖,mul_nonneg C.coe_nonneg (norm_nonneg _),fun h hh u => (hLim u).1 h hh,?_⟩
    exact fun u => (hLim u).2
  exact exists_slabMassGradient_spatialJets n hκ ρ hρ hPos B hB₀ hB q hq Y hEq

theorem exists_physicalMassSource_slabJets {T κ : ℝ} (n : ℕ) (hκ : 0 < κ)
    {ρ : ℝ → Space → ℝ} {J : SpaceTime → Space} {S : Variables ℝ}
    (hS : IsMassSource (timeMeasure T) ρ J S)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (q : List Space → spaceFirstL2 T) (hq : HasSpatialWeakDerivativesTo n q)
    (Y : TimeL2 T SpatialL2)
    (hQ : ∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (q []) t)
    (hY : ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x)) =ᵐ[volume] Y t) :
    let A (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ hA : ∀ l, MemLp (A l) ∞ (labelSlabMeasure T),
      (∀ l, StronglyMeasurable (A l)) →
      (∀ l, ∃ C : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x : Space => A l (t,x))) →
      ∃ U : List Space → spaceFirstL2 T, U [] = slabSpatialSlices T Y ∧ HasSpatialWeakDerivativesTo n U ∧
        ∀ l : List Space, l.length ≤ n →
          let B (j : List Space) := spaceFirstSlabMultiplier (hA j)
          let G := B [] (q l)+spatialWeakCommutator B (fun k => q k-U k) l
          (κ*‖U l‖ ≤ ‖(spatialGradientSlab T).starProjection G‖) ∧
          U l ∈ spatialGradientSlab T ∧
          (spatialGradientSlab T).starProjection (B [] (U l)) =
            (spatialGradientSlab T).starProjection G ∧
          ∀ᵐ t ∂timeMeasure T,
            let W := gradientSpace (volume : Measure Space)
            let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
            W.starProjection (M ((slabSpatialSlices T).symm (U l) t)) =
              W.starProjection ((slabSpatialSlices T).symm G t) :=
  exists_physicalProjectedGradient_slabJets n hκ hρ hPos q hq Y
    (massSource_slabProjected_slices hS hρ ((slabSpatialSlices T).symm (q [])) Y hQ hY)

end ChaplyginBlowup.Helmholtz
