import ChaplyginBlowup.AcousticFinitePrincipal
import ChaplyginBlowup.AcousticPhysicalSlab

/-! Assemble the physical local symmetric slab from continuous finite
Sobolev traces of the background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem exists_bound_continuous_bcf {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] (F : I → Space →ᵇ E) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, ‖F t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_range hF.norm).bddAbove
  exact ⟨max C 0,le_max_right _ _,fun t x =>
    ((F t).norm_coe_le_norm x).trans ((hC (mem_range_self t)).trans (le_max_left _ _))⟩

set_option maxHeartbeats 12000000 in
/-- The exact local acoustic coefficients on the closed slab are generated
from spatial order three of the continuous background trace. This uses
continuity in the uniform spatial norms obtained by Sobolev embedding. -/
theorem exists_physicalAcousticSlab_of_finite_background {T : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo 3 (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ S : SymmetricSlabCoefficients T AcousticFibre,
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) x,
        S.principal t i x = acousticPrincipal (axis i) (c (t,x)) (v (t,x))) ∧
      ∀ (t : Icc (0:ℝ) T) (u : EnergySpace), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
        fun x => acousticLower (divergence (fun y => v (t,y)) x) (gradient (fun y => c (t,y)) x)
          (velocityJacobian v (t,x)) (u x) := by
  let I := Icc (0:ℝ) T
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let c₀ (t : I) (x : Space) := c (t,x)
  let v₀ (t : I) (x : Space) := v (t,x)
  let clip (t : ℝ) : I := projIcc 0 T hT t
  have hF (t : I) : ContDiff ℝ ∞ (F t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hTrace : HasContinuousBoundedSpatialDerivativesTo 1 F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by norm_num) G F hF hG hG₀
  have hV : HasContinuousBoundedSpatialDerivativesTo 1 v₀ := hTrace.map (WithLp.sndL 2 ℝ ℝ Space) hF
  have hC : HasContinuousBoundedSpatialDerivativesTo 1 c₀ := by
    have h := hTrace.map (WithLp.fstL 2 ℝ ℝ Space) hF
    change HasContinuousBoundedSpatialDerivativesTo 1 (fun t x => c₀ t x-1) at h
    simpa only [sub_add_cancel] using h.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  obtain ⟨Cc,hCc,hCr⟩ := hC [] (by simp)
  obtain ⟨Vv,hVv,hVr⟩ := hV [] (by simp)
  obtain ⟨Dc,hDc,hCD⟩ := (hC.fderiv hc) [] le_rfl
  obtain ⟨Dv,hDv,hVD⟩ := (hV.fderiv hv) [] le_rfl
  have hCcr (t : I) (x : Space) : Cc t x = c₀ t x := hCr t x
  have hVvr (t : I) (x : Space) : Vv t x = v₀ t x := hVr t x
  have hDcr (t : I) (x : Space) : Dc t x = fderiv ℝ (c₀ t) x := hCD t x
  have hDvr (t : I) (x : Space) : Dv t x = fderiv ℝ (v₀ t) x := hVD t x
  obtain ⟨C,hC₀,hCb⟩ := exists_bound_continuous_bcf Cc hCc
  obtain ⟨V,hV₀,hVb⟩ := exists_bound_continuous_bcf Vv hVv
  obtain ⟨Kc,hKc₀,hKcb⟩ := exists_bound_continuous_bcf Dc hDc
  obtain ⟨Kv,hKv₀,hKvb⟩ := exists_bound_continuous_bcf Dv hDv
  let dOp : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    ∑ i : Fin 3, (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (axis i))
  let kOp := (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let d (t : I) := dOp.compLeftContinuousBounded Space (Dv t)
  let k (t : I) := kOp.compLeftContinuousBounded Space (Dc t)
  have hd : Continuous d := (dOp.compLeftContinuousBounded Space).continuous.comp hDv
  have hk : Continuous k := (kOp.compLeftContinuousBounded Space).continuous.comp hDc
  have hdr (t : I) (x : Space) : d t x = divergence (v₀ t) x := by
    simp only [d,dOp,compLeftContinuousBounded_apply,hDvr,divergence,
      sum_apply,comp_apply,apply_apply,PiLp.proj_apply]
  have hkr (t : I) (x : Space) : k t x = gradient (c₀ t) x := by
    simp only [k,kOp,compLeftContinuousBounded_apply,hDcr]
    rfl
  let lower (t : I) (x : Space) := acousticLower (d t x) (k t x) (Dv t x)
  have hQ (t : I) : MemLp (lower t) ∞ (volume : Measure Space) :=
    acousticLower_coefficient_memLp (d t).continuous (k t).continuous (Dv t).continuous
      (fun x => by rw [← Real.norm_eq_abs]; exact (d t).norm_coe_le_norm x)
      (fun x => (k t).norm_coe_le_norm x) (fun x => (Dv t).norm_coe_le_norm x)
  let Q (t : I) := spatialCoefficientL2 (hQ t)
  have hQc : Continuous Q := by
    refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    let M (t : I) := ‖d t-d s‖+2*‖k t-k s‖+‖Dv t-Dv s‖
    have hMc : Continuous M := ((((hd.sub continuous_const).norm).add
      (((hk.sub continuous_const).norm).const_mul 2))).add ((hDv.sub continuous_const).norm)
    have hMs : M s = 0 := by simp [M]
    have hLim := hMc.tendsto s
    rw [hMs] at hLim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hLim
    change ‖spatialCoefficientL2 (hQ t)-spatialCoefficientL2 (hQ s)‖ ≤ M t
    rw [← spatialCoefficientL2_sub]
    apply spatialCoefficientL2_norm_le _ (by dsimp only [M]; positivity)
    exact Eventually.of_forall fun x => by
      change ‖lower t x-lower s x‖ ≤ M t
      simp only [lower,acousticLower_sub]
      refine (acousticLower_norm_le _ _ _).trans ?_
      rw [← Real.norm_eq_abs]
      exact add_le_add (add_le_add ((d t-d s).norm_coe_le_norm x)
        (mul_le_mul_of_nonneg_left ((k t-k s).norm_coe_le_norm x) (by norm_num)))
        ((Dv t-Dv s).norm_coe_le_norm x)
  obtain ⟨L,hL⟩ := (isCompact_range hQc.norm).bddAbove
  have hG₂ (t : I) : HasSpatialWeakDerivativesTo (0+2) (fun l => G l t) :=
    fun l e h => hG t l e (h.trans_le (by decide))
  choose A hAc hAr _hAd using fun i : Fin 3 =>
    exists_acousticPrincipal_finiteMultiplier_family 0 G hc hv hG₂ hG₀ (axis i)
  let P (t : ℝ) (i : Fin 3) (x : Space) := acousticPrincipal (axis i) (c₀ (clip t) x) (v₀ (clip t) x)
  have hCp (t : I) (x : Space) : |c₀ t x| ≤ C := by
    rw [← Real.norm_eq_abs,← hCcr t x]
    exact hCb t x
  have hVp (t : I) (x : Space) : ‖v₀ t x‖ ≤ V := by rw [← hVvr t x]; exact hVb t x
  have hMem (t : ℝ) (i : Fin 3) : MemLp (P t i) ∞ (volume : Measure Space) :=
    acousticPrincipal_coefficient_memLp (axis i) (hc (clip t)).continuous (hv (clip t)).continuous
      (hCp (clip t)) (hVp (clip t))
  have hEq (i : Fin 3) (t : ℝ) : spatialCoefficientL2 (hMem t i) = A i [] le_rfl (clip t) := by
    ext1 u
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (hMem t i) u,hAr i [] le_rfl (clip t) u] with x h₁ h₂
    change spatialCoefficientL2 (hMem t i) u x = A i [] le_rfl (clip t) u x
    exact h₁.trans h₂.symm
  let S : SymmetricSlabCoefficients T AcousticFibre := {
    principal := P
    principalMemLp := hMem
    principalContinuous := fun i => by
      have hCont : Continuous (fun t : ℝ => A i [] le_rfl (clip t)) := (hAc i [] le_rfl).comp continuous_projIcc
      rw [funext (hEq i)]
      exact hCont.continuousOn
    principalSpatial := fun t _ i => acousticPrincipal_contDiff (axis i)
      ((hc (clip t)).of_le (by simp)) ((hv (clip t)).of_le (by simp))
    principalSymmetric := fun t _ i x u w => acousticPrincipal_inner (axis i) (c₀ (clip t) x) (v₀ (clip t) x) u w
    principalBound := fun i => (V+C)*‖axis i‖
    principalNorm := fun t _ i => acousticPrincipal_coefficient_norm_le (axis i) (hMem t i)
      (hCp (clip t)) (hVp (clip t))
    derivativeBound := fun i => (Kv+Kc)*‖axis i‖
    derivativeBoundNonneg := fun _ => by positivity
    principalDerivativeNorm := fun t _ i x => acousticPrincipal_fderiv_norm_le (axis i)
      ((hc (clip t)).differentiable (by simp) x) ((hv (clip t)).differentiable (by simp) x)
      (by change ‖fderiv ℝ (c₀ (clip t)) x‖ ≤ Kc; rw [← hDcr (clip t) x]; exact hKcb (clip t) x)
      (by change ‖fderiv ℝ (v₀ (clip t)) x‖ ≤ Kv; rw [← hDvr (clip t) x]; exact hKvb (clip t) x)
    lower := fun t => Q (clip t)
    lowerContinuous := (hQc.comp continuous_projIcc).continuousOn
    lowerBound := max L 0
    lowerBoundNonneg := le_max_right _ _
    lowerNorm := fun t _ => (hL (mem_range_self (clip t))).trans (le_max_left _ _)
  }
  refine ⟨S,?_,?_⟩
  · intro t i x
    change acousticPrincipal (axis i) (c₀ (clip t) x) (v₀ (clip t) x) = _
    rw [show clip t = t from projIcc_of_mem hT t.property]
  · intro t u
    change (Q (clip t) u : Space → AcousticFibre) =ᵐ[volume] _
    rw [show clip t = t from projIcc_of_mem hT t.property]
    filter_upwards [spatialCoefficientL2_ae (hQ t) u] with x hx
    rw [show Q t u x = lower t x (u x) from hx]
    change acousticLower (d t x) (k t x) (Dv t x) (u x) = _
    rw [hdr,hkr,hDvr]
    rfl

end ChaplyginBlowup.Acoustic
