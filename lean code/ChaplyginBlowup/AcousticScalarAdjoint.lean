import ChaplyginBlowup.AcousticPhysicalSlab
import ChaplyginBlowup.NewtonianPoisson

/-! The scalar dual equation has the original mass flux after testing with
c⁻² times the physical test function. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Newtonian

private theorem scalar_principal_pair (c ξ : ℝ) (v : Space) (i : Fin 3) (u : AcousticFibre) :
    ⟪u,acousticPrincipal (axis i) c v (energyPairMap (ξ,0))⟫ =
      (-v i * u.fst + c * u.snd i) * ξ := by
  rw [acousticPrincipal_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_axis]
  simp only [WithLp.prod_inner_apply,Real.inner_apply,energyPairMap,ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply,WithLp.ofLp_toLp,
    WithLp.toLp_fst,WithLp.toLp_snd,WithLp.ofLp_fst,WithLp.ofLp_snd,
    inner_zero_right,inner_zero_left,mul_zero,zero_add,add_zero,real_inner_smul_right,inner_axis]
  ring

private theorem scalar_lower_pair (d ξ : ℝ) (k : Space) (A : Space →L[ℝ] Space)
    (u : AcousticFibre) :
    ⟪acousticLower d k A u,energyPairMap (ξ,0)⟫ = (d * u.fst - ⟪k,u.snd⟫) * ξ := by
  simp only [acousticLower_apply,WithLp.prod_inner_apply,Real.inner_apply]
  change (d * u.fst - ⟪k,u.snd⟫) * ξ + ⟪u.fst • k - A.adjoint u.snd,(0:Space)⟫ = _
  rw [inner_zero_right,add_zero]

set_option maxHeartbeats 3600000 in
/-- Pointwise pairing of the spatial formal adjoint with an actual scalar test. -/
theorem acousticScalarAdjoint_pair {c η : Space → ℝ} {v : Space → Space} {x : Space}
    (hc : DifferentiableAt ℝ c x) (hη : DifferentiableAt ℝ η x) (hv : DifferentiableAt ℝ v x)
    (u : AcousticFibre) :
    -(∑ i : Fin 3, (⟪u,acousticPrincipal (axis i) (c x) (v x)
      (energyPairMap (fderiv ℝ η x (axis i),0))⟫ +
      ⟪u,(fderiv ℝ (fun y => acousticPrincipal (axis i) (c y) (v y)) x (axis i))
        (energyPairMap (η x,0))⟫)) +
      ⟪acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x) u,energyPairMap (η x,0)⟫ =
    (⟪v x,gradient η x⟫ + 2 * divergence v x * η x) * u.fst -
      ⟪c x • gradient η x + (2 * η x) • gradient c x,u.snd⟫ := by
  have hAxis (g : Space) : ∑ i : Fin 3, g i • axis i = g := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr g
  have hPair (f g : Space) : ∑ i : Fin 3, f i * g i = ⟪f,g⟫ := by
    calc
      _ = ⟪∑ i : Fin 3, f i • axis i,g⟫ := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left,real_inner_comm g (axis i),inner_axis]
      _ = _ := by rw [hAxis]
  have hc₁ (i : Fin 3) : fderiv ℝ c x (axis i) = (gradient c x) i := by
    rw [← inner_gradient_left,inner_axis]
  have hη₁ (i : Fin 3) : fderiv ℝ η x (axis i) = (gradient η x) i := by
    rw [← inner_gradient_left,inner_axis]
  have hP (i : Fin 3) :
      ⟪u,acousticPrincipal (axis i) (c x) (v x) (energyPairMap (fderiv ℝ η x (axis i),0))⟫ =
        -(u.fst * (v x i * gradient η x i)) + c x * (u.snd i * gradient η x i) := by
    rw [scalar_principal_pair,hη₁]
    ring
  have hD (i : Fin 3) :
      ⟪u,(fderiv ℝ (fun y => acousticPrincipal (axis i) (c y) (v y)) x (axis i))
        (energyPairMap (η x,0))⟫ =
        -(u.fst * ((fderiv ℝ v x (axis i)) i * η x)) + η x * (gradient c x i * u.snd i) := by
    rw [acousticPrincipal_fderiv (axis i) hc hv,scalar_principal_pair,hc₁]
    ring
  simp only [hP,hD,scalar_lower_pair,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,hPair,inner_add_left,real_inner_smul_left]
  rw [show ∑ i : Fin 3, (fderiv ℝ v x (axis i)) i = divergence v x from rfl,
    real_inner_comm u.snd (gradient η x)]
  ring

set_option maxHeartbeats 3100000 in
/-- Rescale the scalar test by c⁻². The two factors of the background
derivative produce exactly the off-shell term 2γ in the mass equation. -/
theorem acousticScalarAdjoint_massRescaling {c φ : SpaceTime → ℝ} {v : SpaceTime → Space}
    {z : SpaceTime} (hc : DifferentiableAt ℝ c z) (hφ : DifferentiableAt ℝ φ z) (hn : c z ≠ 0)
    (u : AcousticFibre) :
    let η := fun w => (c w ^ 2)⁻¹ * φ w
    let p := (c z ^ 2)⁻¹ * u.fst
    let γ := spatialDivergence v z - materialDerivative v c z / c z
    u.fst * timePartial η z +
        (⟪v z,spatialGradient η z⟫ + 2 * spatialDivergence v z * η z) * u.fst -
        ⟪c z • spatialGradient η z + (2 * η z) • spatialGradient c z,u.snd⟫ =
      p * timePartial φ z -
        ⟪vectorFlux (c z) (v z) u.snd p,spatialGradient φ z⟫ + 2 * γ * p * φ z := by
  intro η p γ
  have hci : DifferentiableAt ℝ (fun w => (c w)⁻¹) z := hc.inv hn
  have heq : η = fun w => ((c w)⁻¹)^2 * φ w := by
    funext w
    rw [inv_pow]
  have hηD (d : SpaceTime) :
      fderiv ℝ η z d = (c z ^ 2)⁻¹ * fderiv ℝ φ z d -
        (2 * φ z / (c z ^ 3)) * fderiv ℝ c z d := by
    have hI := ((hasDerivAt_inv hn).hasFDerivAt.comp z hc.hasFDerivAt)
    have h := (hI.pow 2).mul hφ.hasFDerivAt
    have hF := h.fderiv
    change fderiv ℝ (fun w => ((c w)⁻¹)^2 * φ w) z = _ at hF
    rw [heq,hF]
    simp only [add_apply,comp_apply,Function.comp_apply,smul_apply,toSpanSingleton_apply,smul_eq_mul,
      nsmul_eq_mul,Nat.cast_ofNat]
    rw [show ((c z)⁻¹)^2 = (c z^2)⁻¹ by rw [inv_pow]]
    norm_num <;> field_simp [hn] <;> ring
  have hη' : DifferentiableAt ℝ η z := heq ▸ (hci.pow 2).mul hφ
  have hG : spatialGradient η z = (c z^2)⁻¹ • spatialGradient φ z -
      (2 * φ z / (c z^3)) • spatialGradient c z := by
    apply ext_inner_right ℝ
    intro w
    rw [spatialGradient_inner hη',inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      spatialGradient_inner hφ,spatialGradient_inner hc,hηD]
  have hT : timePartial η z = (c z^2)⁻¹ * timePartial φ z -
      (2 * φ z / (c z^3)) * timePartial c z := hηD (1,0)
  rw [hT,hG]
  dsimp only [η,p,γ]
  rw [materialDerivative_scalar hc]
  simp only [vectorFlux,inner_sub_right,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm (v z) (spatialGradient c z),
    real_inner_comm (v z) (spatialGradient φ z),real_inner_comm (u.snd) (spatialGradient φ z)]
  field_simp [hn]
  ring

end ChaplyginBlowup.Acoustic
