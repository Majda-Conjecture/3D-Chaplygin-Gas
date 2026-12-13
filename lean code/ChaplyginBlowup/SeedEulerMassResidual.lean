import ChaplyginBlowup.LagrangianMassTransport
import ChaplyginBlowup.SoundSpeed

/-! The relative mass residual of an actual Euler flow vanishes at every
interior spacetime point, with the same density and velocity as in SolvesOn. -/
noncomputable section
open Set ContinuousLinearMap
open scoped Topology ContDiff
namespace ChaplyginBlowup
open Acoustic

theorem SolvesOn.relative_mass_residual_zero {u : Flow} {T : ℝ} (hu : SolvesOn u T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    relativeMassResidual (Function.uncurry u.ρ) (Function.uncurry u.v) (t,x) = 0 := by
  let density := Function.uncurry u.ρ
  have nb : Ico (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 (t,x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) from ⟨ht,mem_univ x⟩))
      (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have dr : DifferentiableAt ℝ density (t,x) := (hu.smoothRho.contDiffAt nb).differentiableAt (by simp)
  have dv := (hu.smoothV.contDiffAt nb).differentiableAt (by simp)
  have sρ := dr.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have sv := dv.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have dt : derivWithin (fun s => u.ρ s x) (Ici 0) t = fderiv ℝ density (t,x) (1,0) :=
    (hasDerivAt_timeSlice dr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht.1.le)
  have dx : fderiv ℝ (u.ρ t) x (u.v t x) = fderiv ℝ density (t,x) (0,u.v t x) :=
    congrArg (fun L : Space →L[ℝ] ℝ => L (u.v t x)) sρ.fderiv
  have eq := hu.mass t ⟨ht.1.le,ht.2⟩ x
  rw [divergence_scalar_velocity (ρ := u.ρ t) (v := u.v t) sρ.differentiableAt sv.differentiableAt,dt,dx] at eq
  apply (div_eq_zero_iff).2
  left
  change fderiv ℝ density (t,x) (1,u.v t x) + u.ρ t x * divergence (u.v t) x = 0
  rw [show ((1,u.v t x) : SpaceTime) = (1,0)+(0,u.v t x) by simp,map_add]
  linarith only [eq]

end ChaplyginBlowup
