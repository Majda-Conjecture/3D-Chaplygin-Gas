import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow
import ChaplyginBlowup.ExactPacketParticleRiccati
import ChaplyginBlowup.RayFlowRiccati
import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound
import ChaplyginBlowup.SoundSpeed

/-! The old center gradient in the second packet's moving frame has the
actual Riccati rate on the interior of the seed's first closed window. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem old_parent_momentum_on_open_slab {T : ℝ} {f : Flow} (solves : SolvesOn f T)
    {w : SpaceTime} (hw : w ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space)) :
    momentumResidual (Function.uncurry f.ρ) (Function.uncurry f.v) w = 0 := by
  let v := Function.uncurry f.v
  let ρ := Function.uncurry f.ρ
  let c (z : SpaceTime) := (ρ z)⁻¹
  have openSlab : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have nbh := openSlab.mem_nhds hw
  have subset : Ioo (0:ℝ) T ×ˢ (univ : Set Space) ⊆ Ico 0 T ×ˢ (univ : Set Space) :=
    prod_mono Ioo_subset_Ico_self Subset.rfl
  have dv := ((solves.smoothV.mono subset).contDiffAt nbh).differentiableAt (by simp)
  have dr := ((solves.smoothRho.mono subset).contDiffAt nbh).differentiableAt (by simp)
  have positive := solves.positiveRho w.1 (Ioo_subset_Ico_self hw.1) w.2
  have dc : DifferentiableAt ℝ c w := dr.inv positive.ne'
  have dt := (slice_derivative dv).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici (0:ℝ) w.1 hw.1.1.le)
  have law := (((solves_iff_sound_equations solves.positiveTime solves.smoothV solves.smoothRho
    solves.positiveRho).mp solves) w.1 (Ioo_subset_Ico_self hw.1) w.2).2
  change derivWithin (fun s => v (s,w.2)) (Ici 0) w.1+
    fderiv ℝ (fun y => v (w.1,y)) w.2 (v w) = c w • gradient (fun y => c (w.1,y)) w.2 at law
  rw [dt] at law
  have density : (fun y => (c y)⁻¹) = ρ := funext fun w => inv_inv _
  change momentumResidual ρ v w = 0
  rw [← density,momentumResidual_inv_sound_eq_soundResidual_fst dc]
  change materialDerivative v v w-c w • spatialGradient c w = 0
  rw [materialDerivative_eq_time_add_spatial_of_differentiableAt dv,spatialGradient_slice dc]
  exact sub_eq_zero.mpr law

set_option maxHeartbeats 13000000 in
theorem FirstOuterRayPhysicalFlow.center_gradient_riccati
    {μ S ℓ K Tseed : ℝ} {f : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry f.v))
    (hμ : 0 < μ) (solves : SolvesOn f Tseed) (window : S/μ ≤ Tseed)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 S) :
    let B (s : ℝ) := μ⁻¹ • fderiv ℝ (f.v (s/μ)) 0
    let H := slowPressureSpatialHessian μ f (τ,0)
    HasDerivAt B (-(H+(B τ).comp (B τ))) τ := by
  intro B H
  let v := Function.uncurry f.v
  let ρ := Function.uncurry f.ρ
  let X (w : SpaceTime) := ray.maps w.1 w.2
  let O := Ioo (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
  let U := Ioo (0:ℝ) Tseed ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hX : ContDiffOn ℝ ∞ X O := ray.smooth_forward.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hv : ContDiffOn ℝ ∞ v U := solves.smoothV.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hρ : ContDiffOn ℝ ∞ ρ U := solves.smoothRho.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have ρpos (w : SpaceTime) (hw : w ∈ U) : ρ w ≠ 0 :=
    (solves.positiveRho w.1 (Ioo_subset_Ico_self hw.1) w.2).ne'
  have hmap : MapsTo (flowLift X) O U := fun w hw => ⟨⟨hw.1.1,hw.1.2.trans_le window⟩,mem_univ _⟩
  have flow : EqOn (directional (1,0) X) (v ∘ flowLift X) O := by
    rintro ⟨t,x⟩ ht
    let a : Icc (0:ℝ) (S/μ) := ⟨t,Ioo_subset_Icc_self ht.1⟩
    have d := (hX.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp)
    have trace := (ray.regular.path_rate a x).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
    exact (slice_derivative d).deriv.symm.trans trace.deriv
  have htime : τ/μ ∈ Ioo (0:ℝ) (S/μ) :=
    ⟨div_pos hτ.1 hμ,div_lt_div_of_pos_right hτ.2 hμ⟩
  have phys := particleFlow_velocityJacobian_riccati hO hU hX hv hρ ρpos hmap flow
    (fun _ hw => old_parent_momentum_on_open_slab solves hw)
    (show (τ/μ,(0:Space)) ∈ O from ⟨htime,mem_univ _⟩)
  let J (s : ℝ) := velocityJacobian v (s,0)
  let P := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (τ/μ,0)
  have origin (s : ℝ) (hs : s ∈ Ioo (0:ℝ) (S/μ)) : X (s,0) = 0 :=
    ray.center_fixed ⟨s,Ioo_subset_Icc_self hs⟩
  have replace : (fun s => velocityJacobian v (flowLift X (s,0))) =ᶠ[𝓝 (τ/μ)] J := by
    filter_upwards [Ioo_mem_nhds htime.1 htime.2] with s hs
    change velocityJacobian v (s,X (s,0)) = J s
    rw [origin s hs]
  have phys' : HasDerivAt J (-(P+(J (τ/μ)).comp (J (τ/μ)))) (τ/μ) := by
    change HasDerivAt _ (-(velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (τ/μ,X (τ/μ,0))+
      (velocityJacobian v (τ/μ,X (τ/μ,0))).comp (velocityJacobian v (τ/μ,X (τ/μ,0))))) (τ/μ) at phys
    rw [origin _ htime] at phys
    exact phys.congr_of_eventuallyEq replace.symm
  have pressure : H = (μ^2)⁻¹ • P := by
    rw [show H = slowPressureSpatialHessian μ f (τ,0) from rfl,slowPressureSpatialHessian_eq_scaled]
    congr 1
    change fderiv ℝ (_root_.gradient (fun y => (1-((f.ρ (τ/μ) y)⁻¹)^2)/2)) 0 =
      fderiv ℝ (fun y => spatialGradient (chaplyginEnthalpy ρ) (τ/μ,y)) 0
    congr 1
    funext y
    have hy : (τ/μ,y) ∈ U := ⟨⟨htime.1,htime.2.trans_le window⟩,mem_univ _⟩
    have sm : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
      (contDiffOn_const.sub ((hρ.inv ρpos).pow 2)).div_const 2
    exact (spatialGradient_slice ((sm.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))).symm
  have dτ : HasDerivAt (fun s : ℝ => s/μ) μ⁻¹ τ := by
    simpa only [id_eq,one_div] using (hasDerivAt_id τ).div_const μ
  have rate := (phys'.scomp τ dτ).const_smul μ⁻¹
  have identity : μ⁻¹ • (μ⁻¹ • (-(P+(J (τ/μ)).comp (J (τ/μ))))) =
      -(H+(B τ).comp (B τ)) := by
    rw [pressure]
    change _ = -((μ^2)⁻¹ • P+(μ⁻¹ • J (τ/μ)).comp (μ⁻¹ • J (τ/μ)))
    rw [smul_comp,comp_smul]
    simp only [smul_neg,smul_add,smul_smul,pow_two,mul_inv_rev]
  rw [identity] at rate
  exact rate

end ChaplyginBlowup.Seed
