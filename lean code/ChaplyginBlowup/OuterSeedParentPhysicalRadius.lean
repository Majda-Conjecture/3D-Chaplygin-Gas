import ChaplyginBlowup.OuterSharpSeedPhysicalRadius
import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound
import ChaplyginBlowup.AcousticOriginalResidualIdentity

/-! Pay the physical seed weight losses on the actual unperturbed parent.
The exact continuity equation supplies both mass-residual bounds. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace ENNReal
namespace ChaplyginBlowup.Acoustic

/-- On an exact physical background the relative mass residual vanishes in
the open slab, hence its essential supremum and accumulated mass cost vanish. -/
theorem exact_flow_mass_costs {w : Flow} {T : ℝ} (sol : SolvesOn w T) :
    let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
    let v (z : SpaceTime) := w.v z.1 z.2
    let γ := relativeMassResidual (fun z => (c z)⁻¹) v
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space), γ z = 0) ∧
      lpNorm γ ⊤ (slabVolume T) = 0 ∧ ManuscriptNewtonTrialLowGeometry.massIntegral T c v = 0 := by
  intro c v γ
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have sub : O ⊆ Ico 0 T ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Ico_self Subset.rfl
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have smooth : ContDiffOn ℝ ∞ c O := (sol.smoothRho.mono sub).inv
    (fun z hz => (sol.positiveRho z.1 (sub hz).1 z.2).ne')
  have eqs := (solves_iff_sound_equations sol.positiveTime sol.smoothV sol.smoothRho sol.positiveRho).mp sol
  have interior (z : SpaceTime) (hz : z ∈ O) : γ z = 0 := by
    have dc := (smooth.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have pos : c z ≠ 0 := inv_ne_zero (sol.positiveRho z.1 (sub hz).1 z.2).ne'
    have der : derivWithin (fun t => c (t,z.2)) (Ici 0) z.1 = directional (1,0) c z :=
      (slice_derivative dc).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ (sub hz).1.1)
    have eq : materialDerivative v c z = c z*spatialDivergence v z := by
      rw [materialDerivative_eq_time_add_spatial_of_differentiableAt dc,← der]
      exact (eqs z.1 (sub hz).1 z.2).1
    change relativeMassResidual (fun y => (c y)⁻¹) v z = 0
    rw [relativeMassResidual_inv_sound_of_ne_zero pos,eq]
    field_simp
    ring
  have zero : γ =ᵐ[slabVolume T] (0 : SpaceTime → ℝ) := ae_slab_of_forall_interior interior
  have meas : AEStronglyMeasurable γ (slabVolume T) := aestronglyMeasurable_zero.congr zero.symm
  refine ⟨interior,?_,?_⟩
  · simp only [lpNorm,if_pos meas,eLpNorm_congr_ae zero,eLpNorm_zero,ENNReal.toReal_zero]
  · rw [ManuscriptNewtonTrialLowGeometry.massIntegral,intervalIntegral.integral_of_le sol.positiveTime.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht
    have h : (fun x => γ (t,x)) = (0 : Space → ℝ) := funext fun x => interior (t,x) ⟨ht,mem_univ x⟩
    change lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) = 0
    rw [h,lpNorm_zero]

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxHeartbeats 6000000 in
/-- The selected parent pays both quarter-margins at R = X/μ. The
threshold is uniform in Mach, cutoff, and the choice of prepared history. -/
theorem PreparedFiniteSeedHistory.parent_weight_radius
    {d D C Cinv κmin speed A Q At Qt B R P r M Mt : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C) (hi : 0 ≤ Cinv) (hκ : 0 < κmin)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧ ∀ {X τ μ aw : ℝ}, Xmin ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 →
    |aw| ≤ (3:ℝ)/2 → ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support →
    let T := τ/μ
    let Rwt := μ⁻¹*X
    let v (z : SpaceTime) := w.v z.1 z.2
    let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient aw Rwt z.2⟫
    max (max 1 T) (2+speed*T) ≤ Rwt ∧
    ∀ κ : ℝ, κmin ≤ κ →
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*
        ((cap*|aw|/2)*Real.sqrt T/Rwt) ≤ 1/4 ∧
      Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*lpNorm
        (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨H,Dv,hH,hDv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let Amax := max speed (max H (3*(H*Dv)))
  have hsmall : H ≤ Amax := (le_max_left _ _).trans (le_max_right _ _)
  have hlarge : 3*(H*Dv) ≤ Amax := (le_max_right _ _).trans (le_max_right _ _)
  have hAmax := hH.le.trans hsmall
  obtain ⟨Xmin,x2,radius⟩ := exists_seed_radius_at_physical_mach_power hd hD hC hi hκ
    (E := 1) zero_le_one hAmax 0
  refine ⟨Xmin,x2,?_⟩
  intro X τ μ aw hx ht t6 hμ hμ₁ haw N w φ m a P₂ V support data T Rwt v c cap β
  have Tpos : 0 < T := div_pos ht hμ
  have rates := velocity ht hμ hμ₁ data
  have value (z : SpaceTime) (hz : z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space)) : ‖v z‖ ≤ Amax*μ := by
    have g := rates ⟨z.1,Ioo_subset_Icc_self hz.1⟩ 0 le_rfl [] z.2
    exact (show ‖v z‖ ≤ H*μ by simpa [v,orderedDerivativeWithin,orderedDerivative] using g).trans
      (mul_le_mul_of_nonneg_right hsmall hμ.le)
  have grad (z : SpaceTime) (hz : z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space)) :
      ‖velocityJacobian v z‖ ≤ Amax*μ := by
    have single (i : Fin 3) : ‖velocityJacobian v z (axis i)‖ ≤ (H*μ)*Dv := by
      have g := rates ⟨z.1,Ioo_subset_Icc_self hz.1⟩ 0 le_rfl [i] z.2
      simpa [v,velocityJacobian,orderedDerivativeWithin,orderedDerivative,directional] using g
    have bound := (opNorm_le_sum_axis (velocityJacobian v z)).trans (Finset.sum_le_sum (fun i _ => single i))
    calc
      _ ≤ ∑ _ : Fin 3, ((H*μ)*Dv) := bound
      _ = (3*(H*Dv))*μ := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlarge hμ.le
  obtain ⟨_,_,_,sol,_⟩ := data
  obtain ⟨_,g0,mass⟩ := exact_flow_mass_costs sol
  change lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) = 0 at g0
  change ManuscriptNewtonTrialLowGeometry.massIntegral T c v = 0 at mass
  have good := radius hx hμ hμ₁ Tpos.le (div_le_div_of_nonneg_right t6 hμ.le) haw
  have cone : 2+speed*T ≤ 2+Amax*(1+T) :=
    add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_max_left _ _) Tpos.le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hAmax))
  refine ⟨?_,?_⟩
  · simpa only [Nat.mul_zero,Nat.zero_add,pow_one] using
      (max_le_max le_rfl cone).trans good.1
  · intro κ hk
    have answer := good.2 c v κ hk (ae_slab_of_forall_interior value)
      (by simpa only [pow_zero,mul_one] using ae_slab_of_forall_interior grad)
      (by simpa only [g0,mul_zero] using hAmax)
      (by rw [mass,Real.exp_zero])
    simpa only [Nat.mul_zero,Nat.zero_add,pow_one] using answer

end ChaplyginBlowup.Seed
