import ChaplyginBlowup.SeedWeightedStateClass
import ChaplyginBlowup.OuterLocalizedClosedParticleFlow
import ChaplyginBlowup.SeedParticleFlowDisplacement

/-! Initialize the particle flow at the velocity of the actual Newton
solution, including both time faces. Both displacements use the small
Mach velocity bound on precisely the seed time interval. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal
namespace ChaplyginBlowup.Seed
open Acoustic

theorem WeightedSeedStateClass.velocity_jacobian {T aw R B : ℝ} {f : Flow} (ha : 0 ≤ aw)
    (h : WeightedSeedStateClass f T aw R B) :
    ∃ L : ℝ, 1 ≤ L ∧ Real.log L ≤ B ∧
      ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian (Function.uncurry f.v) (t,x)‖ ≤ L := by
  obtain ⟨ζ,H,K,A,joint,same,_,oneH,oneK,pa,cost,words⟩ := h
  let L := H*K*Real.exp A
  have ph := zero_lt_one.trans_le oneH
  have pk := zero_lt_one.trans_le oneK
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneH oneK)
    (Real.one_le_exp pa)
  have logL : Real.log L ≤ B := by
    simpa only [L,Real.log_mul (mul_pos ph pk).ne' (Real.exp_pos _).ne',Real.log_mul ph.ne' pk.ne',Real.log_exp] using cost
  refine ⟨L,hL,logL,?_⟩
  intro t x
  let proj := WithLp.sndL 2 ℝ ℝ Space
  have contraction : ‖proj‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
  have eq : f.v t = proj ∘ ζ 0 t := by
    funext y
    exact (congrArg (fun u : AcousticFibre => u.snd) (same t y)).symm
  have diff : DifferentiableAt ℝ (ζ 0 t) x :=
    ((joint.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) x
  have χ : 1 ≤ conjugatingWeight aw R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have bound := (words 0 1 t).2.2 x
  have first : ‖fderiv ℝ (ζ 0 t) x‖ ≤ L := by
    rw [norm_iteratedFDeriv_one] at bound
    exact (le_mul_of_one_le_left (norm_nonneg _) χ).trans (by
      simpa only [L,pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] using bound)
  change ‖fderiv ℝ (f.v t) x‖ ≤ L
  rw [eq,fderiv_comp x proj.differentiableAt diff,proj.fderiv]
  exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right contraction (norm_nonneg _)).trans
    ((one_mul _).le.trans first))

def HasInitializedSeedParticles (f : Flow) (T speed : ℝ) : Prop :=
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧ (∀ x, X (0,x) = x) ∧
      (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (f.v t (X (t,x))) I (t:ℝ)) ∧
      (∀ (t : I) x, IsUnit (velocityJacobian X (t,x))) ∧
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ speed*t ∧ ‖Y (t,x)-x‖ ≤ speed*t) ∧
      ∀ Ψ : ℝ → Space ≃ₜ Space, (∀ x, Ψ 0 x = x) →
        (∀ (t : I) x, HasDerivWithinAt (fun s => Ψ s x) (f.v t (Ψ t x)) I (t:ℝ)) → EqOn Ψ Φ I

theorem exists_smooth_particles_on_corrected_state {T aw R B speed : ℝ} {f : Flow}
    (hT : 0 < T) (ha : 0 ≤ aw) (speed₀ : 0 ≤ speed)
    (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry f.v) (Icc 0 T ×ˢ (univ : Set Space)))
    (bound : ∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) :
    HasInitializedSeedParticles f T speed := by
  unfold HasInitializedSeedParticles
  intro I S
  obtain ⟨L,one,_,jac⟩ := state.velocity_jacobian ha
  have speedAt (t : ℝ) (ht : t ∈ I) (x : Space) := bound ⟨t,ht⟩ x
  have jacAt (t : ℝ) (ht : t ∈ I) (x : Space) := jac ⟨t,ht⟩ x
  obtain ⟨Φ,_,_,sx,sy,start,ode,units,unique⟩ := exists_smooth_closed_particle_flow_of_velocity
    hT (Function.uncurry f.v) (⟨speed,speed₀⟩:ℝ≥0) (⟨L,zero_le_one.trans one⟩:ℝ≥0) smooth speedAt jacAt
  let X (z : SpaceTime) := Φ z.1 z.2
  have forward (t : I) (x : Space) : ‖X (t,x)-x‖ ≤ speed*t := by
    have h := Ray.particleFlow_displacement_le (v := Function.uncurry f.v) (X := X) ode speedAt
      (show (0:ℝ) ∈ I from ⟨le_rfl,hT.le⟩) t.property x
    have initial : X (0,x) = x := start x
    simpa only [initial,sub_zero,abs_of_nonneg t.property.1] using h
  refine ⟨Φ,sx,sy,start,fun t => ode t t.property,fun t => units t t.property,?_,?_⟩
  · intro t x
    refine ⟨forward t x,?_⟩
    have cap := forward t ((Φ t).symm x)
    change ‖Φ t ((Φ t).symm x)-(Φ t).symm x‖ ≤ _ at cap
    simpa only [(Φ t).apply_symm_apply,norm_sub_rev x] using cap
  · intro Ψ initial rate
    exact unique Ψ initial (fun t ht => rate ⟨t,ht⟩)

end ChaplyginBlowup.Seed
