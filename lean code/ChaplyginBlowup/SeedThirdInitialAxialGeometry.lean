import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! At the initial face the first amplitude and its spatial self-interaction
have zero axial projection. Use the actual initial packet of the given history. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.initial_amplitude_axial
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ}
    {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hT : 0 < τ/μ) (hX : 2 ≤ X) :
    ∀ x : Space,
      a (0,x) = (μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x)) • axis 1 ∧
      m (0,x) = axis 0 ∧ ⟪axis 0,a (0,x)⟫_ℝ = 0 ∧
      ∀ d : Space, ⟪axis 0,velocityJacobian a (0,x) d⟫_ℝ = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,_,geom,phase0,_,_,_,_,one,initial,_⟩ := data
  have hν : 0 < angularWidth X := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hX) _)
  have hν' : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX))
  let f := profile (angularWidth X)
  obtain ⟨θ,hθ⟩ : ∃ θ, f θ ≠ 0 := by
    by_contra! h
    have e : f = fun _ => 0 := funext h
    have slope : deriv f 0 = (angularWidth X)⁻¹ := profile_slope_zero hν hν'
    rw [e,deriv_const] at slope
    exact (inv_pos.mpr hν).ne slope
  have amp (x : Space) : a (0,x) = (μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x)) • axis 1 := by
    have eq := congrArg Prod.fst (initial x θ)
    rw [one] at eq
    change f θ • a (0,x) = ((μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x))*f θ) • axis 1 at eq
    have h := congrArg (fun b : Space => (f θ)⁻¹ • b) eq
    simpa only [smul_smul,inv_mul_cancel₀ hθ,one_smul,show (f θ)⁻¹*((μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x))*f θ) =
      μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x) by field_simp] using h
  have h₀ : (0:ℝ) ∈ Icc 0 (τ/μ) := ⟨le_rfl,hT.le⟩
  let L := innerSL ℝ (axis 0)
  have orth : ⟪axis 0,axis 1⟫_ℝ = 0 := by
    rw [Newtonian.inner_axis]
    simp [axis]
  have axial (x : Space) : L (a (0,x)) = 0 := by
    change ⟪axis 0,a (0,x)⟫_ℝ = 0
    rw [amp,real_inner_smul_right,orth,mul_zero]
  have smooth : ContDiff ℝ ∞ (fun x : Space => a (0,x)) := contDiffOn_univ.mp
    (ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨h₀,mem_univ x⟩))
  intro x
  have normal : m (0,x) = axis 0 := by
    rw [(geom (0,x) ⟨h₀,mem_univ x⟩).1,show (fun y => φ (0,y)) = (EuclideanSpace.proj (0:Fin 3) : Space →L[ℝ] ℝ)
      from funext phase0]
    ext i
    rw [← Newtonian.inner_axis (gradient _ x) i,inner_gradient_left,(EuclideanSpace.proj (0:Fin 3) : Space →L[ℝ] ℝ).fderiv]
    change (axis i) 0 = (axis 0) i
    rw [← Newtonian.inner_axis (axis i) 0,← Newtonian.inner_axis (axis 0) i,real_inner_comm]
  refine ⟨amp x,normal,axial x,?_⟩
  intro d
  have hd := L.hasFDerivAt.comp x (smooth.differentiable (by simp) x).hasFDerivAt
  have zero : L ∘ (fun y : Space => a (0,y)) = fun _ => 0 := funext axial
  rw [zero] at hd
  exact congrArg (fun T : Space →L[ℝ] ℝ => T d) (hd.unique (hasFDerivAt_const (0:ℝ) x))

end ChaplyginBlowup.Seed
