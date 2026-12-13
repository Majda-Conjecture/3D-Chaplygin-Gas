import ChaplyginBlowup.OuterSeedFirstPacketNormalization
import ChaplyginBlowup.OuterSeedFirstPacketPhysicalSpatial
import ChaplyginBlowup.OuterSeedFirstRayPhaseMargin
import ChaplyginBlowup.ProfileTimeSpaceCommutation

/-! Low first-wave bounds come from the actual geometric amplitude and
parent flow, before the truncation order and frequency are selected. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- The actual first amplitude retains the localization factor in its
low bound, using the same geometric propagator and parent particle map. -/
theorem FirstOuterRayPhysicalFlow.leading_amplitude_norm_le
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let I := Icc (0:ℝ) (S/μ)
    let D := ray.data
    let A := μ*(8*Real.exp 6*ℓ*D.hchild/D.s₀)*(560*D.Θ^10/D.ε)
    ∀ (t : I) x, ‖a (t,x)‖ ≤ A := by
  intro I D A
  obtain ⟨F,F₁,Z,Z₁,geometry⟩ := ray.geometry
  have hEnd : μ*(S/μ) ≤ D.time D.H := by
    rw [ray.horizon]
    field_simp
    exact le_rfl
  intro t x
  have hTime : μ*(t:ℝ) ∈ Icc D.t₀ (D.time D.H) := by
    rw [ray.start]
    exact ⟨mul_nonneg hμ.le t.property.1,(mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans hEnd⟩
  have propagation (y : Metric.closedBall (0:Space) ℓ) :
      ‖D.w y (μ*t)‖ ≤ (560*D.Θ^10/D.ε)*geometryActivationWeight geometry hμ.le hEnd t := by
    have bound := geometry.tangent_propagator y (D.w y) (D.velocity_equation y)
      (D.initial_tangent y) D.t₀ (μ*t) ⟨le_rfl,hTime.1.trans hTime.2⟩ hTime hTime.1
    have start : physicalProfile Z D.t₀ D.a D.ε D.t₀ = 1 := by
      simpa only [physicalProfile,scaledTime,sub_self,mul_zero] using geometry.initial_values.2.2.1
    have initial : ‖D.w y D.t₀‖ = 1 := by
      change ‖ray.data.w y ray.data.t₀‖ = 1
      rw [ray.start,ray.amplitude_initial]
      simp only [axis,PiLp.norm_single,norm_one]
    rw [start,initial,div_one,mul_one] at bound
    rw [geometryActivationWeight_eq_forward geometry hμ.le hEnd t hTime.1]
    exact bound
  have onFlow (y : Metric.closedBall (0:Space) ℓ) : ‖a (t,ray.maps t y)‖ ≤ A := by
    have cut := SpatialCutoff.cutoff_range (ℓ⁻¹ • (y:Space))
    have gram₀ : 0 ≤ 560*D.Θ^10/D.ε := div_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg D.Theta_pos.le _)) D.epsilon_pos.le
    rw [hProfiles.2.2.2.1 t y,norm_smul,Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hμ.le hProfiles.1.le) cut.1)]
    calc
      _ ≤ (μ*D.amplitude)*‖D.w y (μ*t)‖ := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg hμ.le hProfiles.1.le) cut.2) (norm_nonneg _)
      _ ≤ (μ*D.amplitude)*((560*D.Θ^10/D.ε)*geometryActivationWeight geometry hμ.le hEnd t) :=
        mul_le_mul_of_nonneg_left (propagation y) (mul_nonneg hμ.le hProfiles.1.le)
      _ = (μ*(560*D.Θ^10/D.ε))*(D.amplitude*geometryActivationWeight geometry hμ.le hEnd t) := by ring
      _ ≤ (μ*(560*D.Θ^10/D.ε))*(8*Real.exp 6*D.δ*D.hchild/D.s₀) :=
        mul_le_mul_of_nonneg_left (geometryActivationWeight_amplitude_le geometry hμ.le hEnd t)
          (mul_nonneg hμ.le gram₀)
      _ = A := by rw [ray.amplitude_radius]; dsimp only [A]; ring
  by_cases hy : (ray.maps t).symm x ∈ Metric.closedBall (0:Space) ℓ
  · simpa only [Homeomorph.apply_symm_apply] using onFlow ⟨(ray.maps t).symm x,hy⟩
  · have off : x ∉ (ray.maps t : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2) := by
      rintro ⟨y,hy',hxy⟩
      apply hy
      rw [← hxy,(ray.maps t).symm_apply_apply]
      exact Metric.closedBall_subset_closedBall (by linarith only [hℓ]) hy'
    have zero := (ray.leading_amplitude_support hℓ hℓ₁
      ((norm_nonneg _).trans (ray.distortion t (0:Space)).1) hProfiles t).1 x off
    simpa only [zero,norm_zero] using (norm_nonneg _).trans (onFlow D.center)

/-- The full closed-time phase derivative uses the same inverse parent
map and its material transport equation. -/
theorem FirstOuterRayPhysicalFlow.closed_phase_first_derivative_le
    {μ S ℓ K Vcap : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hK : 0 < K) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let φ (z : SpaceTime) := innerSL ℝ n₀ (Y z)
    (∀ z ∈ Ω, ‖v z‖ ≤ Vcap) → ∀ z ∈ Ω,
      ‖fderivWithin ℝ φ Ω z‖ ≤ K*(1+Vcap) := by
  intro Ω Y φ hV z hz
  have phase := ray.closed_material_phase n₀
  let A := fderivWithin ℝ φ Ω z
  have space : ‖A.comp (inr ℝ ℝ Space)‖ ≤ K := by
    rw [← fderiv_spaceSlice (phase.1.differentiableOn (by simp)) hz.1 z.2,
      (phase.2.2.2.1 ⟨z.1,hz.1⟩ z.2).fderiv,innerSL_apply_norm]
    exact (ray.closed_phase_normal_bounds hK ⟨z.1,hz.1⟩ z.2).2
  have material : A (1,v z) = 0 := phase.2.2.2.2.2.1 hz
  have time_eq : A (1,0) = -(A.comp (inr ℝ ℝ Space) (v z)) := by
    change A (1,0) = -A (0,v z)
    have add := A.map_add (1,0) (0,v z)
    simp only [Prod.mk_add_mk,add_zero,zero_add] at add
    linarith only [material,add]
  have time : ‖A (1,0)‖ ≤ K*Vcap := by
    rw [time_eq,norm_neg]
    exact ((A.comp (inr ℝ ℝ Space)).le_opNorm (v z)).trans
      (mul_le_mul space (hV z hz) (norm_nonneg _) hK.le)
  have total : ‖A‖ ≤ ‖A (1,0)‖+‖A.comp (inr ℝ ℝ Space)‖ := by
    apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro q
    have split : q = q.1 • ((1,0):SpaceTime)+(0,q.2) := by ext <;> simp
    have lin : A q = q.1 • A (1,0)+(A.comp (inr ℝ ℝ Space)) q.2 := by
      conv_lhs => rw [split,map_add,map_smul]
      rfl
    rw [lin,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _)
    · exact ((A.comp (inr ℝ ℝ Space)).le_opNorm q.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le q) (norm_nonneg _))
  exact (total.trans (add_le_add time space)).trans_eq (by ring)

/-- The angular derivative cancels exactly one localization factor in
the actual leading amplitude. The bound is independent of the frequency
and the number of completed profiles. -/
theorem FirstOuterRayPhysicalFlow.leading_fast_derivative_le
    {μ S ℓ K Vcap : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 < K)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let φ (z : SpaceTime) := innerSL ℝ n₀ (Y z)
    let D := ray.data
    (∀ z ∈ Ω, ‖v z‖ ≤ Vcap) → ∀ θ z, z ∈ Ω →
      |deriv (Angle.profile ℓ) θ| * ‖a z‖*‖fderivWithin ℝ φ Ω z‖ ≤
        μ*(8*Real.exp 6*D.hchild/D.s₀)*(560*D.Θ^10/D.ε)*(K*(1+Vcap)) := by
  intro Ω Y φ D hV θ z hz
  have hSlope : |deriv (Angle.profile ℓ) θ| ≤ ℓ⁻¹ := by
    rw [Angle.deriv_profile hℓ hℓ₁]
    exact abs_le.mpr ⟨(neg_le_neg ((one_le_inv₀ hℓ).mpr hℓ₁)).trans
      (Angle.slope_bounds hℓ hℓ₁ θ).1,(Angle.slope_bounds hℓ hℓ₁ θ).2⟩
  have hAmp := ray.leading_amplitude_norm_le hμ hℓ hℓ₁ hProfiles ⟨z.1,hz.1⟩ z.2
  have hPhase := ray.closed_phase_first_derivative_le hK hV z hz
  calc
    _ ≤ ℓ⁻¹*(μ*(8*Real.exp 6*ℓ*D.hchild/D.s₀)*(560*D.Θ^10/D.ε))*(K*(1+Vcap)) :=
      mul_le_mul (mul_le_mul hSlope hAmp (norm_nonneg _) (inv_nonneg.mpr hℓ.le)) hPhase
        (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hℓ.le) ((norm_nonneg _).trans hAmp))
    _ = (ℓ⁻¹*ℓ)*(μ*(8*Real.exp 6*D.hchild/D.s₀)*(560*D.Θ^10/D.ε)*(K*(1+Vcap))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hℓ.ne',one_mul]

end ChaplyginBlowup.Seed
