import ChaplyginBlowup.OpenAIGeometry.Assembly
import ChaplyginBlowup.TimeSobolevTrace

/-! Use the actual slow profile after activation, and its value one on
the original history. Clamping the time at activation gives one continuous trace. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Ray

open TimeSobolev EulerPacketMovingFrame

variable {L : Type*} {D : PhysicalGeometryData L} {f₀ f₁ Z Z₁ : ℝ → ℝ}

private theorem activation_le_geometry_end : D.t₀ ≤ D.time D.H := by
  change D.t₀ ≤ D.t₀+(D.ε/D.a)*D.H
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg D.epsilon_pos.le D.a_pos.le) D.horizon_pos.le)

private theorem clampedSlowTime_mem {T μ : ℝ} (hμ : 0 ≤ μ) (hEnd : μ*T ≤ D.time D.H)
    (t : Icc (0:ℝ) T) : max D.t₀ (μ*t) ∈ Icc D.t₀ (D.time D.H) :=
  ⟨le_max_left _ _,max_le activation_le_geometry_end
    ((mul_le_mul_of_nonneg_left t.property.2 hμ).trans hEnd)⟩

/-- The physical-time normalization on the original closed slab. -/
def geometryActivationWeight (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁)
    {T μ : ℝ} (hμ : 0 ≤ μ) (hEnd : μ*T ≤ D.time D.H) : Trace T ℝ :=
  ⟨fun t => physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t)),by
    have h : Continuous (fun t : Icc (0:ℝ) T => max D.t₀ (μ*t)) :=
      continuous_const.max (continuous_const.mul continuous_subtype_val)
    apply continuousOn_univ.mp
    exact hGeometry.physical_profile_continuous.comp h.continuousOn
      (fun t _ => clampedSlowTime_mem hμ hEnd t)⟩

theorem geometryActivationWeight_pos (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁)
    {T μ : ℝ} (hμ : 0 ≤ μ) (hEnd : μ*T ≤ D.time D.H) (t : Icc (0:ℝ) T) :
    0 < geometryActivationWeight hGeometry hμ hEnd t :=
  hGeometry.physical_profile_positive _ (clampedSlowTime_mem hμ hEnd t)

theorem geometryActivationWeight_eq_one (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁)
    {T μ : ℝ} (hμ : 0 ≤ μ) (hEnd : μ*T ≤ D.time D.H) (t : Icc (0:ℝ) T) (ht : μ*t ≤ D.t₀) :
    geometryActivationWeight hGeometry hμ hEnd t = 1 := by
  change physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t)) = 1
  rw [max_eq_left ht]
  simpa only [physicalProfile,scaledTime,sub_self,mul_zero] using hGeometry.initial_values.2.2.1

theorem geometryActivationWeight_eq_forward (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁)
    {T μ : ℝ} (hμ : 0 ≤ μ) (hEnd : μ*T ≤ D.time D.H) (t : Icc (0:ℝ) T) (ht : D.t₀ ≤ μ*t) :
    geometryActivationWeight hGeometry hμ hEnd t = physicalProfile Z D.t₀ D.a D.ε (μ*t) := by
  change physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t)) = _
  rw [max_eq_right ht]

end ChaplyginBlowup.Ray
