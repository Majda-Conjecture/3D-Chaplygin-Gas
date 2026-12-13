import ChaplyginBlowup.OpenAIGeometry.Assembly

/-! The negative target compression still has a quantitative margin
at the previous layer's activation in the outer iteration. -/

noncomputable section
namespace ChaplyginBlowup.Ray
open EulerPacketMovingFrame

theorem PhysicalGeometryConclusion.target_compression_on_activation_clock
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z Z₁ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁) :
    D.nextCompression ≤ -(40*(D.targetTime-D.t₀))⁻¹ := by
  have eps := D.epsilon_pos
  have target := D.target_pos
  have θ := D.Theta_pos
  have g : 0 ≤ D.G := zero_le_one.trans D.G_lower
  have part := mul_nonneg (mul_nonneg eps.le θ.le) (sq_nonneg (4*D.G))
  have raw : 16*(D.ε*D.Θ*(4*D.G)^2+D.d) ≤ 1/2 := D.error_le_half
  have dOne : D.d ≤ 1 := by linarith only [raw,part]
  have cap : 256*(D.ε*D.Θ*D.G^2) ≤ 1/2 := by nlinarith only [raw,D.d_nonneg]
  have gSq : D.G ≤ D.G^2 := by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right D.G_lower g
  have term : 0 ≤ D.ε*D.Θ*D.G^2 := mul_nonneg (mul_nonneg eps.le θ.le) (sq_nonneg _)
  have pay : (3*(D.G+D.d))*(40*(D.ε*D.target)) ≤ D.a := calc
    _ = (120*(D.ε*D.target))*(D.G+D.d) := by ring
    _ ≤ (120*(D.ε*D.Θ))*(2*D.G) := mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left D.target_le_Theta eps.le) (by norm_num))
      (by linarith only [dOne,D.G_lower]) (add_nonneg g D.d_nonneg) (by positivity)
    _ = 240*(D.ε*D.Θ*D.G) := by ring
    _ ≤ 240*(D.ε*D.Θ*D.G^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left gSq (mul_nonneg eps.le θ.le)) (by norm_num)
    _ ≤ 1/2 := by linarith only [cap,term]
    _ ≤ _ := D.a_lower
  have error : 3*(D.G+D.d) ≤ D.a/(40*(D.ε*D.target)) := (le_div_iff₀ (by positivity)).mpr pay
  have lead : D.a/(20*(D.ε*D.target)) ≤ D.targetShear*D.ε/(10*D.target) := calc
    _ = (D.a/(2*D.ε^2))*D.ε/(10*D.target) := by field_simp [eps.ne',target.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right D.target_shear_lower eps.le) (by positivity)
  have double : D.a/(20*(D.ε*D.target)) = 2*(D.a/(40*(D.ε*D.target))) := by
    field_simp [eps.ne',target.ne']; ring
  have clock : (40*(D.targetTime-D.t₀))⁻¹ = D.a/(40*(D.ε*D.target)) := by
    change (40*((D.t₀+(D.ε/D.a)*D.target)-D.t₀))⁻¹ = _
    rw [add_sub_cancel_left]
    field_simp [eps.ne',target.ne',D.a_pos.ne']
  rw [double] at lead
  rw [clock]
  have geometric := geometry.compression_bound
  rw [neg_div] at geometric
  linarith only [geometric,lead,error]

end ChaplyginBlowup.Ray
