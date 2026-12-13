import ChaplyginBlowup.CorrectedMaterialSobolevSum
import ChaplyginBlowup.MassProjectionSoundSlab

/-! The substitution between the two consecutive Dz inequalities. The only
velocity norm used on input is its square-integrable spatial Sobolev norm. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 2500000 in
theorem correctedMaterial_bound_of_source_and_velocity {T B κ ω L H : ℝ} {b m : ℕ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hB : 0 ≤ B) (hκ : 6 ≤ κ) (hκω : κ ≤ ω)
    (h₂l : 2*(2:ℝ)^b ≤ κ) (h₂h : 2*(2:ℝ)^m ≤ ω)
    (g₀ g₁ u qg F : TimeL2 T SpatialL2)
    (hp : ∀ {l h : ℝ}, HasSlabSobolevBounds b m g₁ l h →
      HasSlabSobolevBounds b m qg (κ*l) (ω*(h+B*l)))
    (hDz : ∀ (V₀ V₁ Z : List Space → spaceFirstL2 T),
      V₀ [] = slabSpatialSlices T g₀ → V₁ [] = slabSpatialSlices T g₁ → Z [] = slabSpatialSlices T (u-qg) →
      HasSpatialWeakDerivativesTo m V₀ → HasSpatialWeakDerivativesTo m V₁ → HasSpatialWeakDerivativesTo m Z →
      let f (k : ℕ) := labelTimeSobolevNorm V₀ k+labelTimeSobolevNorm Z k+labelTimeSobolevNorm V₁ k
      HasSlabSobolevBounds b m F (κ*f b) (ω*(f m+B*f b))) :
    let S := H+B*L
    HasSlabSobolevBounds b m g₀ (κ*L) (ω*S) → HasSlabSobolevBounds b m g₁ (κ*L) (ω*S) →
    HasSlabSobolevBounds b m u (κ*L) (ω*S) →
    HasSlabSobolevBounds b m (u-qg) (κ^3*L) (ω^4*S) ∧ HasSlabSobolevBounds b m F (κ^5*L) (ω^6*S) := by
  intro S hg₀ hg₁ hu
  have hκ₁ : 1 ≤ κ := by linarith
  have hω₁ := hκ₁.trans hκω
  have hκ₀ := zero_le_one.trans hκ₁
  have hω₀ := hκ₀.trans hκω
  have hS : 0 ≤ S := add_nonneg hH (mul_nonneg hB hL)
  have hBL : B*L ≤ S := le_add_of_nonneg_left hH
  have huₗ : κ*L ≤ κ^2*L := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hκ₁ (by decide : 1 ≤ 2)) hL
  have huₕ : ω*S ≤ ω^3*S := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hω₁ (by decide : 1 ≤ 3)) hS
  have hQ := hp hg₁
  have hqₗ : κ*(κ*L) ≤ κ^2*L := le_of_eq (by ring)
  have hqₕ : ω*(ω*S+B*(κ*L)) ≤ ω^3*S := by
    have ha : B*(κ*L) ≤ ω*S := by rw [mul_left_comm]; exact mul_le_mul hκω hBL (mul_nonneg hB hL) hω₀
    calc
      _ ≤ ω*(ω*S+ω*S) := mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) hω₀
      _ = 2*(ω^2*S) := by ring
      _ ≤ ω*(ω^2*S) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have join (K a x : ℝ) (n : ℕ) (hK : 0 ≤ K) (hx : 0 ≤ x) (ha : 2*a ≤ K) :
      a*(K^n*x+K^n*x) ≤ K^(n+1)*x := by
    calc
      _ = (2*a)*(K^n*x) := by ring
      _ ≤ K*(K^n*x) := mul_le_mul_of_nonneg_right ha (mul_nonneg (pow_nonneg hK _) hx)
      _ = _ := by rw [pow_succ]; ring
  have hz := ((hu.mono huₗ huₕ).sub (hQ.mono hqₗ hqₕ)).mono
    (join κ ((2:ℝ)^b) L 2 hκ₀ hL h₂l) (join ω ((2:ℝ)^m) S 3 hω₀ hS h₂h)
  refine ⟨hz,?_⟩
  obtain ⟨V₀,h₀,hV₀,hl₀,hh₀⟩ := hg₀
  obtain ⟨V₁,h₁,hV₁,hl₁,hh₁⟩ := hg₁
  obtain ⟨Z,hZ₀,hZ,hlz,hhz⟩ := hz
  have hl : κ*L ≤ κ^3*L := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hκ₁ (by decide : 1 ≤ 3)) hL
  have hh : ω*S ≤ ω^4*S := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hω₁ (by decide : 1 ≤ 4)) hS
  let f (j : ℕ) := labelTimeSobolevNorm V₀ j+labelTimeSobolevNorm Z j+labelTimeSobolevNorm V₁ j
  change labelTimeSobolevNorm Z b ≤ κ^3*L at hlz
  change labelTimeSobolevNorm Z m ≤ ω^4*S at hhz
  have hfixed : f b ≤ 3*(κ^3*L) := (add_le_add (add_le_add (hl₀.trans hl) hlz) (hl₁.trans hl)).trans_eq (by ring)
  have hhi : f m ≤ 3*(ω^4*S) := (add_le_add (add_le_add (hh₀.trans hh) hhz) (hh₁.trans hh)).trans_eq (by ring)
  have hbL : B*(κ^3*L) ≤ ω^4*S := by
    rw [mul_left_comm]
    exact mul_le_mul ((pow_le_pow_left₀ hκ₀ hκω 3).trans (pow_le_pow_right₀ hω₁ (by decide))) hBL (mul_nonneg hB hL) (by positivity)
  have hbg : B*f b ≤ 3*(ω^4*S) := calc
    _ ≤ B*(3*(κ^3*L)) := mul_le_mul_of_nonneg_left hfixed hB
    _ = 3*(B*(κ^3*L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbL (by norm_num)
  apply (hDz V₀ V₁ Z h₀ h₁ hZ₀ hV₀ hV₁ hZ).mono
  · calc
      κ*(f b) ≤ κ*(3*(κ^3*L)) := mul_le_mul_of_nonneg_left hfixed hκ₀
      _ = 3*(κ^4*L) := by ring
      _ ≤ κ*(κ^4*L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · calc
      ω*(f m+B*f b) ≤ ω*(3*(ω^4*S)+3*(ω^4*S)) :=
        mul_le_mul_of_nonneg_left (add_le_add hhi hbg) hω₀
      _ = 6*(ω^5*S) := by ring
      _ ≤ ω*(ω^5*S) := mul_le_mul_of_nonneg_right (hκ.trans hκω) (by positivity)
      _ = _ := by ring

end ChaplyginBlowup.Acoustic
