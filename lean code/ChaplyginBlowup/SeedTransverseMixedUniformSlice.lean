import ChaplyginBlowup.SeedPreparedTransverseMixedTime

/-! Pass from the zero-data estimate proportional to μ²t and the positive
time estimates to a single bound for use in the physical profile sum. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

theorem transverse_mixed_uniform_slice {τ τ₀ μ Ce Cp price weight Rv Rd Kt : ℝ}
    (hμ : 0 < μ) (leτ : τ ≤ τ₀) (hτ₀ : 0 ≤ τ₀) (hc : 0 ≤ Ce) (hp : 0 ≤ Cp)
    (hf : 0 ≤ price) (hw : 0 ≤ weight) (hv : 0 ≤ Rv) (vr : Rv ≤ Rd) (ht : 1 ≤ Kt)
    (b i : ℕ) (hi : i ≤ b) (t : Icc (0:ℝ) (τ/μ)) (u : SpaceTime → Space) :
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let z := Cp*(price*weight)
    let κA := (1+Kt^b)*(1+Ce*τ₀)*Cp*price
    SpatialGevreyL2 (fun x => u (t,x)) (Ce*(z*μ^2*(t:ℝ))) Rv →
    (∀ n, 0 < n → n ≤ b → SpatialGevreyL2
      (fun x => orderedDerivativeWithin S (List.replicate n ((1,0):SpaceTime)) u (t,x))
      (Kt^n*((1+Ce*τ₀)*z)*μ^2) ((8:ℝ)^n*Rd)) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) u (t,x))
      (μ^(if i=0 then 1 else 2 : ℕ)*(κA*weight)) ((8:ℝ)^b*Rd) := by
  intro S z κA value rates
  have rd₀ := hv.trans vr
  have kt₀ := zero_le_one.trans ht
  have low : 0 ≤ z := mul_nonneg hp (mul_nonneg hf hw)
  have t₀ := t.property.1
  have htime : (t:ℝ)*μ ≤ τ₀ := ((le_div_iff₀ hμ).mp t.property.2).trans leτ
  have b₁ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := b)
  have br : Rd ≤ (8:ℝ)^b*Rd := le_mul_of_one_le_left rd₀ b₁
  have ce₀ := mul_nonneg hc hτ₀
  have pre : Ce*τ₀ ≤ (1+Kt^b)*(1+Ce*τ₀) := by
    apply (show Ce*τ₀ ≤ 1+Ce*τ₀ by linarith).trans
    exact le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_right (pow_nonneg kt₀ _))
  have other : Kt^i ≤ 1+Kt^b := (pow_le_pow_right₀ ht hi).trans (le_add_of_nonneg_left zero_le_one)
  by_cases iz : i=0
  · subst i
    simp only [List.replicate_zero,orderedDerivativeWithin,ite_true,pow_one]
    apply spatialGevreyL2_mono (by positivity) hv _ (vr.trans br) value
    calc
      Ce*(z*μ^2*(t:ℝ)) = μ*((Ce*((t:ℝ)*μ))*Cp*price*weight) := by dsimp only [z]; ring
      _ ≤ μ*((Ce*τ₀)*Cp*price*weight) := by gcongr
      _ ≤ μ*(κA*weight) := by dsimp only [κA]; gcongr
  · rw [if_neg iz]
    have pos : 0 ≤ Kt^i*((1+Ce*τ₀)*z)*μ^2 := by positivity
    apply spatialGevreyL2_mono pos (by positivity) _
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) rd₀) (rates i (Nat.pos_of_ne_zero iz) hi)
    calc
      _ ≤ (1+Kt^b)*((1+Ce*τ₀)*z)*μ^2 := by gcongr
      _ = _ := by dsimp only [κA,z]; ring

end ChaplyginBlowup.Seed
