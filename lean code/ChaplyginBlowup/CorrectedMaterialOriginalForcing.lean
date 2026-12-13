import ChaplyginBlowup.CorrectedMaterialSourceSubstitution
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Substitute the physical forcing and the preceding solution norm in the Dz
estimate. The three input estimates are the source and velocity bounds immediately
above the definition of z in the manuscript. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 2700000 in
theorem correctedMaterial_original_forcing_bound {T P B : ℝ} (hT : 0 < T) (hP : 2 ≤ P) (hB : 0 ≤ B)
    {b m p d a : ℕ} (g₀ g₁ u qg F : TimeL2 T SpatialL2)
    (src : List Space → TimeL2 T EnergySpace) (r : ℝ) (V : List Space → Trace T SpatialL2)
    (W : List Space → Trace T EnergySpace) (rate displacement : List Space → spaceFirstL2 T) :
    let X := ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)
    let C (n : ℕ) := P^(n*(m+1))*Real.exp ((n:ℝ)*X)
    let L := weightedInverseSourceSobolevNorm src b
    let H := weightedInverseSourceSobolevNorm src m+
      weightedInversePhysicalSobolevNorm (m-1) r V W rate displacement
    let S := H+B*L
    (∀ {l h : ℝ}, HasSlabSobolevBounds b m g₁ l h →
      HasSlabSobolevBounds b m qg (P^p*l) (P^(p*(m+1))*Real.exp (11*X)*(h+B*l))) →
    (∀ (V₀ V₁ Z : List Space → spaceFirstL2 T),
      V₀ [] = slabSpatialSlices T g₀ → V₁ [] = slabSpatialSlices T g₁ → Z [] = slabSpatialSlices T (u-qg) →
      HasSpatialWeakDerivativesTo m V₀ → HasSpatialWeakDerivativesTo m V₁ → HasSpatialWeakDerivativesTo m Z →
      let f (k : ℕ) := labelTimeSobolevNorm V₀ k+labelTimeSobolevNorm Z k+labelTimeSobolevNorm V₁ k
      HasSlabSobolevBounds b m F (P^d*f b) (P^(d*(m+1))*Real.exp (66*X)*(f m+B*f b))) →
    HasSlabSobolevBounds b m g₀ (P^a*L) (C a*S) → HasSlabSobolevBounds b m g₁ (P^a*L) (C a*S) →
    HasSlabSobolevBounds b m u (P^a*L) (C a*S) →
    let e := p+d+a+b+70
    HasSlabSobolevBounds b m (u-qg) (P^(3*e)*L) (C (4*e)*S) ∧
    HasSlabSobolevBounds b m F (P^(5*e)*L) (C (6*e)*S) := by
  intro X C L H S hp hF hg₀ hg₁ hu e
  let κ := P^e
  let ω := C e
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_two.trans hP
  have hx : 0 ≤ X := mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hL := weightedInverseSourceSobolevNorm_nonneg src b
  have hH := add_nonneg (weightedInverseSourceSobolevNorm_nonneg src m)
    (weightedInversePhysicalSobolevNorm_nonneg (r := r) hT.le (m-1) V W rate displacement)
  have hS : 0 ≤ S := add_nonneg hH (mul_nonneg hB hL)
  have hκ : 6 ≤ κ := (by norm_num : (6:ℝ) ≤ 2^3).trans ((pow_le_pow_left₀ zero_le_two hP _).trans
    (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega)))
  have hh (i k : ℕ) (hi : i ≤ e) (hk : k ≤ e) :
      P^(i*(m+1))*Real.exp ((k:ℝ)*X) ≤ ω := by
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hi))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hx)) (Real.exp_pos _).le (by positivity)
  have hκω : κ ≤ ω := (pow_le_pow_right₀ hP₁ (Nat.le_mul_of_pos_right e (Nat.succ_pos m))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg e) hx)))
  have h₂ (j : ℕ) : 2*(2:ℝ)^j ≤ P^(j+1) := by
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_left₀ zero_le_two hP _
  have h₂l : 2*(2:ℝ)^b ≤ κ := (h₂ b).trans (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega))
  have h₂h : 2*(2:ℝ)^m ≤ ω := (h₂ m).trans
    ((pow_le_pow_right₀ hP₁ (Nat.le_mul_of_pos_left (m+1) (by dsimp only [e]; omega : 0 < e))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg e) hx))))
  have hData {g : TimeL2 T SpatialL2} (h : HasSlabSobolevBounds b m g (P^a*L) (C a*S)) :
      HasSlabSobolevBounds b m g (κ*L) (ω*S) :=
    h.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega : a ≤ e)) hL)
      (mul_le_mul_of_nonneg_right (hh a a (by dsimp only [e]; omega) (by dsimp only [e]; omega)) hS)
  obtain ⟨hZ,hDz⟩ := correctedMaterial_bound_of_source_and_velocity hL hH hB hκ hκω h₂l h₂h
    g₀ g₁ u qg F (fun {l h} hv => by
      obtain ⟨V',h₀',hV',hl',hh'⟩ := hv
      have hl := (labelTimeSobolevNorm_nonneg V' b).trans hl'
      have hr := add_nonneg ((labelTimeSobolevNorm_nonneg V' m).trans hh') (mul_nonneg hB hl)
      exact (hp ⟨V',h₀',hV',hl',hh'⟩).mono
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega : p ≤ e)) hl)
        (mul_le_mul_of_nonneg_right (hh p 11 (by dsimp only [e]; omega) (by dsimp only [e]; omega)) hr))
    (fun V₀ V₁ Z h₀ h₁ hz hV₀ hV₁ hZ => by
      let f (k : ℕ) := labelTimeSobolevNorm V₀ k+labelTimeSobolevNorm Z k+labelTimeSobolevNorm V₁ k
      have hf (j : ℕ) : 0 ≤ f j := add_nonneg (add_nonneg (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _))
        (labelTimeSobolevNorm_nonneg _ _)
      exact (hF V₀ V₁ Z h₀ h₁ hz hV₀ hV₁ hZ).mono (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega : d ≤ e)) (hf b))
        (mul_le_mul_of_nonneg_right (hh d 66 (by dsimp only [e]; omega) (by dsimp only [e]; omega))
          (add_nonneg (hf m) (mul_nonneg hB (hf b)))))
    (hData hg₀) (hData hg₁) (hData hu)
  have hlo (k : ℕ) : κ^k = P^(k*e) := by dsimp only [κ]; rw [← pow_mul,Nat.mul_comm e k]
  have hhi (k : ℕ) : ω^k = C (k*e) := by
    dsimp only [ω,C]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.cast_mul]
    congr 2 <;> ring
  exact ⟨by simpa only [hlo,hhi] using hZ,by simpa only [hlo,hhi] using hDz⟩

end ChaplyginBlowup.Acoustic
