import ChaplyginBlowup.NewtonUniformTranslatedInverseRadiusLoss
import ChaplyginBlowup.NewtonCarlemanReadoutNormalization

/-! The right inverse uses the total state. The radius loss absorbs
the fixed profile budget and the current correction ball. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X Y : ℕ → Type*}
  [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]

set_option maxHeartbeats 6800000 in
theorem exists_carlemanOrderNorm_translated_tame_inverse_uniformRadiusLoss
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq a δ : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G → 1 ≤ a → 0 < δ → a+δ ≤ 2 →
      ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {X Y : ℕ → Type*} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
        (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F),
      (∀ m, Function.Injective (P m)) → (∀ m, Function.Injective (Q m)) →
      ∀ (base z w : E) (f : F) (Z W : ∀ m, X m) (S : ∀ m, Y m),
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B*G)) →
      carlemanOrderNorm (a*G) freq P z ≤ 1 →
      (∀ m, P m (Z m) = base+z) → (∀ m, P m (W m) = w) → (∀ m, Q m (S m) = f) →
      (∀ m, ‖W m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
        (‖S m‖+(1+‖Z (m+2)‖)*‖S 0‖)) →
      carlemanOrderNorm ((a+δ)*G) freq P w ≤
        ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*carlemanOrderNorm (a*G) freq Q f := by
  obtain ⟨K,hK,hLoss⟩ := exists_carlemanNorm_translated_tame_inverse_radiusLoss hC hB
  refine ⟨K,hK,?_⟩
  intro G freq a δ hG hf hLog ha hδ hRadius E F _ _ _ _ X Y _ _ _ _ P Q hP hQ
    base z w f Z W S hBase hz hZ hW hS hBound
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hBase' : carlemanOrderNorm (a*G) freq P base ≤ ENNReal.ofReal (Real.exp (B*G)) :=
    (carlemanOrderNorm_antitone_radius (zero_le_one.trans hf) (le_mul_of_one_le_left hG₀ ha) P base).trans hBase
  have hTotal : carlemanOrderNorm (a*G) freq P (base+z) ≤
      ENNReal.ofReal (Real.exp (B*G))+1 :=
    (carlemanOrderNorm_add_le (zero_lt_one.trans_le hf) P hP base z).trans (add_le_add hBase' hz)
  rw [carlemanOrderNorm_eq_of_readouts _ freq P hP (base+z) Z hZ] at hTotal
  rw [carlemanOrderNorm_eq_of_readouts _ freq P hP w W hW,
    carlemanOrderNorm_eq_of_readouts _ freq Q hQ f S hS]
  refine hLoss hG hf hLog ha hδ hRadius (fun m => ENNReal.ofReal ‖Z m‖)
    (fun m => ENNReal.ofReal ‖S m‖) (fun m => ENNReal.ofReal ‖W m‖) hTotal ?_
  intro m
  have h := ENNReal.ofReal_le_ofReal (hBound m)
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1+‖Z (m+2)‖),
    ENNReal.ofReal_add zero_le_one (norm_nonneg _),ENNReal.ofReal_one] at h
  exact h

theorem exists_carlemanOrderNorm_translated_tame_inverse_radiusLoss
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F)
    (hP : ∀ m, Function.Injective (P m)) (hQ : ∀ m, Function.Injective (Q m)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq a δ : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G → 1 ≤ a → 0 < δ → a+δ ≤ 2 →
      ∀ (base z w : E) (f : F) (Z W : ∀ m, X m) (S : ∀ m, Y m),
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B*G)) →
      carlemanOrderNorm (a*G) freq P z ≤ 1 →
      (∀ m, P m (Z m) = base+z) → (∀ m, P m (W m) = w) → (∀ m, Q m (S m) = f) →
      (∀ m, ‖W m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
        (‖S m‖+(1+‖Z (m+2)‖)*‖S 0‖)) →
      carlemanOrderNorm ((a+δ)*G) freq P w ≤
        ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*carlemanOrderNorm (a*G) freq Q f := by
  obtain ⟨K,hK,hLoss⟩ := exists_carlemanOrderNorm_translated_tame_inverse_uniformRadiusLoss hC hB
  refine ⟨K,hK,fun hG hf hLog ha hδ hRadius => ?_⟩
  exact hLoss hG hf hLog ha hδ hRadius P Q hP hQ

end ChaplyginBlowup.Newton
