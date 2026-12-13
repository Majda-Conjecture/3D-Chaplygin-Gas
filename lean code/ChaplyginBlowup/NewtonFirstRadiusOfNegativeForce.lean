import ChaplyginBlowup.NewtonCarlemanOrderNormNeg
import ChaplyginBlowup.NewtonRadiusSchedule
import ChaplyginBlowup.NewtonTranslatedInverseRadiusLoss

/-! The physical inverse acts on the negative residual. Its first radius
estimate is measured by the norm of the current residual. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 4900000 in
theorem exists_carlemanOrderNorm_first_radius_of_negative_force
    {C B₀ : ℝ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G →
      ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {X Y : ℕ → Type*} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
        (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F),
      (∀ m, Function.Injective (P m)) → (∀ m, Function.Injective (Q m)) →
      ∀ (n : ℕ) (base z w : E) (N : F) (Z H : ∀ m, X m) (S : ∀ m, Y m),
      let r := iterationRadius 1 n
      let δ := radiusLoss n
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B₀*G)) →
      carlemanOrderNorm (r*G) freq P z ≤ 1 →
      (∀ m, P m (Z m) = base+z) → (∀ m, P m (H m) = w) → (∀ m, Q m (S m) = -N) →
      (∀ m, ‖H m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
        (‖S m‖+(1+‖Z (m+2)‖)*‖S 0‖)) →
      carlemanOrderNorm ((r+δ)*G) freq P w ≤
        ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*carlemanOrderNorm (r*G) freq Q N := by
  obtain ⟨K,hK,hLoss⟩ := exists_carlemanOrderNorm_translated_tame_inverse_uniformRadiusLoss hC hB₀
  refine ⟨K,hK,?_⟩
  intro G freq hG hf hLog E F iE iEN iF iFN X Y iX iXN iY iYN P Q hP hQ n base z w N Z H S r δ
    hBase hz hZ hH hS hBound
  have hr := iterationRadius_bounds 1 n
  have hδ : 0 < δ := radiusLoss_pos n
  have hUpper : r+δ ≤ 2 := hr.2.2.1.le.trans (hr.2.2.2.trans (by norm_num))
  have h := @hLoss G freq r δ hG hf hLog hr.1 hδ hUpper E F iE iEN iF iFN X Y iX iXN iY iYN
    P Q hP hQ base z w (-N) Z H S hBase hz hZ hH hS hBound
  rw [carlemanOrderNorm_neg (r*G) freq Q N] at h
  exact h

end ChaplyginBlowup.Newton
