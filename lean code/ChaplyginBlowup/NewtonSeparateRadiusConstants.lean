import ChaplyginBlowup.NewtonScheduledQuadraticLimit

/-! The physical inverse and quadratic remainder have independent constants.
Their maximum supplies a common scheduled radius bound before the trial. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 4300000 in
theorem exists_translatedQuadraticNewtonLimit_of_separate_radius_constants
    {C₁ C₂ B₀ γ : ℝ} (hC₁ : 0 ≤ C₁) (hB₀ : 0 ≤ B₀) (hγ : 0 ≤ γ) :
    ∃ CN : ℝ, 0 < CN ∧
      ∀ {E F G₀ : Type*}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
        {X Y : ℕ → Type*}
        [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)] [∀ m, CompleteSpace (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
      (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F)
      (_hP : ∀ m, Function.Injective (P m))
      (_hP₀ : ∀ u, ‖P 0 u‖ ≤ ‖u‖) (_hQ₀ : ∀ f, ‖Q 0 f‖ ≤ ‖f‖)
      (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (L : E →L[ℝ] G₀),
      ∀ {G freq K : ℝ}, 1 ≤ G → 0 < freq → CN*G ≤ K →
      ∀ (base : E),
      let N (z : E) : F := A (base+z)+B (base+z) (base+z)
      let D (z : E) : E →L[ℝ] F := A+B (base+z)+B.flip (base+z)
      carlemanOrderNorm G freq Q (N 0) ≤ ENNReal.ofReal (Real.exp (-K+B₀*G)) →
      let r (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := r n+radiusLoss n
      let cost (C : ℝ) (n : ℕ) := ENNReal.ofReal (Real.exp (C*G*((radiusLoss n)⁻¹)^15))
      (∀ n z, carlemanOrderNorm (r n*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 → carlemanOrderNorm (r n*G) freq Q (N z) ≠ ⊤ →
        ∃ h : E, D z h = -N z ∧ L h = 0 ∧
          carlemanOrderNorm (s n*G) freq P h ≤ cost C₁ n*carlemanOrderNorm (r n*G) freq Q (N z)) →
      (∀ n h, carlemanOrderNorm (r (n+1)*G) freq Q (B h h) ≤
        cost C₂ n*(carlemanOrderNorm (s n*G) freq P h)^2) →
      ∃ z : E, A (base+z)+B (base+z) (base+z) = 0 ∧ L z = 0 ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-K+CN*G)) := by
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left C₁ C₂)
  obtain ⟨CN,hCN,hRun⟩ := exists_translatedQuadraticNewtonLimit_from_uniform_radius_estimates hC hB₀ hγ
  refine ⟨CN,hCN,?_⟩
  intro E F G₀ iE iEN iEC iF iFN iG iGN X Y iX iXN iXC iY iYN P Q hP hP₀ hQ₀ A B L
    G freq K hG hf hK base N D hInitial r s cost hFirst hSecond
  have hCost (n : ℕ) {k : ℝ} (hk : k ≤ C) : cost k n ≤ cost C n := by
    have hδ : 0 ≤ ((radiusLoss n)⁻¹)^15 := pow_nonneg (inv_nonneg.mpr (radiusLoss_pos n).le) _
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hG)) hδ))
  have hInverse (n : ℕ) (z : E)
      (hz : carlemanOrderNorm (r n*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)))
      (hL : L z = 0) (hN : carlemanOrderNorm (r n*G) freq Q (N z) ≠ ⊤) :
      ∃ h : E, D z h = -N z ∧ L h = 0 ∧
        carlemanOrderNorm (s n*G) freq P h ≤ cost C n*carlemanOrderNorm (r n*G) freq Q (N z) := by
    obtain ⟨h,hD,hConstraint,hBound⟩ := hFirst n z hz hL hN
    exact ⟨h,hD,hConstraint,hBound.trans (mul_le_mul_left (hCost n (le_max_left C₁ C₂)) _)⟩
  have hQuad (n : ℕ) (h : E) : carlemanOrderNorm (r (n+1)*G) freq Q (B h h) ≤
      cost C n*(carlemanOrderNorm (s n*G) freq P h)^2 :=
    (hSecond n h).trans (mul_le_mul_left (hCost n (le_max_right C₁ C₂)) _)
  exact @hRun E F G₀ iE iEN iEC iF iFN iG iGN X Y iX iXN iXC iY iYN P Q hP hP₀ hQ₀ A B L
    G freq K hG hf hK base hInitial hInverse hQuad

end ChaplyginBlowup.Newton
