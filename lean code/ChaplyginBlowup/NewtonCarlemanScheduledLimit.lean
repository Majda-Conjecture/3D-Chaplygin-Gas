import ChaplyginBlowup.NewtonRadiusSchedule
import ChaplyginBlowup.NewtonCarlemanOrderLimit
import ChaplyginBlowup.NewtonCarlemanReadoutNormalization

/-! The two losses in each Newton step give the limiting Carleman
estimate for one field in the original finite-order spaces. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E F G₀ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
variable {X Y : ℕ → Type*}
  [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)] [∀ m, CompleteSpace (X m)]
  [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]

set_option maxHeartbeats 12000000 in
theorem exists_carlemanNewtonLimit_from_uniform_radius_estimates
    {C B γ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    :
    ∃ CNewton : ℝ, 0 < CNewton ∧
      ∀ {E F G₀ : Type*}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
        {X Y : ℕ → Type*}
        [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)] [∀ m, CompleteSpace (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
      (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F)
      (hP : ∀ m, Function.Injective (P m))
      (hP₀ : ∀ u, ‖P 0 u‖ ≤ ‖u‖) (hQ₀ : ∀ f, ‖Q 0 f‖ ≤ ‖f‖),
      ∀ {G freq K : ℝ}, 1 ≤ G → 0 < freq → CNewton*G ≤ K →
      ∀ (Φ : E → F) (D : E → E →L[ℝ] F) (S : E → F) (L : E →L[ℝ] G₀),
      (∀ z, HasFDerivAt Φ (D z) z) →
      (∀ z h, Φ (z+h) = Φ z+D z h+S h) →
      carlemanOrderNorm G freq Q (Φ 0) ≤ ENNReal.ofReal (Real.exp (-K+B*G)) →
      let a (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := a n+radiusLoss n
      let loss (n : ℕ) := C*G*((radiusLoss n)⁻¹)^15
      (∀ n z, carlemanOrderNorm (a n*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 →
        carlemanOrderNorm (a n*G) freq Q (Φ z) ≠ ⊤ →
        ∃ h : E, D z h = -Φ z ∧ L h = 0 ∧
          carlemanOrderNorm (s n*G) freq P h ≤ ENNReal.ofReal (Real.exp (loss n))*
            carlemanOrderNorm (a n*G) freq Q (Φ z)) →
      (∀ n h, carlemanOrderNorm (a (n+1)*G) freq Q (S h) ≤
        ENNReal.ofReal (Real.exp (loss n))*(carlemanOrderNorm (s n*G) freq P h)^2) →
      ∃ z : E, Φ z = 0 ∧ L z = 0 ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-K+CNewton*G)) := by
  obtain ⟨CN,hCN,hThreshold⟩ := exists_iterationRadius_threshold hC hB hγ
  refine ⟨CN,hCN,?_⟩
  intro E F G₀ iE iEN iEC iF iFN iG iGN X Y iX iXN iXC iY iYN P Q hP hP₀ hQ₀ G freq K hG hf hK Φ D S L hDer hTaylor hInitial a s loss hInverse hQuad
  let A := K-CN*G/2
  let B' := CN*G/4
  obtain ⟨hA,hB',hSmall,hBall,hStart,hLoss,hFinal⟩ := hThreshold hG hK
  let E₀ (n : ℕ) := carlemanOrderNorm (a n*G) freq P
  let E₁ (n : ℕ) := carlemanOrderNorm (s n*G) freq P
  let F₀ (n : ℕ) := carlemanOrderNorm (a n*G) freq Q
  have hE0 : E₀ 0 0 = 0 := carlemanOrderNorm_zero _ _ P
  have hE1 (n : ℕ) (x : E) : ENNReal.ofReal ‖x‖ ≤ E₁ n x :=
    ofReal_norm_le_carlemanOrderNorm _ _ P hP₀ x
  have hF0 (n : ℕ) (f : F) : ENNReal.ofReal ‖f‖ ≤ F₀ n f :=
    ofReal_norm_le_carlemanOrderNorm _ _ Q hQ₀ f
  have hAdd (n : ℕ) (z h : E) : E₀ (n+1) (z+h) ≤ E₀ n z+E₁ n h := by
    have hRadius := iterationRadius_bounds 1 n
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    have hs : s n ≤ a (n+1) := hRadius.2.2.1.le
    have ha : a n ≤ a (n+1) := hRadius.2.1.le.trans hs
    exact (carlemanOrderNorm_add_le hf P hP z h).trans (add_le_add
      (carlemanOrderNorm_antitone_radius hf.le (mul_le_mul_of_nonneg_right ha hG₀) P z)
      (carlemanOrderNorm_antitone_radius hf.le (mul_le_mul_of_nonneg_right hs hG₀) P h))
  have hInitial' : F₀ 0 (Φ 0) ≤ ENNReal.ofReal (Real.exp (-A-B')) := by
    have hA0 : a 0*G = G := by change iterationRadius 1 0*G = G; rw [iterationRadius_zero,one_mul]
    change carlemanOrderNorm (a 0*G) freq Q (Φ 0) ≤ _
    rw [hA0]
    exact hInitial.trans (ENNReal.ofReal_le_ofReal hStart)
  obtain ⟨h,hh,hsum,_,hZero,hL0,_⟩ :=
    exists_correction_of_quadratic_rightInverse_on_radii_in_constraint hA hB' hSmall hBall.le
      Φ D S L hDer hTaylor E₀ E₁ F₀ loss hE0 hE1 hF0 hAdd hLoss hInitial' hInverse hQuad
  have hStep (n : ℕ) :
      carlemanOrderNorm ((3/2:ℝ)*G) freq P (h n) ≤ ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A))) := by
    have hRadius := iterationRadius_bounds 1 n
    have hLimit : s n ≤ (3/2:ℝ) := hRadius.2.2.1.le.trans (by simpa only [show (1:ℝ)+1/2 = 3/2 by norm_num]
      using hRadius.2.2.2)
    have hDrop := carlemanOrderNorm_antitone_radius hf.le
      (mul_le_mul_of_nonneg_right hLimit (zero_le_one.trans hG)) P (h n)
    exact hDrop.trans (hh n).2.2.2.2
  obtain ⟨_,_,hNorm⟩ := carlemanOrderNorm_le_of_hasSum P hP hA hSmall hf hsum hStep
  exact ⟨∑' n, h n,hZero,hL0,hNorm.trans (ENNReal.ofReal_le_ofReal hFinal)⟩

set_option maxHeartbeats 12000000 in
theorem exists_carlemanNewtonLimit_from_radius_estimates
    {C B γ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F)
    (hP : ∀ m, Function.Injective (P m))
    (hP₀ : ∀ u, ‖P 0 u‖ ≤ ‖u‖) (hQ₀ : ∀ f, ‖Q 0 f‖ ≤ ‖f‖) :
    ∃ CNewton : ℝ, 0 < CNewton ∧
      ∀ {G freq K : ℝ}, 1 ≤ G → 0 < freq → CNewton*G ≤ K →
      ∀ (Φ : E → F) (D : E → E →L[ℝ] F) (S : E → F) (L : E →L[ℝ] G₀),
      (∀ z, HasFDerivAt Φ (D z) z) →
      (∀ z h, Φ (z+h) = Φ z+D z h+S h) →
      carlemanOrderNorm G freq Q (Φ 0) ≤ ENNReal.ofReal (Real.exp (-K+B*G)) →
      let a (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := a n+radiusLoss n
      let loss (n : ℕ) := C*G*((radiusLoss n)⁻¹)^15
      (∀ n z, carlemanOrderNorm (a n*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 →
        carlemanOrderNorm (a n*G) freq Q (Φ z) ≠ ⊤ →
        ∃ h : E, D z h = -Φ z ∧ L h = 0 ∧
          carlemanOrderNorm (s n*G) freq P h ≤ ENNReal.ofReal (Real.exp (loss n))*
            carlemanOrderNorm (a n*G) freq Q (Φ z)) →
      (∀ n h, carlemanOrderNorm (a (n+1)*G) freq Q (S h) ≤
        ENNReal.ofReal (Real.exp (loss n))*(carlemanOrderNorm (s n*G) freq P h)^2) →
      ∃ z : E, Φ z = 0 ∧ L z = 0 ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-K+CNewton*G)) := by
  obtain ⟨CN,hCN,hRun⟩ := exists_carlemanNewtonLimit_from_uniform_radius_estimates hC hB hγ
  exact ⟨CN,hCN,hRun (E := E) (F := F) (G₀ := G₀) (X := X) (Y := Y) P Q hP hP₀ hQ₀⟩


end ChaplyginBlowup.Newton
