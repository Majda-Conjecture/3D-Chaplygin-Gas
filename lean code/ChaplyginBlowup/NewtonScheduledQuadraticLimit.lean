import ChaplyginBlowup.NewtonCarlemanScheduledLimit
import ChaplyginBlowup.NewtonTranslatedQuadraticResidual

/-! The scheduled Newton iteration for a translated quadratic residual
uses the exact bilinear diagonal as its second-order remainder. -/

noncomputable section

open ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E F G₀ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
variable {X Y : ℕ → Type*}
  [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)] [∀ m, CompleteSpace (X m)]
  [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]

set_option maxHeartbeats 4000000 in
theorem exists_translatedQuadraticNewtonLimit_from_uniform_radius_estimates
    {C B₀ γ : ℝ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hγ : 0 ≤ γ)
    :
    ∃ CN : ℝ, 0 < CN ∧
      ∀ {E F G₀ : Type*}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
        {X Y : ℕ → Type*}
        [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)] [∀ m, CompleteSpace (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
      (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F)
      (hP : ∀ m, Function.Injective (P m))
      (hP₀ : ∀ u, ‖P 0 u‖ ≤ ‖u‖) (hQ₀ : ∀ f, ‖Q 0 f‖ ≤ ‖f‖)
      (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (L : E →L[ℝ] G₀),
      ∀ {G freq K : ℝ}, 1 ≤ G → 0 < freq → CN*G ≤ K →
      ∀ (base : E),
      let N (z : E) : F := A (base+z)+B (base+z) (base+z)
      let D (z : E) : E →L[ℝ] F := A+B (base+z)+B.flip (base+z)
      carlemanOrderNorm G freq Q (N 0) ≤ ENNReal.ofReal (Real.exp (-K+B₀*G)) →
      let r (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := r n+radiusLoss n
      let loss (n : ℕ) := C*G*((radiusLoss n)⁻¹)^15
      (∀ n z, carlemanOrderNorm (r n*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 → carlemanOrderNorm (r n*G) freq Q (N z) ≠ ⊤ →
        ∃ h : E, D z h = -N z ∧ L h = 0 ∧
          carlemanOrderNorm (s n*G) freq P h ≤ ENNReal.ofReal (Real.exp (loss n))*
            carlemanOrderNorm (r n*G) freq Q (N z)) →
      (∀ n h, carlemanOrderNorm (r (n+1)*G) freq Q (B h h) ≤
        ENNReal.ofReal (Real.exp (loss n))*(carlemanOrderNorm (s n*G) freq P h)^2) →
      ∃ z : E, A (base+z)+B (base+z) (base+z) = 0 ∧ L z = 0 ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-K+CN*G)) := by
  obtain ⟨CN,hCN,hRun⟩ := exists_carlemanNewtonLimit_from_uniform_radius_estimates hC hB₀ hγ
  refine ⟨CN,hCN,?_⟩
  intro E F G₀ iE iEN iEC iF iFN iG iGN X Y iX iXN iXC iY iYN P Q hP hP₀ hQ₀ A B L
  intro G freq K hG hf hK base N D hInitial r s loss hInverse hQuad
  have hTaylor := translatedQuadraticResidual_hasFDerivAt_and_exactTaylor A B base
  exact hRun (E := E) (F := F) (G₀ := G₀) (X := X) (Y := Y) P Q hP hP₀ hQ₀
    (G := G) (freq := freq) (K := K) hG hf hK N D (fun h => B h h) L
    hTaylor.1 hTaylor.2 hInitial hInverse hQuad

set_option maxHeartbeats 4000000 in
theorem exists_translatedQuadraticNewtonLimit_from_radius_estimates
    {C B₀ γ : ℝ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hγ : 0 ≤ γ)
    (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F)
    (hP : ∀ m, Function.Injective (P m))
    (hP₀ : ∀ u, ‖P 0 u‖ ≤ ‖u‖) (hQ₀ : ∀ f, ‖Q 0 f‖ ≤ ‖f‖)
    (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (L : E →L[ℝ] G₀) :
    ∃ CN : ℝ, 0 < CN ∧ ∀ {G freq K : ℝ}, 1 ≤ G → 0 < freq → CN*G ≤ K →
      ∀ (base : E),
      let N (z : E) : F := A (base+z)+B (base+z) (base+z)
      let D (z : E) : E →L[ℝ] F := A+B (base+z)+B.flip (base+z)
      carlemanOrderNorm G freq Q (N 0) ≤ ENNReal.ofReal (Real.exp (-K+B₀*G)) →
      let r (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := r n+radiusLoss n
      let loss (n : ℕ) := C*G*((radiusLoss n)⁻¹)^15
      (∀ n z, carlemanOrderNorm (r n*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 → carlemanOrderNorm (r n*G) freq Q (N z) ≠ ⊤ →
        ∃ h : E, D z h = -N z ∧ L h = 0 ∧
          carlemanOrderNorm (s n*G) freq P h ≤ ENNReal.ofReal (Real.exp (loss n))*
            carlemanOrderNorm (r n*G) freq Q (N z)) →
      (∀ n h, carlemanOrderNorm (r (n+1)*G) freq Q (B h h) ≤
        ENNReal.ofReal (Real.exp (loss n))*(carlemanOrderNorm (s n*G) freq P h)^2) →
      ∃ z : E, A (base+z)+B (base+z) (base+z) = 0 ∧ L z = 0 ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-K+CN*G)) := by
  obtain ⟨CN,hCN,hRun⟩ := exists_translatedQuadraticNewtonLimit_from_uniform_radius_estimates hC hB₀ hγ
  exact ⟨CN,hCN,hRun (E := E) (F := F) (G₀ := G₀) (X := X) (Y := Y) P Q hP hP₀ hQ₀ A B L⟩


end ChaplyginBlowup.Newton
