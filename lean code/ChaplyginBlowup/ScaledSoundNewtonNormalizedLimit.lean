import ChaplyginBlowup.NewtonSeparateRadiusConstants
import ChaplyginBlowup.ScaledSoundPhysicalQuadraticRadius
import ChaplyginBlowup.ScaledSoundCorrectionConstraint
import ChaplyginBlowup.WeightedSoundRestLinearTrace

/-! The scheduled iteration with the physical quadratic remainder
converges to a zero of the normalized sound residual. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 550000 in
set_option maxHeartbeats 20000000 in
theorem exists_scaledSoundNewtonNormalizedLimit_of_first_radius
    {C₁ B₀ γ : ℝ} (hC₁ : 0 ≤ C₁) (hB₀ : 0 ≤ B₀) (hγ : 0 ≤ γ)
    (b : ℕ) (hb : 5 ≤ b) :
    ∃ CN : ℝ, 0 < CN ∧
      ∀ {T a R G freq K : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G → CN*G ≤ K →
      (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) →
      let p := zero_lt_one.trans_le hf
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
      let Y (m : ℕ) : Type := ScaledSoundSourceSpace hT.le p (b+m)
      let E : Type := ScaledSoundCorrectionSpace hT.le p b
      let F : Type := Trace T EnergySpace
      let P (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let Q (m : ℕ) : Y m →L[ℝ] F := scaledSoundSourceNewtonReadout hT.le p (b+m)
      let A := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
      let B := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hR) b (by omega)
      let AL : E →L[ℝ] F := angularFourierFactor • A
      let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
      let L := scaledSoundCorrectionConstraint hT.le p b
      let eNorm (r : ℝ) (x : E) := carlemanOrderNorm (r*G) freq P x
      let fNorm (r : ℝ) (x : F) := carlemanOrderNorm (r*G) freq Q x
      ∀ (base : E),
      let N (z : E) := AL (base+z)+BB (base+z) (base+z)
      let D (z h : E) : F := AL h+BB (base+z) h+BB h (base+z)
      carlemanOrderNorm G freq Q (N 0) ≤ ENNReal.ofReal (Real.exp (-K+B₀*G)) →
      let r (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := r n+radiusLoss n
      (∀ n z, eNorm (r n) z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 → fNorm (r n) (N z) ≠ ⊤ →
        ∃ h : E, D z h = -N z ∧ L h = 0 ∧
          eNorm (s n) h ≤ ENNReal.ofReal (Real.exp (C₁*G*(radiusLoss n)⁻¹^15))*
            fNorm (r n) (N z)) →
      ∃ z : E, N z = 0 ∧ L z = 0 ∧
        eNorm (3/2) z ≤ ENNReal.ofReal (Real.exp (-K+CN*G)) := by
  let q := exists_scaledSoundPhysicalQuadraticRadiusLoss b hb
  let K₂ := q.choose
  have hQuadData := q.choose_spec
  rcases hQuadData with ⟨_,hQuad⟩
  let qRun := exists_translatedQuadraticNewtonLimit_of_separate_radius_constants (C₂ := K₂) hC₁ hB₀ hγ
  let CN := qRun.choose
  have hRunData := qRun.choose_spec
  rcases hRunData with ⟨hCN,hRun⟩
  refine Exists.intro CN (And.intro hCN ?_)
  intro T a R G freq K hT hf hG hLog hK ha hUpper hR p X Y E F P Q A B AL BB L eNorm fNorm base
    N D hInitial r s hFirst
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT p 2 (Nat.le_add_right b m)
  have hP₀ (u : X 0) : ‖P 0 u‖ ≤ ‖u‖ :=
    norm_lowerScaledSlabSobolevGraph_le (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b 0) u
  have hQ₀ (f : Y 0) : ‖Q 0 f‖ ≤ ‖f‖ := norm_scaledSoundSourceNewtonReadout_le hT.le p (b+0) f
  have hSecond (n : ℕ) (w : E) : fNorm (r (n+1)) (BB w w) ≤
      ENNReal.ofReal (Real.exp (K₂*G*(radiusLoss n)⁻¹^15))*(eNorm (s n) w)^2 :=
    @hQuad T a R G freq hT hf hG hLog ha hUpper hR n w
  let G₀ := Trace T EnergySpace × HilbertSpatialL2 ℝ
  have hAt := @hRun E F G₀
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) (inferInstanceAs (CompleteSpace E))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (inferInstanceAs (NormedAddCommGroup G₀)) (inferInstanceAs (NormedSpace ℝ G₀)) X Y
    (fun m => inferInstanceAs (NormedAddCommGroup (X m))) (fun m => inferInstanceAs (NormedSpace ℝ (X m)))
    (fun m => inferInstanceAs (CompleteSpace (X m)))
    (fun m => inferInstanceAs (NormedAddCommGroup (Y m))) (fun m => inferInstanceAs (NormedSpace ℝ (Y m)))
    P Q hP hP₀ hQ₀ AL BB L G freq K hG p hK base hInitial hFirst hSecond
  exact hAt

end ChaplyginBlowup.Acoustic
