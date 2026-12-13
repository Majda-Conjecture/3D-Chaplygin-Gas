import ChaplyginBlowup.ScaledSoundNewtonNormalizedLimit
import ChaplyginBlowup.ScaledSoundNormalizedZeroReadout
import ChaplyginBlowup.NewtonCarlemanReadoutNormalization

/-! A scheduled first-radius estimate for the actual linearized sound
equation yields one smooth physical solution on the original cylinder. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

private theorem carlemanOrderNorm_add_ne_top_at_larger_radius {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : ℕ → Type*}
    [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    {freq A A' : ℝ} (hf : 0 < freq) (hA : A ≤ A')
    (P : ∀ m, X m →L[ℝ] E) (hP : ∀ m, Function.Injective (P m)) (base z : E)
    (hBase : carlemanOrderNorm A freq P base ≠ ⊤)
    (hz : carlemanOrderNorm A' freq P z ≠ ⊤) :
    carlemanOrderNorm A' freq P (base+z) ≠ ⊤ := by
  have hBase' : carlemanOrderNorm A' freq P base ≠ ⊤ :=
    ne_top_of_le_ne_top hBase (carlemanOrderNorm_antitone_radius hf.le hA P base)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hBase',hz⟩)
    (carlemanOrderNorm_add_le hf P hP base z)

set_option synthInstance.maxHeartbeats 550000 in
set_option maxHeartbeats 20000000 in
theorem exists_smoothSoundNewtonLimit_of_linearRadiusEstimate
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
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B₀*G)) →
      carlemanOrderNorm G freq Q (N 0) ≤ ENNReal.ofReal (Real.exp (-K+B₀*G)) →
      let r (n : ℕ) := iterationRadius 1 n
      let s (n : ℕ) := r n+radiusLoss n
      (∀ n z, eNorm (r n) z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
        L z = 0 → fNorm (r n) (N z) ≠ ⊤ →
        ∃ h : E, D z h = -N z ∧ L h = 0 ∧
          eNorm (s n) h ≤ ENNReal.ofReal (Real.exp (C₁*G*(radiusLoss n)⁻¹^15))*
            fNorm (r n) (N z)) →
      ∃ (z : E) (u : Icc (0:ℝ) T → Space → AcousticFibre),
        eNorm (3/2) z ≤ ENNReal.ofReal (Real.exp (-K+CN*G)) ∧ L z = 0 ∧
        (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b (base+z) t : Space → AcousticFibre)
          =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
        ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2) (Icc 0 T ×ˢ (univ : Set Space)) ∧
        ∀ (t : Icc (0:ℝ) T) (x : Space),
          HasDerivWithinAt (fun s => u (projIcc 0 T hT.le s) x)
            (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x))
            (Icc 0 T) (t:ℝ) := by
  let q := exists_scaledSoundNewtonNormalizedLimit_of_first_radius hC₁ hB₀ hγ b hb
  let CN := q.choose
  have hQData := q.choose_spec
  rcases hQData with ⟨hCN,hRun⟩
  refine Exists.intro CN (And.intro hCN ?_)
  intro T a R G freq K hT hf hG hLog hK ha hUpper hR p X Y E F P Q A B AL BB L eNorm fNorm base
    N D hBase hInitial r s hFirst
  have hAt := @hRun T a R G freq K hT hf hG hLog hK ha hUpper hR base hInitial hFirst
  let z := hAt.choose
  have hOut := hAt.choose_spec
  have hZero : N z = 0 := hOut.1
  have hConst : L z = 0 := hOut.2.1
  have hNorm : eNorm (3/2) z ≤ ENNReal.ofReal (Real.exp (-K+CN*G)) := hOut.2.2
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT p 2 (Nat.le_add_right b m)
  have hLower : G ≤ (3/2:ℝ)*G := by linarith only [hG]
  have hFinBase : carlemanOrderNorm G freq P base ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBase
  have hFinCorr : eNorm (3/2) z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm
  have hFinite : eNorm (3/2) (base+z) ≠ ⊤ :=
    @carlemanOrderNorm_add_ne_top_at_larger_radius E
      (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) X
      (fun m => inferInstanceAs (NormedAddCommGroup (X m))) (fun m => inferInstanceAs (NormedSpace ℝ (X m)))
      freq G ((3/2:ℝ)*G) p hLower P hP base z hFinBase hFinCorr
  have hb₂ : 2 ≤ b := by omega
  obtain ⟨u,hRep,hSmooth,hEq⟩ := exists_smoothSoundSolution_of_normalizedResidual_zero
    (a := a) (R := R) (radius := (3/2:ℝ)*G) hT p ha hUpper hR b hb₂ (base+z) hZero hFinite
  exact ⟨z,u,hNorm,hConst,hRep,hSmooth,hEq⟩

end ChaplyginBlowup.Acoustic
