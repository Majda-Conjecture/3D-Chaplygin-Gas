import ChaplyginBlowup.ScaledSoundNewtonLimitSmoothReadout
import ChaplyginBlowup.ScaledSoundBilinearDirectMapAE

/-! Undo the scalar Fourier normalization at the zero residual of the
actual weighted sound operator and read the closed-slab smooth solution. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

private theorem residual_eq_zero_of_scaled_residual {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℝ} (hk : k ≠ 0) (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (u : E)
    (h : (k • A) u+(k • B) u u = 0) : A u+B u u = 0 := by
  have he : k • (A u+B u u) = (k • A) u+(k • B) u u := smul_add k (A u) (B u u)
  exact (smul_eq_zero.mp (he.trans h)).resolve_left hk

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 18500000 in
theorem exists_smoothSoundSolution_of_normalizedResidual_zero
    {T freq a R radius : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (b : ℕ) (hb : 2 ≤ b)
    (u : ScaledSoundCorrectionSpace hT.le hf b) :
    let E := ScaledSoundCorrectionSpace hT.le hf b
    let F := Trace T EnergySpace
    let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+m) →L[ℝ] E :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let A := weightedSoundRestLinear hT.le hf b a (zero_lt_one.trans_le hR)
    let B := weightedSoundBilinear hT.le hf ha (zero_lt_one.trans_le hR) b hb
    let AL : E →L[ℝ] F := angularFourierFactor • A
    let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
    AL u+BB u u = 0 → carlemanOrderNorm radius freq P u ≠ ⊤ →
    ∃ z : Icc (0:ℝ) T → Space → AcousticFibre,
      (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight a R x • z t x) ∧
      ContDiffOn ℝ ∞ (fun p : SpaceTime => z (projIcc 0 T hT.le p.1) p.2) (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ∀ (t : Icc (0:ℝ) T) (x : Space),
        HasDerivWithinAt (fun s => z (projIcc 0 T hT.le s) x)
          (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+z t x) (directional (axis i) (z t) x))
          (Icc 0 T) (t:ℝ) := by
  intro E F P A B AL BB hZero hFinite
  have hActual : A u+B u u = 0 :=
    @residual_eq_zero_of_scaled_residual E F
      (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
      (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
      angularFourierFactor angularFourierFactor_pos.ne' A B u hZero
  exact exists_smoothSoundSolution_of_finiteCarlemanNorm_and_residual_zero
    (a := a) (R := R) (radius := radius) hT hf ha hUpper hR b hb B
    (weightedSoundBilinear_ae hT.le hf ha (zero_lt_one.trans_le hR) b hb) u hActual hFinite

end ChaplyginBlowup.Acoustic
