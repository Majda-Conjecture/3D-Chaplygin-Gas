import ChaplyginBlowup.ManuscriptHistorySingleLayerBound
import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.ManuscriptFourierNorm

/-! On the original history interval, feed the bound of the actual
Newton correction into the three-term estimate at each retained order. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 14500000 in
theorem exists_manuscriptHistory_of_exactCorrection
    {S T a R f leading mean D : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 4 ≤ f)
    (N q m : ℕ) (hm : m ≤ q) (hND : D+4 ≤ (N:ℝ))
    (old : Icc (0:ℝ) S → Space → AcousticFibre)
    (approx updated : Icc (0:ℝ) T → Space → AcousticFibre)
    (A : List Space → Trace S EnergySpace) (U : List Space → Trace T EnergySpace)
    (hA : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => A l t))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    let j (t : Icc (0:ℝ) S) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let L := (2:ℝ)^(m+1)*(2:ℝ)^m
    let W := (2:ℝ)^(2*m)*(2:ℝ)^(4*(m+1)^3)
    (∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x => approx (j t) x-old t x) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (updated t x-approx t x)) →
    ‖spatialSobolevTraceSize A m‖ ≤ leading+mean →
    L*leading ≤ f^(-2:ℝ) → L*mean ≤ f^(-7/4:ℝ) →
    angularFourierFactor*‖spatialSobolevTraceSize U q‖ ≤ f^(-(N:ℝ)+D) →
    L*W/angularFourierFactor ≤ f →
    ∃ (B : List Space → Trace S (HilbertSpatialL2 ℝ)) (V : List Space → Trace S (HilbertSpatialL2 Space)),
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => B l t)) ∧
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t)) ∧
      (∀ t, (B [] t : Space → ℝ) =ᵐ[volume] fun x => (updated (j t) x-old t x).fst) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (updated (j t) x-old t x).snd) ∧
      ‖spatialSobolevTraceSize B m‖+‖spatialSobolevTraceSize V m‖ ≤ f⁻¹ := by
  intro j L W hA₀ hU₀ hApprox hLead hMean hAccuracy hFreq
  have hf₁ : (1:ℝ) ≤ f := (by norm_num : (1:ℝ) ≤ 4).trans hf
  have hf₀ := zero_lt_one.trans_le hf₁
  have hAngular := angularFourierFactor_pos
  have hMono := norm_spatialSobolevTraceSize_monotone U hm
  have hSm := (mul_le_mul_of_nonneg_left hMono hAngular.le).trans hAccuracy
  have hQuart : f^(-(N:ℝ)+D) ≤ f^(-4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hf₁ (by linarith only [hND])
  have hSmall : L*(W*‖spatialSobolevTraceSize U m‖) ≤ f^(-3:ℝ) := by
    calc
      _ = (L*W/angularFourierFactor)*(angularFourierFactor*‖spatialSobolevTraceSize U m‖) := by
        field_simp [hAngular.ne'] <;> ring
      _ ≤ f*f^(-4:ℝ) := mul_le_mul hFreq (hSm.trans hQuart) (by positivity) hf₀.le
      _ = f^(1:ℝ)*f^(-4:ℝ) := congrArg (fun w : ℝ => w*f^(-4:ℝ)) (Real.rpow_one f).symm
      _ = _ := by
        rw [← Real.rpow_add hf₀]
        norm_num
  exact exists_manuscriptHistorySingleLayerBound hS hST ha ha' hR hf m old approx updated A U hA hU
    hA₀ hU₀ hApprox hLead hMean hSmall

end ChaplyginBlowup.Acoustic
