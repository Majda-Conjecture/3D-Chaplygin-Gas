import ChaplyginBlowup.ProfilePhaseTraceL2
import ChaplyginBlowup.OscillatoryProfileWeights
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! The seed has A_der = 0. The single angular trace loss enlarges
the Gevrey radius but leaves A_der equal to zero. -/

noncomputable section

open Set MeasureTheory ChaplyginBlowup.DerivativeWeight
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem gevreyTwo_weight_succ (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    weight (m+1) 0 R ≤ R*weight m 0 (4*R) := by
  have hm : (m:ℝ)+1 ≤ (2:ℝ)^m := by
    exact_mod_cast Nat.succ_le_of_lt m.lt_two_pow_self
  have hs : ((m:ℝ)+1)^2 ≤ ((2:ℝ)^m)^2 :=
    pow_le_pow_left₀ (by positivity) hm 2
  have hFour : ((2:ℝ)^m)^2 = (4:ℝ)^m := by
    rw [← pow_mul,Nat.mul_comm m 2,pow_mul]
    norm_num
  simp only [weight,zero_mul,Real.exp_zero,mul_one,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ R m,mul_pow]
  calc
    _ = (R*R^m*(m.factorial:ℝ)^2)*((m:ℝ)+1)^2 := by ring
    _ ≤ (R*R^m*(m.factorial:ℝ)^2)*((2:ℝ)^m)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [hFour]; ring

set_option maxHeartbeats 7000000 in
set_option synthInstance.maxSize 256 in
theorem seedPhaseGraph_weighted_trace_gevreyTwo
    (μ : Measure Space) {p H R : ℝ} (hp : 0 < p) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (spatialWeight θ : Space → ℝ) (hspatialWeight : Measurable spatialWeight) {F : Space × ℝ → SoundState}
    (hF : ContDiff ℝ ∞ F) (hPer : ∀ x, Function.Periodic (fun s => F (x,s)) p)
    (hNorm : ∀ n, eLpNorm (fun z => spatialWeight z.1 • iteratedFDeriv ℝ n F z) 2
      (μ.prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal (H*weight n 0 R))
    (m : ℕ) :
    eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m F (x,θ x)) 2 μ ≤
      ENNReal.ofReal ((Real.sqrt (2/p+2*p)*(H*R))*weight m 0 (4*R)) := by
  have hR₀ := zero_le_one.trans hR
  let B := (H*R)*weight m 0 (4*R)
  have hB : 0 ≤ B := by dsimp only [B,weight]; positivity
  have hW : weight m 0 R ≤ weight (m+1) 0 R := by
    simp only [weight,zero_mul,Real.exp_zero,mul_one]
    exact mul_le_mul (pow_le_pow_right₀ hR (Nat.le_succ _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m)) 2)
      (sq_nonneg _) (pow_nonneg hR₀ _)
  have hShift : H*weight (m+1) 0 R ≤ B :=
    (mul_le_mul_of_nonneg_left (gevreyTwo_weight_succ m hR₀) hH).trans_eq (by dsimp only [B]; ring)
  let V := (Space × ℝ) [×m]→L[ℝ] SoundState
  let M : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin m => Space × ℝ) SoundState :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  let : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective M ContinuousMultilinearMap.toMultilinearMap_injective
  let : SecondCountableTopology V := (Module.finBasis ℝ V).equivFunL.toHomeomorph.secondCountableTopology
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have he := Angle.phaseGraph_weighted_phaseJet_l2_le m μ hp spatialWeight θ hspatialWeight hF hPer hB
    ((hNorm m).trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hW hH).trans hShift)))
    ((hNorm (m+1)).trans (ENNReal.ofReal_le_ofReal hShift))
  simpa only [B,mul_assoc] using he

set_option maxHeartbeats 9000000 in
theorem seedPhaseGraph_weighted_spatialJets_gevreyTwo
    (μ : Measure Space) {p H R G D freq : ℝ} (hp : 0 < p) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq)
    (spatialWeight : Space → ℝ) (hspatialWeight : Measurable spatialWeight) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {F : Space × ℝ → SoundState} (hF : ContDiff ℝ ∞ F)
    (hPer : ∀ x, Function.Periodic (fun s => F (x,s)) p)
    (hPhase : ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ y)) x‖ ≤ D*weight n 0 G)
    (hNorm : ∀ n, eLpNorm (fun z => spatialWeight z.1 • iteratedFDeriv ℝ n F z) 2
      (μ.prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal (H*weight n 0 R))
    (m : ℕ) :
    eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m (fun y => F (y,freq*φ y)) x) 2 μ ≤
      ENNReal.ofReal (freq^m*((Real.sqrt (2/p+2*p)*(H*R))*weight m 0 (G*(D*(4*R)+2)))) := by
  let g (x : Space) := (x,φ x)
  let L := phaseFrequencyScale (X := Space) freq
  let C := Real.sqrt (2/p+2*p)*(H*R)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hc : ContDiff ℝ ∞ g := contDiff_id.prodMk hφ
  have hGraph : ContDiff ℝ ∞ (L ∘ g) := L.contDiff.comp hc
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => spatialWeight x • iteratedFDeriv ℝ n F (L (g x))) μ :=
    hspatialWeight.aestronglyMeasurable.smul (((hF.continuous_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).comp hGraph.continuous).aestronglyMeasurable)
  have hTrace (n : ℕ) : eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ n F (L (g x))) 2 μ ≤
      ENNReal.ofReal (C*weight n 0 (4*R)) :=
    seedPhaseGraph_weighted_trace_gevreyTwo μ hp hH hR spatialWeight (fun x => freq*φ x) hspatialWeight hF hPer hNorm n
  have h := eLpNorm_iteratedFDerivWithin_scaledPhase_le_weight (f := g) (g := F)
    uniqueDiffOn_univ uniqueDiffOn_univ hc.contDiffOn hF.contDiffOn μ
    (Filter.Eventually.of_forall fun x => mem_univ x) (p := 2) (by norm_num) spatialWeight hf
    (show (0:ℝ) ≤ 0 from le_rfl) hC hD hG (by positivity : 0 ≤ 4*R) L (phaseFrequencyScale_norm hf)
    (fun _ _ => mem_univ _)
    (fun n hn x _ => by simpa only [iteratedFDerivWithin_univ] using hPhase n hn x)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hMeas n)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hTrace n) m
  have he : F ∘ L ∘ g = fun y => F (y,freq*φ y) := by
    funext y
    rfl
  simpa only [iteratedFDerivWithin_univ,he,Real.exp_zero,mul_one,C] using h

end ChaplyginBlowup.Acoustic
