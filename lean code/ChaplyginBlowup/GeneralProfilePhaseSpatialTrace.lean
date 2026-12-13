import ChaplyginBlowup.ProfilePhaseTraceL2
import ChaplyginBlowup.DerivativeWeightLpComposition
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! The cylinder-to-physical estimate of the manuscript
`lem:phase-graph-trace`. A single angular trace loss is paid before
the partition estimate. In particular, zero input exponent stays zero. -/

noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem phaseTrace_weight_succ (m : ℕ) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) :
    weight (m+1) A R ≤ (R*Real.exp (2^15*A))*weight m (2^15*A) (4*R) := by
  have hm : (m:ℝ)+1 ≤ (2:ℝ)^m := by
    exact_mod_cast Nat.succ_le_of_lt m.lt_two_pow_self
  have hs : ((m:ℝ)+1)^2 ≤ (4:ℝ)^m := by
    calc
      _ ≤ ((2:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) hm 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm m 2, pow_mul]; norm_num
  have hP := add_pow_le (Nat.cast_nonneg m : (0:ℝ) ≤ m) (zero_le_one : (0:ℝ) ≤ 1) 16
  have hE : Real.exp (A*((m:ℝ)+1)^16) ≤
      Real.exp ((2:ℝ)^15*A) * Real.exp ((2:ℝ)^15*A*(m:ℝ)^16) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ A * ((2:ℝ)^15*((m:ℝ)^16+1)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        simpa only [show 16-1 = 15 by decide, one_pow] using hP
      _ = _ := by ring
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ R m,mul_pow]
  calc
    _ = (R^m*R*(m.factorial:ℝ)^2)*(((m:ℝ)+1)^2 * Real.exp (A*((m:ℝ)+1)^16)) := by ring
    _ ≤ (R^m*R*(m.factorial:ℝ)^2)*((4:ℝ)^m *
        (Real.exp ((2:ℝ)^15*A) * Real.exp ((2:ℝ)^15*A*(m:ℝ)^16))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs hE (Real.exp_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem phaseTrace_weight_mono_exponent (n : ℕ) {A B R : ℝ}
    (h : A ≤ B) (hR : 0 ≤ R) : weight n A R ≤ weight n B R := by
  unfold weight
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)

private theorem phaseTrace_weight_le_succ (m : ℕ) {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) :
    weight m A R ≤ weight (m+1) A R := by
  have hr := zero_le_one.trans hR
  have hm : (m:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ m
  have hfac : (m.factorial:ℝ) ≤ ((m+1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  unfold weight
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_right₀ hR (Nat.le_succ m))
      (pow_le_pow_left₀ (by positivity) hfac 2) (sq_nonneg _) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 16) hA))
    (Real.exp_nonneg _) (by positivity)

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxSize 256 in
/-- On the full space, the phase trace and scaled composition use just
one more angular derivative of the profile, before the fixed shift
in the common Carleman exponent. The spatial weight is kept pointwise. -/
theorem profilePhaseGraph_weighted_spatialJets_l2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (μ : Measure Space) {p A H R G D freq : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hR : 1 ≤ R) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq)
    (radial : Space → ℝ) (hradial : Measurable radial) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hPer : ∀ x, Function.Periodic (fun θ => F (x,θ)) p)
    (hPhase : ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ y)) x‖ ≤ D*weight n A G)
    (hNorm : ∀ n, eLpNorm (fun z => radial z.1 • iteratedFDeriv ℝ n F z) 2
      (μ.prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal (H*weight n A R))
    (m : ℕ) :
    let B := (2:ℝ)^15*A
    let C := Real.sqrt (2/p+2*p)*(H*R*Real.exp B)
    eLpNorm (fun x => radial x • iteratedFDeriv ℝ m (fun y => F (y,freq*φ y)) x) 2 μ ≤
      ENNReal.ofReal (freq^m*(C*weight m B (G*(D*(4*R)+2)*Real.exp B))) := by
  intro B C
  let g (x : Space) := (x,φ x)
  let L : (Space × ℝ) →L[ℝ] Space × ℝ := (fst ℝ Space ℝ).prod (freq • snd ℝ Space ℝ)
  have hf₀ := zero_le_one.trans hf
  have hL : ‖L‖ ≤ freq := by
    apply opNorm_le_bound _ hf₀
    intro z
    change ‖(z.1,freq*z.2)‖ ≤ freq*‖z‖
    refine norm_prod_le_iff.mpr ⟨(norm_fst_le z).trans ?_,?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg z)
    · rw [norm_mul,Real.norm_of_nonneg hf₀]
      exact mul_le_mul_of_nonneg_left (norm_snd_le z) hf₀
  have hAB : A ≤ B := by dsimp only [B]; nlinarith only [hA]
  have hB := hA.trans hAB
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk hφ
  have hGraph : ContDiff ℝ ∞ (L ∘ g) := L.contDiff.comp hg
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => radial x • iteratedFDeriv ℝ n F (L (g x))) μ :=
    hradial.aestronglyMeasurable.smul (((hF.continuous_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).comp hGraph.continuous).aestronglyMeasurable)
  have hTrace (n : ℕ) : eLpNorm (fun x => radial x • iteratedFDeriv ℝ n F (L (g x))) 2 μ ≤
      ENNReal.ofReal (C*weight n B (4*R)) := by
    let V := (Space × ℝ) [×n]→L[ℝ] E
    let M : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => Space × ℝ) E :=
      ContinuousMultilinearMap.toMultilinearMapLinear
    let : FiniteDimensional ℝ V :=
      FiniteDimensional.of_injective M ContinuousMultilinearMap.toMultilinearMap_injective
    let : SecondCountableTopology V := (Module.finBasis ℝ V).equivFunL.toHomeomorph.secondCountableTopology
    let : MeasurableSpace V := borel V
    let : BorelSpace V := ⟨rfl⟩
    let K := (H*R*Real.exp B)*weight n B (4*R)
    have hK : 0 ≤ K := by dsimp only [K,weight]; positivity
    have hNext : H*weight (n+1) A R ≤ K := by
      calc
        _ ≤ H*((R*Real.exp B)*weight n B (4*R)) :=
          mul_le_mul_of_nonneg_left (phaseTrace_weight_succ n hA (zero_le_one.trans hR)) hH
        _ = _ := by dsimp only [K]; ring
    have hNow := (mul_le_mul_of_nonneg_left (phaseTrace_weight_le_succ n hA hR) hH).trans hNext
    have h := Angle.phaseGraph_weighted_phaseJet_l2_le n μ hp radial (fun x => freq*φ x) hradial hF hPer hK
      ((hNorm n).trans (ENNReal.ofReal_le_ofReal hNow))
      ((hNorm (n+1)).trans (ENNReal.ofReal_le_ofReal hNext))
    change eLpNorm (fun x => radial x • iteratedFDeriv ℝ n F (x,freq*φ x)) 2 μ ≤ _
    simpa only [K,C,mul_assoc] using h
  have h := eLpNorm_iteratedFDerivWithin_scaledPhase_le_weight (f := g) (g := F)
    uniqueDiffOn_univ uniqueDiffOn_univ hg.contDiffOn hF.contDiffOn μ
    (Eventually.of_forall fun x => mem_univ x) (p := 2) (by norm_num) radial hf hB hC hD hG
    (by positivity : 0 ≤ 4*R) L hL (fun _ _ => mem_univ _)
    (fun n hn x _ => by
      rw [iteratedFDerivWithin_univ]
      exact (hPhase n hn x).trans (mul_le_mul_of_nonneg_left (phaseTrace_weight_mono_exponent n hAB hG) hD))
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hMeas n)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hTrace n) m
  have he : F ∘ L ∘ g = fun y => F (y,freq*φ y) := rfl
  simpa only [iteratedFDerivWithin_univ,he] using h

end ChaplyginBlowup.Acoustic
