import ChaplyginBlowup.SobolevTaylorCompositionLimit
import ChaplyginBlowup.SobolevTaylorInputEnergy
import ChaplyginBlowup.SobolevTaylorRealLowPassBounds
import ChaplyginBlowup.SobolevTaylorRealDelta
import ChaplyginBlowup.SobolevTaylorIncrementFourier
import ChaplyginBlowup.SobolevDyadicTaylorLimit

/-! Taylor's high-frequency part for the real scalar composition used
in the density readout. All terms come from one physical input field. -/

noncomputable section

open MeasureTheory Finset
open scoped ContDiff SchwartzMap

namespace ChaplyginBlowup.Sobolev

set_option maxHeartbeats 6500000 in
theorem exists_real_taylor_high_frequency_bound {s : ℝ} (m : ℕ)
    (hs : 0 < s) (hsm : s < (m:ℝ)) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (G : ℝ → ℝ), ContDiff ℝ ∞ G →
      (∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fderiv ℝ G) x‖ ≤ C) →
      ∀ (f : 𝓢(Space,ℝ)), (∀ x, ‖f x‖ ≤ B) →
      let fC := f.postcompCLM Complex.ofRealCLM
      ∀ g : SpatialL2, IsWeightedTransform s (fC.toLp 2) g →
      ∃ U F : SpatialL2, (U : Space → ℂ) =ᵐ[volume]
          (fun x => ((G (f x)-G (taylorLowPassℝ 0 f x) : ℝ) : ℂ)) ∧
        IsWeightedTransform s U F ∧ ‖F‖ ≤ A*‖g‖ := by
  obtain ⟨R₀,hR₀,smooth⟩ := exists_taylorLowPassℝ_segment_spatial_bounds m hB
  let R := max R₀ (8*Real.pi)
  let M := (m.factorial:ℝ)*C
  let K := M*(12*R)^m
  let P := (1-(2:ℝ)^(s-m))⁻¹+(1-(2:ℝ)^(-s))⁻¹
  let A := ((2:ℝ)^(2*s)*P)*(K*Real.sqrt 2)
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hC
  have hTwelve : 1 ≤ 12*R := by linarith only [hR]
  have hK : 0 ≤ K := mul_nonneg hM (by positivity : 0 ≤ (12*R)^m)
  have hMK : M ≤ K := le_mul_of_one_le_right hM (one_le_pow₀ hTwelve)
  have hP : 0 ≤ P := by
    have rate₁ : (2:ℝ)^(s-m) ≤ 1 := by
      rw [← Real.rpow_zero (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_nonpos.mpr hsm.le)
    have rate₂ : (2:ℝ)^(-s) ≤ 1 := by
      rw [← Real.rpow_zero (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr hs.le)
    exact add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr rate₁)) (inv_nonneg.mpr (sub_nonneg.mpr rate₂))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro G hG outer f hf fC g hg
  let E (j : ℕ) := ‖(taylorDelta j fC).toLp 2‖
  have caps (j : ℕ) : ∃ U F : SpatialL2,
      (U : Space → ℂ) =ᵐ[volume] (fun x =>
          ((G (taylorLowPassℝ (j+1) f x)-G (taylorLowPassℝ j f x) : ℝ) : ℂ)) ∧
      IsWeightedTransform m U F ∧ ‖U‖ ≤ K*E j ∧ ‖F‖ ≤ (2:ℝ)^((m:ℝ)*(j:ℝ))*(K*E j) := by
    let r := R*(2:ℝ)^j
    have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num))
    have hScale : (8*Real.pi)*(2:ℝ)^j ≤ r := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hDer : R₀*(2:ℝ)^j ≤ r := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h0 : 0 ≤ (8*Real.pi)*(2:ℝ)^j := by positivity
    have both (x : Space) (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
        ‖iteratedFDeriv ℝ i (taylorLowPassℝ j f) x‖ ≤ r^i ∧
        ‖iteratedFDeriv ℝ i (taylorLowPassℝ (j+1) f) x‖ ≤ r^i := by
      have s := smooth j f hf x i hi him
      have hp := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hR₀) (by positivity)) hDer i
      exact ⟨s.1.trans hp,s.2.trans hp⟩
    let u : Space → ℝ := taylorLowPassℝ j f
    let v : Space → ℝ := taylorLowPassℝ (j+1) f
    let band : 𝓢(Space,ℝ) := taylorLowPassℝ (j+1) f-taylorLowPassℝ j f
    have readBand : (⇑band : Space → ℝ) = v-u := by
      funext x
      exact sub_apply (taylorLowPassℝ (j+1) f) (taylorLowPassℝ j f) x
    have inc (w : List Space) (_hw : w.length ≤ m) (hUnit : ∀ e ∈ w, ‖e‖ ≤ 1) :
        MemLp (orderedDerivative w (v-u)) 2 volume ∧
        lpNorm (orderedDerivative w (v-u)) 2 volume ≤ E j*r^w.length := by
      rw [← readBand]
      have raw := lpNorm_orderedDerivative_real_taylorDelta_le j f w hUnit
      exact ⟨raw.1,raw.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hScale _) (norm_nonneg _))⟩
    obtain ⟨V,F,hV,hF,hLow,hHigh⟩ := exists_taylorIncrement_fourier_budget G hG
      (u := u) (v := v) ((taylorLowPassℝ j f).smooth ⊤) ((taylorLowPassℝ (j+1) f).smooth ⊤) m
      (C := C) (E := E j) (r := r) hC (norm_nonneg _) hr outer both inc
    have freq : ((2:ℝ)^j)^m = (2:ℝ)^((m:ℝ)*(j:ℝ)) := by
      rw [← pow_mul,← Real.rpow_natCast,Nat.cast_mul,mul_comm (j:ℝ)]
    refine ⟨V,F,hV,hF,hLow.trans (mul_le_mul_of_nonneg_right hMK (norm_nonneg _)),hHigh.trans_eq ?_⟩
    change (M*E j)*(12*(R*(2:ℝ)^j))^m = _
    rw [← mul_assoc 12,mul_pow,freq]
    dsimp only [K]
    ring
  choose V F hV hF hL hH using caps
  let Q := K*Real.sqrt 2*‖g‖
  have energy (N : ℕ) : (∑ j ∈ range N, ((2:ℝ)^(s*(j:ℝ))*(K*E j))^2) ≤ Q^2 := by
    calc
      _ = K^2*(∑ j ∈ range N, ((2:ℝ)^(s*(j:ℝ))*E j)^2) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ K^2*(2*‖g‖^2) := mul_le_mul_of_nonneg_left (sum_taylorDelta_l2_sq_le hs.le (range N) fC g hg) (sq_nonneg _)
      _ = _ := by
        change K^2*(2*‖g‖^2) = (K*Real.sqrt 2*‖g‖)^2
        rw [mul_pow (K*Real.sqrt 2) ‖g‖ 2, mul_pow K (Real.sqrt 2) 2,
          Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
        ring
  have hD (x : ℝ) : ‖fderiv ℝ G x‖ ≤ C := by
    have h := outer 0 (Nat.zero_le m) x
    rwa [norm_iteratedFDeriv_zero] at h
  obtain ⟨U,rep,limit⟩ := exists_taylorComposition_spatial_limit G (hG.of_le (by simp)) hC hD f V hV
  obtain ⟨J,hJ,hCap⟩ := exists_weightedTransform_of_dyadic_sums_tendsto m hs hsm (by dsimp only [Q]; positivity)
    V F (fun j => K*E j) (fun j => mul_nonneg hK (norm_nonneg _)) hF hL hH energy U limit
  exact ⟨U,J,rep,hJ,hCap.trans_eq (by dsimp only [A,P,Q]; ring)⟩

end ChaplyginBlowup.Sobolev
