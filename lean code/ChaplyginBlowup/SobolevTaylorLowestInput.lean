import ChaplyginBlowup.SobolevTaylorRealDelta
import ChaplyginBlowup.SobolevTrajectory
import ChaplyginBlowup.CoordinateJetNorm

/-! The fixed lowest low-pass has all of the required integer
derivatives controlled by the original spatial L² norm. -/

noncomputable section

open MeasureTheory Filter Finset LineDeriv
open scoped ContDiff FourierTransform SchwartzMap ENNReal LineDeriv

namespace ChaplyginBlowup.Sobolev

theorem norm_taylorLowPass_toLp_le (j : ℕ) (f : 𝓢(Space,ℂ)) :
    ‖(taylorLowPass j f).toLp 2‖ ≤ ‖f.toLp 2‖ := by
  have normRead (v : 𝓢(Space,ℂ)) : ‖v.toLp 2‖ = lpNorm (𝓕 v : 𝓢(Space,ℂ)) 2 volume := by
    have eq := Lp.norm_fourier_eq (v.toLp 2)
    rw [SchwartzMap.toLp_fourier_eq] at eq
    rw [← eq,SchwartzMap.norm_toLp,← toReal_eLpNorm ((𝓕 v).memLp 2 volume).1]
  have hF := (𝓕 f).memLp 2 (volume : Measure Space)
  have pointwise (ξ : Space) : ‖(𝓕 (taylorLowPass j f)) ξ‖ ≤ ‖(𝓕 f) ξ‖ := by
    rw [fourier_taylorLowPass,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_taylorCutoff_le_one _)
  rw [normRead (taylorLowPass j f),normRead f]
  exact (lpNorm_mono_real hF.norm pointwise).trans_eq (lpNorm_norm hF.1 2)

private theorem taylorLowPass_zero_word_bound (f : 𝓢(Space,ℝ)) (w : List Space)
    (hUnit : ∀ d ∈ w, ‖d‖ ≤ 1) :
    let u := taylorLowPassℝ 0 f
    let g := f.postcompCLM Complex.ofRealCLM
    MemLp (orderedDerivative w u) 2 volume ∧
      lpNorm (orderedDerivative w u) 2 volume ≤ (4*Real.pi)^w.length*‖g.toLp 2‖ := by
  intro u g
  obtain ⟨hMem,hNorm⟩ := lpNorm_orderedDerivative_eq_complex_toLp u (taylorLowPass 0 g)
    (ofReal_taylorLowPassℝ 0 f) w
  have hBand := norm_iteratedLineDeriv_taylorLowPass_zero_toLp_le (n := w.length) g w.get
    (fun i => hUnit _ (List.get_mem w i))
  have hSize := mul_le_mul_of_nonneg_left (norm_taylorLowPass_toLp_le 0 g)
    (show 0 ≤ (4*Real.pi)^w.length by positivity)
  exact ⟨hMem,hNorm.le.trans (hBand.trans hSize)⟩

private theorem taylor_tensor_bound_of_unit_words
    (u : Space → ℝ) (hu : ContDiff ℝ ∞ u) {B : ℝ} (hB : 0 ≤ B)
    (hWords : ∀ w : List Space, (∀ d ∈ w, ‖d‖ ≤ 1) →
      MemLp (orderedDerivative w u) 2 volume ∧
        lpNorm (orderedDerivative w u) 2 volume ≤ (4*Real.pi)^w.length*B)
    (m k : ℕ) (hk : k ≤ m) :
    MemLp (iteratedFDeriv ℝ k u) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ k u) 2 volume ≤ (12*Real.pi)^m*B := by
  have words (I : List (Fin 3)) (hlen : I.length = k) :
      MemLp (coordinateJet u I) 2 volume ∧
      lpNorm (coordinateJet u I) 2 volume ≤ (4*Real.pi)^k*B := by
    have hUnit (e : Space) (he : e ∈ I.map axis) : ‖e‖ ≤ 1 := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      simp [axis,PiLp.norm_single]
    simpa only [coordinateJet,List.length_map,hlen] using hWords (I.map axis) hUnit
  obtain ⟨hMem,hn⟩ := lpNorm_iteratedFDeriv_le_coordinateWords hu k volume
    (show 0 ≤ (4*Real.pi)^k*B by positivity) words
  refine ⟨hMem,hn.trans ?_⟩
  rw [← mul_assoc,← mul_pow,show (3:ℝ)*(4*Real.pi) = 12*Real.pi by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [Real.two_le_pi]) hk) hB

theorem taylorLowPassℝ_zero_tensors_le (f : 𝓢(Space,ℝ)) (m k : ℕ) (hk : k ≤ m) :
    let u : Space → ℝ := taylorLowPassℝ 0 f
    let g : 𝓢(Space,ℂ) := f.postcompCLM Complex.ofRealCLM
    MemLp (iteratedFDeriv ℝ k u) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ k u) 2 volume ≤ (12*Real.pi)^m*‖g.toLp 2‖ := by
  intro u g
  let cap : ℝ := ‖g.toLp 2 (volume : Measure Space)‖
  have nonneg : 0 ≤ cap := norm_nonneg (g.toLp 2 (volume : Measure Space))
  have smooth : ContDiff ℝ ∞ u := (taylorLowPassℝ 0 f).smooth'
  have bounds (w : List Space) (hw : ∀ e ∈ w, ‖e‖ ≤ 1) :
      MemLp (orderedDerivative w u) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative w u) 2 volume ≤ (4*Real.pi)^w.length*cap :=
    taylorLowPass_zero_word_bound f w hw
  change MemLp (iteratedFDeriv ℝ k u) 2 (volume : Measure Space) ∧
    lpNorm (iteratedFDeriv ℝ k u) 2 volume ≤ (12*Real.pi)^m*cap
  clear_value cap
  clear_value u
  clear_value g
  exact taylor_tensor_bound_of_unit_words u smooth nonneg bounds m k hk

theorem lpNorm_taylorLowPassℝ_top_le {B : ℝ} (hB : 0 ≤ B) (f : 𝓢(Space,ℝ))
    (hf : ∀ x, ‖f x‖ ≤ B) :
    lpNorm (taylorLowPassℝ 0 f) ∞ volume ≤ (∫ y : Space, ‖taylorKernel y‖)*B := by
  let u := taylorLowPassℝ 0 f
  let C := (∫ y : Space, ‖taylorKernel y‖)*B
  have hC : 0 ≤ C := mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hB
  have hEst : eLpNorm u ∞ volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (norm_taylorLowPassℝ_le 0 f hf))
  rw [← toReal_eLpNorm (u.memLp ∞ volume).1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEst).trans_eq (ENNReal.toReal_ofReal hC)

end ChaplyginBlowup.Sobolev
