import ChaplyginBlowup.SobolevTaylorDeltaBernstein
import ChaplyginBlowup.SobolevTaylorRealLowPass
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The real dyadic difference has the complex Fourier representative
used in Plancherel, including its ordered spatial derivatives. -/

noncomputable section

open MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

theorem lpNorm_orderedDerivative_eq_complex_toLp
    (f : 𝓢(Space,ℝ)) (F : 𝓢(Space,ℂ)) (hF : ∀ x, (f x : ℂ) = F x) (w : List Space) :
    MemLp (orderedDerivative w f) 2 volume ∧
      lpNorm (orderedDerivative w f) 2 volume = ‖(∂^{w.get} F).toLp 2‖ := by
  let b := ∂^{w.get} f
  let B := ∂^{w.get} F
  have read (x : Space) : b x = orderedDerivative w f x := by
    rw [show b x = iteratedFDeriv ℝ w.length f x w.get from SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    rw [iteratedFDeriv_apply_directionWord w.length w.get (f.smooth ⊤),List.ofFn_get]
  have readNorm (x : Space) : ‖b x‖ = ‖B x‖ := by
    have eq : (F : Space → ℂ) = Complex.ofRealCLM ∘ f := funext fun y => (hF y).symm
    have lift : B x = (b x : ℂ) := by
      simp only [B,b,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      rw [eq,Complex.ofRealCLM.iteratedFDeriv_comp_left (f.contDiffAt (w.length:ℕ∞)) le_rfl]
      rfl
    rw [lift,Complex.norm_real]
  have hMem := (b.memLp 2 volume).ae_eq (Filter.Eventually.of_forall read)
  refine ⟨hMem,?_⟩
  rw [← toReal_eLpNorm hMem.1,SchwartzMap.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun x => (congrArg norm (read x).symm).trans (readNorm x)

theorem lpNorm_orderedDerivative_real_taylorDelta_le (j : ℕ) (f : 𝓢(Space,ℝ))
    (w : List Space) (hUnit : ∀ e ∈ w, ‖e‖ ≤ 1) :
    let D := taylorDelta j (f.postcompCLM Complex.ofRealCLM)
    let d : Space → ℝ := taylorLowPassℝ (j+1) f-taylorLowPassℝ j f
    MemLp (orderedDerivative w d) 2 volume ∧
      lpNorm (orderedDerivative w d) 2 volume ≤ ‖D.toLp 2‖*(8*Real.pi*(2:ℝ)^j)^w.length := by
  intro D d
  let e : 𝓢(Space,ℝ) := taylorLowPassℝ (j+1) f-taylorLowPassℝ j f
  have read (x : Space) : (e x : ℂ) = D x := by
    simp only [e,D,taylorDelta,SchwartzMap.sub_apply,Complex.ofReal_sub,ofReal_taylorLowPassℝ]
  obtain ⟨hMem,hNorm⟩ := lpNorm_orderedDerivative_eq_complex_toLp e D read w
  refine ⟨hMem,?_⟩
  change lpNorm (orderedDerivative w e) 2 volume ≤ _
  rw [hNorm,mul_comm]
  exact norm_iteratedLineDeriv_taylorDelta_toLp_le j (f.postcompCLM Complex.ofRealCLM) w.get
    (fun k => hUnit _ (List.get_mem w k))

end ChaplyginBlowup.Sobolev
