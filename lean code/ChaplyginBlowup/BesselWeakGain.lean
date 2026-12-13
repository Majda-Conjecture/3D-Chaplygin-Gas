import ChaplyginBlowup.AcousticBesselHessian
import ChaplyginBlowup.AcousticBesselWeakCommutator
import ChaplyginBlowup.SchwartzSpatialTests

/-! The true Bessel field gains a spatial weak derivative represented
by the bounded Fourier multiplier. There is no separate choice of the
derivative representative. -/

noncomputable section

open MeasureTheory Filter FourierTransform TemperedDistribution ContinuousLinearMap
open scoped Distributions SchwartzMap LineDeriv RealInnerProductSpace Topology

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

set_option maxHeartbeats 2800000 in
private theorem compactTest_real_pairing (u : SpatialL2) (φ : SpatialTest ℂ) (ψ : 𝓢(Space,ℂ))
    (hψ : ∀ x, ψ x = star (φ x)) :
    Complex.reCLM ((u : Dist) ψ) = ⟪u,spatialTestL2 φ⟫ := by
  have hI : Integrable (fun x => ψ x • u x) (volume : Measure Space) :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp u)
  rw [Lp.toTemperedDistribution_apply,← Complex.reCLM.integral_comp_comm hI,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialTestL2_ae φ] with x hx
  rw [hx,hψ,← real_inner_comm (u x) (φ x),real_inner_eq_re_inner ℂ,RCLike.inner_apply'] <;> rfl

set_option maxHeartbeats 4400000 in
theorem isSpatialWeakDerivative_of_tempered {u v : SpatialL2} {e : Space}
    (h : ∂_{e} (u : Dist) = (v : Dist)) :
    IsSpatialWeakDerivative e u v := by
  intro φ
  let ψ : 𝓢(Space,ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let Ψ := ψ.postcompCLM C
  let dφ : SpatialTest ℂ := TestFunction.lineDerivCLM ℝ e φ
  have hΨ (x : Space) : Ψ x = star (φ x) := rfl
  have hdΨ (x : Space) : (∂_{e} Ψ) x = star (dφ x) := by
    have hf : HasFDerivAt (Ψ : Space → ℂ) (C.comp (fderiv ℝ (φ : Space → ℂ) x)) x :=
      C.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,hf.fderiv,comp_apply]
    have he : dφ x = fderiv ℝ (φ : Space → ℂ) x e := by
      change (TestFunction.lineDerivCLM ℝ e φ : SpatialTest ℂ) x = _
      rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [he] <;> rfl
  have he := congrArg (fun d : Dist => Complex.reCLM (d Ψ)) h
  change Complex.reCLM ((∂_{e} (u : Dist)) Ψ) = Complex.reCLM ((v : Dist) Ψ) at he
  rw [TemperedDistribution.lineDerivOp_apply_apply,map_neg,map_neg,compactTest_real_pairing u dφ _ hdΨ,
    compactTest_real_pairing v φ _ hΨ] at he
  exact he.symm

def conjugateSchwartz (ψ : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  ψ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem conjugateSchwartz_conjugate (ψ : 𝓢(Space,ℂ)) :
    conjugateSchwartz (conjugateSchwartz ψ) = ψ := by
  ext x
  simp [conjugateSchwartz,SchwartzMap.postcompCLM_apply]

theorem conjugateSchwartz_lineDeriv (ψ : 𝓢(Space,ℂ)) (d : Space) :
    ∂_{d} (conjugateSchwartz ψ) = conjugateSchwartz (∂_{d} ψ) := by
  ext x
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have h : HasFDerivAt (conjugateSchwartz ψ : Space → ℂ) (C.comp (fderiv ℝ ψ x)) x :=
    C.hasFDerivAt.comp x (ψ.hasFDerivAt x)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,h.fderiv,comp_apply]
  simp only [conjugateSchwartz,SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,C]

theorem schwartz_real_pairing (u : SpatialL2) (ψ : 𝓢(Space,ℂ)) :
    Complex.reCLM ((u : Dist) ψ) = ⟪u,(conjugateSchwartz ψ).toLp 2 volume⟫ := by
  have hI : Integrable (fun x => ψ x • u x) (volume : Measure Space) :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp u)
  rw [Lp.toTemperedDistribution_apply,← Complex.reCLM.integral_comp_comm hI,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(conjugateSchwartz ψ).coeFn_toLp 2 volume] with x hx
  rw [hx,← real_inner_comm (u x) ((conjugateSchwartz ψ) x),
    real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  change (ψ x*u x).re = (star (star (ψ x))*u x).re
  rw [star_star]

set_option maxHeartbeats 6300000 in
theorem tempered_lineDeriv_of_isSpatialWeakDerivative {u v : SpatialL2} {e : Space}
    (h : IsSpatialWeakDerivative e u v) :
    ∂_{e} (u : Dist) = (v : Dist) := by
  have hWeak (ψ : 𝓢(Space,ℂ)) :
      ⟪v,ψ.toLp 2 volume⟫ = -⟪u,(∂_{e} ψ).toLp 2 volume⟫ := by
    have hApprox := exists_compact_spatialTests_tendsto_schwartz ψ
    rcases hApprox with ⟨φ,hφ,hφd⟩
    have hcV : Continuous (fun U : SpatialL2 => ⟪v,U⟫) := continuous_const.inner continuous_id
    have hcU : Continuous (fun U : SpatialL2 => ⟪u,U⟫) := continuous_const.inner continuous_id
    have hV := (hcV.tendsto (ψ.toLp 2 volume)).comp hφ
    have hU := ((hcU.tendsto ((∂_{e} ψ).toLp 2 volume)).comp (hφd e)).neg
    exact tendsto_nhds_unique hV (hU.congr' (Eventually.of_forall fun n => (h (φ n)).symm))
  have hr (ψ : 𝓢(Space,ℂ)) :
      Complex.reCLM ((∂_{e} (u : Dist)) ψ) = Complex.reCLM ((v : Dist) ψ) := by
    rw [TemperedDistribution.lineDerivOp_apply_apply,map_neg,map_neg,
      schwartz_real_pairing,schwartz_real_pairing,← conjugateSchwartz_lineDeriv]
    exact (hWeak (conjugateSchwartz ψ)).symm
  ext1 ψ
  apply Complex.ext
  · exact hr ψ
  · have hI := hr (Complex.I • ψ)
    simp only [map_smul,Complex.reCLM_apply,smul_eq_mul] at hI
    simpa only [mul_comm Complex.I,Complex.mul_I_re,neg_inj] using hI

theorem besselL2_hasWeakDerivative (u : SpatialL2) (i : Fin 3) :
    IsSpatialWeakDerivative (axis i) (besselL2 u) (besselGradientL2 i u) := by
  apply isSpatialWeakDerivative_of_tempered
  rw [← physicalBesselDist_of_L2,physicalBesselGradientDist_of_L2]

theorem besselGradientL2_hasWeakDerivative (u : SpatialL2) (i j : Fin 3) :
    IsSpatialWeakDerivative (axis i) (besselGradientL2 j u) (besselHessianL2 i j u) := by
  apply isSpatialWeakDerivative_of_tempered
  rw [← physicalBesselGradientDist_of_L2,← physicalBesselDist_lineDeriv_comm,
    physicalBesselHessianDist_of_L2]

theorem besselL2_preserves_weakDerivative {u v : SpatialL2} {e : Space}
    (h : IsSpatialWeakDerivative e u v) :
    IsSpatialWeakDerivative e (besselL2 u) (besselL2 v) := by
  apply isSpatialWeakDerivative_of_tempered
  rw [← physicalBesselDist_of_L2,← physicalBesselDist_of_L2,
    ← physicalBesselDist_lineDeriv_comm,tempered_lineDeriv_of_isSpatialWeakDerivative h]

theorem besselGradientL2_preserves_weakDerivative {u v : SpatialL2} {e : Space}
    (h : IsSpatialWeakDerivative e u v) (i : Fin 3) :
    IsSpatialWeakDerivative e (besselGradientL2 i u) (besselGradientL2 i v) := by
  apply isSpatialWeakDerivative_of_tempered
  rw [← physicalBesselGradientDist_of_L2,← physicalBesselGradientDist_of_L2,
    tempered_lineDeriv_comm e (axis i),← physicalBesselDist_lineDeriv_comm,
    tempered_lineDeriv_of_isSpatialWeakDerivative h]

theorem besselHessianL2_preserves_weakDerivative {u v : SpatialL2} {e : Space}
    (h : IsSpatialWeakDerivative e u v) (i j : Fin 3) :
    IsSpatialWeakDerivative e (besselHessianL2 i j u) (besselHessianL2 i j v) := by
  apply isSpatialWeakDerivative_of_tempered
  rw [← physicalBesselHessianDist_of_L2,← physicalBesselHessianDist_of_L2,
    tempered_lineDeriv_comm e (axis i),← physicalBesselDist_lineDeriv_comm,
    tempered_lineDeriv_comm e (axis j),tempered_lineDeriv_of_isSpatialWeakDerivative h]

end ChaplyginBlowup.Sobolev
