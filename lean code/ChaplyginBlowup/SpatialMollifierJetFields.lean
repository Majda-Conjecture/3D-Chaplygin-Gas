import ChaplyginBlowup.SpatialMollifierJets
import ChaplyginBlowup.SpatialMollifierRepresentative
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Connect every Hilbert-space derivative of a mollified field to
the classical derivative of its smooth pointwise representative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal Convolution

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def spatialMollifierJetKernel (n : ℕ) (l : List Space) (x : Space) : ℝ :=
  spatialMollifierJetTest n l (-x)

theorem spatialMollifierJetKernel_smooth (n : ℕ) (l : List Space) :
    ContDiff ℝ ∞ (spatialMollifierJetKernel n l) :=
  (spatialMollifierJetTest n l).contDiff.comp contDiff_id.neg

theorem spatialMollifierJetKernel_compact (n : ℕ) (l : List Space) :
    HasCompactSupport (spatialMollifierJetKernel n l) :=
  (spatialMollifierJetTest n l).hasCompactSupport.comp_homeomorph (Homeomorph.neg Space)

theorem spatialMollifierJetKernel_fderiv (n : ℕ) (l : List Space) (e x : Space) :
    fderiv ℝ (spatialMollifierJetKernel n l) x e = spatialMollifierJetKernel n (e :: l) x := by
  let φ := spatialMollifierJetTest n l
  have hD := ((φ.contDiff.differentiable (by simp) (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id x).neg).fderiv
  change fderiv ℝ ((φ : Space → ℝ) ∘ fun y : Space => -y) x e =
    -TestFunction.lineDerivCLM (k := ⊤) ℝ e φ (-x)
  rw [hD,ContinuousLinearMap.comp_apply,neg_apply,id_apply,map_neg,
    TestFunction.lineDerivCLM_apply,if_pos (by simp)]
  rw [(φ.contDiff.differentiable (by simp) (-x)).lineDeriv_eq_fderiv]

def spatialMollifierJetField (n : ℕ) (l : List Space) (u : HilbertSpatialL2 E) : Space → E :=
  spatialConvolution (spatialMollifierJetKernel n l) u

theorem spatialMollifierJetField_ae (n : ℕ) (l : List Space) (u : HilbertSpatialL2 E) :
    (spatialMollifierJet n l u : Space → E) =ᵐ[volume] spatialMollifierJetField n l u :=
  spatialTranslationAverage_ae_spatialConvolution (spatialMollifierJetTest n l).contDiff
    (spatialMollifierJetTest n l).hasCompactSupport u

theorem spatialMollifierJetField_smooth (n : ℕ) (l : List Space) (u : HilbertSpatialL2 E) :
    ContDiff ℝ ∞ (spatialMollifierJetField n l u) :=
  spatialConvolution_smooth (spatialMollifierJetKernel_smooth n l)
    (spatialMollifierJetKernel_compact n l) (Lp.memLp u)

theorem spatialMollifierJetField_norm_le (n : ℕ) (l : List Space) (u : HilbertSpatialL2 E)
    (x : Space) :
    ‖spatialMollifierJetField n l u x‖ ≤
      lpNorm (spatialMollifierJetKernel n l) 2 (volume : Measure Space)*‖u‖ := by
  have hk : MemLp (spatialMollifierJetKernel n l) 2 (volume : Measure Space) :=
    (spatialMollifierJetKernel_smooth n l).continuous.memLp_of_hasCompactSupport
      (spatialMollifierJetKernel_compact n l)
  rw [Lp.norm_def,toReal_eLpNorm (Lp.aestronglyMeasurable u)]
  exact spatialConvolution_norm_le hk (Lp.memLp u) x

theorem spatialMollifierJetField_fderiv (n : ℕ) (l : List Space) (e : Space)
    (u : HilbertSpatialL2 E) (x : Space) :
    fderiv ℝ (spatialMollifierJetField n l u) x e = spatialMollifierJetField n (e :: l) u x := by
  rw [spatialMollifierJetField,spatialConvolution_fderiv (spatialMollifierJetKernel_smooth n l)
    (spatialMollifierJetKernel_compact n l) (Lp.memLp u)]
  simp_rw [spatialMollifierJetKernel_fderiv n l e]
  rfl

theorem spatialMollifierJetField_of_weakDerivatives (n : ℕ) (l : List Space)
    (u : List Space → HilbertSpatialL2 E)
    (hu : ∀ j e, IsSpatialWeakDerivative e (u j) (u (e :: j))) :
    spatialMollifierJetField n l (u []) = spatialMollifierJetField n [] (u l) := by
  refine (Continuous.ae_eq_iff_eq (volume : Measure Space)
    (spatialMollifierJetField_smooth n l (u [])).continuous
    (spatialMollifierJetField_smooth n [] (u l)).continuous).mp ?_
  have he := spatialMollifierJet_eq_of_weakDerivatives n u hu l
  rw [← spatialMollifierJet_nil] at he
  exact (spatialMollifierJetField_ae n l _).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun z : HilbertSpatialL2 E => (z : Space → E)) he)).trans
      (spatialMollifierJetField_ae n [] _))

end ChaplyginBlowup
