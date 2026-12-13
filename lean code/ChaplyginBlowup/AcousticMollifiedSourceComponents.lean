import ChaplyginBlowup.AcousticActualFluxSourceSplit
import ChaplyginBlowup.AcousticSpatialMollifiedSourceLimit

/-! Identify all three components of the physical ordinary and annular
sources that enter the same closed energy and radial laws. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Helmholtz ChaplyginBlowup.Dyadic

/-- An actual spatial convolution commutes with the weak gradient of a
canonical homogeneous potential on the original time slices. -/
theorem Variables.Sobolev.gradient_spatialConvolution_potential {τ : Measure ℝ}
    {U : Variables ℝ} (hU : U.Sobolev τ) (κ : ScalarTest) :
    ∀ᵐ t ∂τ, gradient (spatialConvolution κ (fun y => U.potential (t,y))) =
      spatialConvolution κ (fun y => U.q (t,y)) := by
  have h₀ : gradient (fun _ : Space => (1:ℝ)) = 0 := by
    funext x
    show gradient (Function.const Space (1:ℝ)) x = 0
    rw [gradient,fderiv_const]
    change (InnerProductSpace.toDual ℝ Space).symm (0 : Space →L[ℝ] ℝ) = 0
    exact map_zero _
  simpa only [cutField,localizedGradient,h₀,Pi.zero_apply,one_mul,one_smul,smul_zero,add_zero] using
    hU.gradient_spatialConvolution_cutoff κ (χ := fun _ => (1:ℝ)) contDiff_const

set_option maxHeartbeats 2200000 in
/-- The source in the exact laws of the same spatial approximation has
the pressure, the canonical potential, and its weak gradient supplied
by the original two spatially convolved sources and the true flux error. -/
theorem spatiallyMollify_source_components_of_physical_error {τ : Measure ℝ}
    (n : ℕ) {U F W E : Variables ℝ} (hF : F.Sobolev τ) (hW : W.Sobolev τ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {G f : SpaceTime → ℝ}
    (hLoc : ∀ᵐ t ∂τ, LocallyIntegrable (fun x => U.kineticPair (t,x)) volume ∧
      LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (U.kineticPair (t,x))) volume)
    (hErr : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      E.p (t,x) = divergence (fun y => (physicalSpatialFluxError n c v U (t,y)).snd) x ∧
      E.q (t,x) = gradient (fun y => (physicalSpatialFluxError n c v U (t,y)).fst) x ∧
      E.potential (t,x) = (physicalSpatialFluxError n c v U (t,x)).fst)
    (hDifferentiable : ∀ᵐ t ∂τ,
      Differentiable ℝ (fun x => spatiallyMollify n F.potential (t,x)) ∧
      Differentiable ℝ (fun x => spatiallyMollify n W.potential (t,x)) ∧
      Differentiable ℝ (fun x => (physicalSpatialFluxError n c v U (t,x)).fst)) :
    let κ := spatialSmoothingTest n
    let p t := spatialConvolution κ (fun x => U.p (t,x))
    let q t := spatialConvolution κ (fun x => U.q (t,x))
    let A (t : ℝ) (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
    let B (t : ℝ) (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
    let Aδ (t : ℝ) (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (q t x) (p t x)
    let Bδ (t : ℝ) (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (q t x) (p t x)
    (∀ᵐ t ∂τ, (∀ x, G (t,x) = (spatiallyMollify n F.p (t,x)+
        divergence (spatialConvolution κ (A t)-Aδ t) x)+spatiallyMollify n W.p (t,x)) ∧
      (∀ x, f (t,x) = (spatiallyMollify n F.potential (t,x)+
        (spatialConvolution κ (B t)-Bδ t) x)+spatiallyMollify n W.potential (t,x))) →
    let J (Z : Variables ℝ) : Variables ℝ :=
      ⟨spatiallyMollify n Z.p,spatiallyMollify n Z.q,spatiallyMollify n Z.potential⟩
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      G (t,x) = (J F+E+J W).p (t,x) ∧
      gradient (fun y => f (t,y)) x = (J F+E+J W).q (t,x) ∧
      f (t,x) = (J F+E+J W).potential (t,x) := by
  intro κ p q A B Aδ Bδ hSource J
  filter_upwards [hSource,hLoc,hErr,hDifferentiable,
    hF.gradient_spatialConvolution_potential κ,hW.gradient_spatialConvolution_potential κ] with
    t hSrc hL hE hD hJF hJW
  let C (x : Space) := (physicalSpatialFluxError n c v U (t,x)).fst
  let D (x : Space) := (physicalSpatialFluxError n c v U (t,x)).snd
  have hSplit := physicalSpatialFluxError_eq_split n U t hL.1 hL.2
  have hp : ∀ x, G (t,x) = (J F).p (t,x)+divergence D x+(J W).p (t,x) := by
    intro x
    rw [show D = spatialConvolution κ (A t)-Aδ t from hSplit.2]
    exact hSrc.1 x
  have hΨ : (fun x => f (t,x)) =
      (fun x => (J F).potential (t,x))+C+(fun x => (J W).potential (t,x)) := by
    rw [show C = spatialConvolution κ (B t)-Bδ t from hSplit.1]
    exact funext hSrc.2
  let jF (x : Space) := (J F).potential (t,x)
  let jW (x : Space) := (J W).potential (t,x)
  have hFD : Differentiable ℝ jF := hD.1
  have hCD : Differentiable ℝ C := hD.2.2
  have hWD : Differentiable ℝ jW := hD.2.1
  have hGrad (x : Space) : gradient (fun y => f (t,y)) x =
      (J F).q (t,x)+gradient C x+(J W).q (t,x) := by
    calc
      _ = gradient (fun y => (jF+C) y+jW y) x :=
        congrArg (fun φ : Space → ℝ => gradient φ x) hΨ
      _ = gradient (jF+C) x+gradient jW x := gradient_sum (hFD.add hCD) hWD x
      _ = (gradient jF x+gradient C x)+gradient jW x :=
        congrArg (· + gradient jW x) (gradient_sum hFD hCD x)
      _ = _ := by
        rw [show gradient jF = fun y => (J F).q (t,y) from hJF,
          show gradient jW = fun y => (J W).q (t,y) from hJW]
  filter_upwards [hE] with x hx
  refine ⟨?_,?_,?_⟩
  · have he : E.p (t,x) = divergence D x := hx.1
    change G (t,x) = (J F).p (t,x)+E.p (t,x)+(J W).p (t,x)
    rw [hp x,he]
  · have he : E.q (t,x) = gradient C x := hx.2.1
    change gradient (fun y => f (t,y)) x = (J F).q (t,x)+E.q (t,x)+(J W).q (t,x)
    rw [hGrad x,he]
  · have he : E.potential (t,x) = C x := hx.2.2
    change f (t,x) = (J F).potential (t,x)+E.potential (t,x)+(J W).potential (t,x)
    rw [he]
    exact congrFun hΨ x


end ChaplyginBlowup.Acoustic
