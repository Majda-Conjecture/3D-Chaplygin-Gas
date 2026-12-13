import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.AcousticPhysicalTestPath
import ChaplyginBlowup.AcousticTimeTestGraph

/-! A smooth compact physical test gives the zero-endpoint complex
time graph used in the material pairing. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

local notation "L²c" => HilbertSpatialL2 ℂ

/-- Turn a differentiable path with zero endpoints into a time graph. The
two Bochner representatives are kept separate from the spatial evaluation. -/
private theorem compactTestTimeGraph_of_path {T : ℝ} (hT : 0 < T)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u du : ℝ → H} (hu : ∀ t, HasDerivAt u (du t) t) (hdu : Continuous du)
    (h₀ : u 0 = 0) (h₁ : u T = 0) :
    ∃ W : H1 (E := H) T,
      trace hT W (leftEndpoint hT.le) = 0 ∧ trace hT W (rightEndpoint hT.le) = 0 ∧
      ((W : Graph T H).fst : ℝ → H) =ᵐ[timeMeasure T] u ∧
      ((W : Graph T H).snd : ℝ → H) =ᵐ[timeMeasure T] du := by
  have hc : ContinuousOn u (Icc 0 T) := fun t _ => (hu t).continuousAt.continuousWithinAt
  have hGraph := exists_timeTestGraph hT hc hdu.continuousOn (fun t _ => hu t)
  rcases hGraph with ⟨W,hW,hWD,hWt⟩
  refine ⟨W,(hWt _).trans h₀,(hWt _).trans h₁,?_,?_⟩
  · rw [hW]
    exact continuousTimeL2_ae hc
  · rw [hWD]
    exact continuousTimeL2_ae hdu.continuousOn

private theorem compactPhysicalTestPath_zero {φ : SpaceTime → ℂ} {t T : ℝ}
    {U : L²c} (hU : (U : Space → ℂ) =ᵐ[volume] fun x => φ (t,x))
    (hS : tsupport φ ⊆ Prod.fst ⁻¹' Ioo 0 T) (ht : t ∉ Ioo 0 T) : U = 0 := by
  apply Lp.ext
  filter_upwards [hU,Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx h0
  rw [hx,h0,Pi.zero_apply]
  exact Function.notMem_support.mp (fun h => ht (hS (subset_tsupport _ h)))

private theorem compactPhysicalTestPath_ae {T : ℝ} {u v : ℝ → L²c} {f : SpaceTime → ℂ}
    (hu : ∀ t, (u t : Space → ℂ) =ᵐ[volume] fun x => f (t,x))
    (hv : v =ᵐ[timeMeasure T] u) :
    ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume] (v t : Space → ℂ) :=
  hv.mono fun t ht => by
    rw [ht]
    exact (hu t).symm

set_option maxHeartbeats 9000000 in
theorem exists_compactPhysicalTestGraph {T : ℝ} (hT : 0 < T) {φ : SpaceTime → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ Prod.fst ⁻¹' Ioo 0 T) :
    ∃ W : H1 (E := L²c) T,
      trace hT W (leftEndpoint hT.le) = 0 ∧ trace hT W (rightEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => φ (t,x)) =ᵐ[volume] (W : Graph T L²c).fst t) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => directional (1,0) φ (t,x)) =ᵐ[volume]
        (W : Graph T L²c).snd t) := by
  have hPath := ChaplyginBlowup.exists_physicalTestPath (E := ℂ) hφ hK
  rcases hPath with ⟨u,du,_,huD,hdu,_,_,hRep⟩
  have h₀ := compactPhysicalTestPath_zero ((hRep 0).1) hS (fun h => lt_irrefl _ h.1)
  have h₁ := compactPhysicalTestPath_zero ((hRep T).1) hS (fun h => lt_irrefl _ h.2)
  have hGraph := compactTestTimeGraph_of_path hT huD hdu h₀ h₁
  rcases hGraph with ⟨W,hleft,hright,hU,hD⟩
  refine ⟨W,hleft,hright,compactPhysicalTestPath_ae (fun t => (hRep t).1) hU,?_⟩
  exact compactPhysicalTestPath_ae (f := directional (1,0) φ) (fun t => (hRep t).2.1) hD

end ChaplyginBlowup.TimeSobolev
