import ChaplyginBlowup.JacobiSlabOperators
import ChaplyginBlowup.LagrangianWeakVelocityTrace
import ChaplyginBlowup.TimeJacobiVariational

/-! Direct pairings for the displacement problem with the physical coefficient fields. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The iterated real pairing on the actual time and label measures. -/
def labelPairing (T : ℝ) (f g : ℝ → Space → Space) : ℝ :=
  ∫ t, (∫ a, ⟪f t a,g t a⟫) ∂timeMeasure T

theorem labelPairing_eq_inner {T : ℝ} {u v : TimeL2 T SpatialL2} {f g : ℝ → Space → Space}
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), u t a = f t a)
    (hv : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), v t a = g t a) :
    labelPairing T f g = ⟪u,v⟫ := by
  rw [labelPairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with t htu htv
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [htu, htv] with a hau hav
  rw [hau, hav]

/-- The actual value of the multiplier used in each graph component. -/
def massScaleLabelPath {T : ℝ} (X : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (u : TimeL2 T SpatialL2) (t : ℝ) (a : Space) : Space :=
  (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ • u t a

/-- The test form of the Jacobi equation expressed on the mass-scaled
displacement graph and evaluated at the actual matrix coefficients. -/
def jacobiLabelForm {T : ℝ} (X v : SpaceTime → Space) (ρ b : SpaceTime → ℝ)
    (z w : Graph T SpatialL2) : ℝ :=
  let u := massScaleLabelPath X ρ z.fst
  let d := massScaleLabelPath X ρ z.snd
  let χ := massScaleLabelPath X ρ w.fst
  let c := massScaleLabelPath X ρ w.snd
  labelPairing T d c -
    labelPairing T (fun t a => jacobiCurvature ρ v (flowLift X (t, a)) (u t a)) χ +
    labelPairing T (fun t a => b (flowLift X (t, a)) • d t a) χ -
    labelPairing T (fun t a => b (flowLift X (t, a)) • velocityJacobian v (flowLift X (t, a)) (u t a)) χ

/-- The two actual physical sources after normalisation by square-root mass. -/
def jacobiLabelSources {T : ℝ} (X : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (G₀ G₁ : SpaceTime → Space) (w : Graph T SpatialL2) : ℝ :=
  let normalise (G : SpaceTime → Space) (t : ℝ) (a : Space) :=
    Real.sqrt (lagrangianMass X ρ (t, a)) • G (flowLift X (t, a))
  let ordinary := labelPairing T (normalise G₀) (massScaleLabelPath X ρ w.fst)
  (-ordinary) +
    labelPairing T (normalise G₁) (massScaleLabelPath X ρ w.snd)

set_option maxHeartbeats 900000 in
theorem jacobiLabelForm_eq {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (V : Submodule ℝ (Graph T SpatialL2)) (M K B C : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2)
    (hM : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      M u t a = massScaleLabelPath X ρ u t a)
    (hOp : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t, a)
      K u t a = jacobiCurvature ρ v y (u t a) ∧
      B u t a = b y • u t a ∧ C u t a = b y • velocityJacobian v y (u t a)) (z w : V) :
    jacobiLabelForm X v ρ b (z : Graph T SpatialL2) (w : Graph T SpatialL2) =
      jacobiForm V M K B C z w := by
  let x := (z : Graph T SpatialL2).fst
  let d := (z : Graph T SpatialL2).snd
  have hc : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t, a)
      K (M x) t a = jacobiCurvature ρ v y (massScaleLabelPath X ρ x t a) ∧
      C (M x) t a = b y • velocityJacobian v y (massScaleLabelPath X ρ x t a) := by
    filter_upwards [hM x, hOp (M x)] with t hm hop
    filter_upwards [hm, hop] with a hma hpa
    exact ⟨hpa.1.trans (congrArg (jacobiCurvature ρ v (flowLift X (t, a))) hma),
      hpa.2.2.trans (congrArg ((b (flowLift X (t, a))) • velocityJacobian v (flowLift X (t, a))) hma)⟩
  have hb : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      B (M d) t a = b (flowLift X (t, a)) • massScaleLabelPath X ρ d t a := by
    filter_upwards [hM d, hOp (M d)] with t hm hop
    filter_upwards [hm, hop] with a hma hpa
    exact hpa.2.1.trans (congrArg (b (flowLift X (t, a)) • ·) hma)
  have hK := hc.mono fun _ h => h.mono fun _ h' => h'.1
  have hC := hc.mono fun _ h => h.mono fun _ h' => h'.2
  rw [jacobiForm_apply]
  simp only [massDerivative_apply, massValue_apply]
  simp only [jacobiLabelForm, labelPairing_eq_inner (hM d) (hM (w : Graph T SpatialL2).snd),
    labelPairing_eq_inner hK (hM (w : Graph T SpatialL2).fst),
    labelPairing_eq_inner hb (hM (w : Graph T SpatialL2).fst),
    labelPairing_eq_inner hC (hM (w : Graph T SpatialL2).fst), x, d]

end ChaplyginBlowup.Acoustic
