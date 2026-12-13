import ChaplyginBlowup.JacobiLabelOriginReflection

/-! Origin reflection preserves each of the four terms in the actual
Jacobi label form, and changes both source terms by the same reflection. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem labelPairing_eq_of_reflected {T : ℝ} {f g f' g' : ℝ → Space → Space}
    (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), f' t a = -f t (-a))
    (hg : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g' t a = -g t (-a)) :
    labelPairing T f' g' = labelPairing T f g := by
  apply integral_congr_ae
  filter_upwards [hf,hg] with t hft hgt
  let k (a : Space) := ⟪f t a,g t a⟫
  have hp : (fun a => ⟪f' t a,g' t a⟫) =ᵐ[volume] fun a => k (-a) := by
    filter_upwards [hft,hgt] with a ha hb
    rw [ha,hb,inner_neg_left,inner_neg_right,neg_neg]
  exact (integral_congr_ae hp).trans ((Measure.measurePreserving_neg (volume : Measure Space)).integral_comp
    (Homeomorph.neg Space).toMeasurableEquiv.measurableEmbedding k)

theorem massScaleLabelPath_originReflection_ae {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    (u : TimeL2 T SpatialL2) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      massScaleLabelPath X ρ (jacobiTimeReflection T u) t a = -massScaleLabelPath X ρ u t (-a) := by
  filter_upwards [hMass,jacobiTimeReflection_ae u] with t ht hu
  filter_upwards [hu] with a ha
  simp only [massScaleLabelPath,ha,ht,smul_neg]

private theorem applyLabelCoefficient_originReflection_ae {T : ℝ}
    {A : ℝ → Space → Space →L[ℝ] Space} {f g : ℝ → Space → Space}
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ a, A t (-a) = A t a)
    (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g t a = -f t (-a)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), A t a (g t a) = -(A t (-a) (f t (-a))) := by
  filter_upwards [hA,hf] with t hAt hft
  filter_upwards [hft] with a ha
  rw [ha,hAt,map_neg]

private theorem labelPairing_applyCoefficient_originReflection {T : ℝ}
    (A : ℝ → Space → Space →L[ℝ] Space) (u u' q q' : ℝ → Space → Space)
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ a, A t (-a) = A t a)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), u' t a = -u t (-a))
    (hq : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), q' t a = -q t (-a)) :
    labelPairing T (fun t a => A t a (u' t a)) q' = labelPairing T (fun t a => A t a (u t a)) q :=
  labelPairing_eq_of_reflected (T := T) (f := fun t a => A t a (u t a))
    (f' := fun t a => A t a (u' t a)) (g := q) (g' := q')
    (applyLabelCoefficient_originReflection_ae (T := T) (A := A) (f := u) (g := u') hA hu) hq

set_option maxHeartbeats 6000000 in
theorem jacobiLabelForm_originReflection {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    (hK : ∀ᵐ t ∂timeMeasure T, ∀ a,
      jacobiCurvature ρ v (flowLift X (t,-a)) = jacobiCurvature ρ v (flowLift X (t,a)))
    (hB : ∀ᵐ t ∂timeMeasure T, ∀ a, b (flowLift X (t,-a)) = b (flowLift X (t,a)))
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ a,
      velocityJacobian v (flowLift X (t,-a)) = velocityJacobian v (flowLift X (t,a)))
    (z w : Graph T SpatialL2) :
    jacobiLabelForm X v ρ b (jacobiGraphReflection T z) (jacobiGraphReflection T w) =
      jacobiLabelForm X v ρ b z w := by
  have hC : ∀ᵐ t ∂timeMeasure T, ∀ a,
      b (flowLift X (t,-a)) • velocityJacobian v (flowLift X (t,-a)) =
        b (flowLift X (t,a)) • velocityJacobian v (flowLift X (t,a)) := by
    filter_upwards [hA,hB] with t ha hb a
    rw [ha,hb]
  have hB' : ∀ᵐ t ∂timeMeasure T, ∀ a,
      b (flowLift X (t,-a)) • (1 : Space →L[ℝ] Space) =
        b (flowLift X (t,a)) • (1 : Space →L[ℝ] Space) :=
    hB.mono fun _ ht a => by rw [ht]
  let U := massScaleLabelPath X ρ z.fst
  let U' := massScaleLabelPath X ρ (jacobiTimeReflection T z.fst)
  let D := massScaleLabelPath X ρ z.snd
  let D' := massScaleLabelPath X ρ (jacobiTimeReflection T z.snd)
  let C := massScaleLabelPath X ρ w.fst
  let C' := massScaleLabelPath X ρ (jacobiTimeReflection T w.fst)
  let E := massScaleLabelPath X ρ w.snd
  let E' := massScaleLabelPath X ρ (jacobiTimeReflection T w.snd)
  have hzu := massScaleLabelPath_originReflection_ae hMass z.fst
  have hzd := massScaleLabelPath_originReflection_ae hMass z.snd
  have hwu := massScaleLabelPath_originReflection_ae hMass w.fst
  have hwd := massScaleLabelPath_originReflection_ae hMass w.snd
  have e₁ := labelPairing_eq_of_reflected (T := T) (f := D) (f' := D') (g := E) (g' := E') hzd hwd
  have e₂ := labelPairing_applyCoefficient_originReflection (T := T)
    (fun t a => jacobiCurvature ρ v (flowLift X (t,a))) U U' C C' hK hzu hwu
  have e₃ := labelPairing_applyCoefficient_originReflection (T := T)
    (fun t a => b (flowLift X (t,a)) • (1 : Space →L[ℝ] Space)) D D' C C' hB' hzd hwu
  have e₄ := labelPairing_applyCoefficient_originReflection (T := T)
    (fun t a => b (flowLift X (t,a)) • velocityJacobian v (flowLift X (t,a))) U U' C C' hC hzu hwu
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] at e₃ e₄
  have he := congrArg₂ (fun a b : ℝ => a-b)
    (congrArg₂ (fun a b : ℝ => a+b) (congrArg₂ (fun a b : ℝ => a-b) e₁ e₂) e₃) e₄
  exact he

set_option maxHeartbeats 6000000 in
theorem jacobiLabelSources_originReflection {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {G₀ G₁ G₀' G₁' : SpaceTime → Space}
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    (h₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      G₀' (flowLift X (t,a)) = -G₀ (flowLift X (t,-a)))
    (h₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      G₁' (flowLift X (t,a)) = -G₁ (flowLift X (t,-a)))
    (w : Graph T SpatialL2) :
    jacobiLabelSources X ρ G₀' G₁' (jacobiGraphReflection T w) = jacobiLabelSources X ρ G₀ G₁ w := by
  have hNormal {H H' : SpaceTime → Space} (hH : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      H' (flowLift X (t,a)) = -H (flowLift X (t,-a))) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        Real.sqrt (lagrangianMass X ρ (t,a)) • H' (flowLift X (t,a)) =
          -(Real.sqrt (lagrangianMass X ρ (t,-a)) • H (flowLift X (t,-a))) := by
    filter_upwards [hMass,hH] with t hm hHt
    filter_upwards [hHt] with a ha
    rw [ha,hm,smul_neg]
  let N (G : SpaceTime → Space) (t : ℝ) (a : Space) :=
    Real.sqrt (lagrangianMass X ρ (t,a)) • G (flowLift X (t,a))
  let C := massScaleLabelPath X ρ w.fst
  let C' := massScaleLabelPath X ρ (jacobiTimeReflection T w.fst)
  let E := massScaleLabelPath X ρ w.snd
  let E' := massScaleLabelPath X ρ (jacobiTimeReflection T w.snd)
  have e₀ := labelPairing_eq_of_reflected (T := T) (f := N G₀) (f' := N G₀') (g := C) (g' := C')
    (hNormal (H := G₀) (H' := G₀') h₀) (massScaleLabelPath_originReflection_ae hMass w.fst)
  have e₁ := labelPairing_eq_of_reflected (T := T) (f := N G₁) (f' := N G₁') (g := E) (g' := E')
    (hNormal (H := G₁) (H' := G₁') h₁) (massScaleLabelPath_originReflection_ae hMass w.snd)
  have he := congrArg₂ (fun a b : ℝ => -a+b) e₀ e₁
  exact he

end ChaplyginBlowup.Acoustic
