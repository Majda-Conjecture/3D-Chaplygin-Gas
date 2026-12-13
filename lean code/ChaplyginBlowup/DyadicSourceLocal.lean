import ChaplyginBlowup.DyadicSourcePieces
import ChaplyginBlowup.AcousticEnergyControl

/-! A source of finite `LE*` norm is locally integrable in spacetime. Extension by zero in time preserves the weighted norm. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Dyadic
open Acoustic

variable {E : Type*} [NormedAddCommGroup E]

theorem sourceNorm_time_mono {τ σ : Measure ℝ} (h : τ ≤ σ) (u : SpaceTime → E) :
    sourceNorm τ u ≤ sourceNorm σ u := ENNReal.tsum_le_tsum fun _ => mul_le_mul_right
      (eLpNorm_mono_measure _ (Measure.restrict_mono Subset.rfl (Measure.prod_mono h (le_refl (volume : Measure Space))))) _

theorem sourceNorm_of_norm (τ : Measure ℝ) (u : SpaceTime → E) :
    sourceNorm τ (fun x => ‖u x‖) = sourceNorm τ u := by
  simp only [sourceNorm,shellL2,eLpNorm_norm]

theorem sourceNorm_time_indicator (I : Set ℝ) (hI : MeasurableSet I) (u : SpaceTime → E) :
    sourceNorm volume ((Prod.fst ⁻¹' I : Set SpaceTime).indicator u) = sourceNorm (volume.restrict I) u := by
  unfold sourceNorm
  apply tsum_congr
  intro j
  congr 1
  unfold shellL2
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hI.preimage measurable_fst),Measure.restrict_comm (hI.preimage measurable_fst)]
  have e : (Prod.fst ⁻¹' I : Set SpaceTime) = I ×ˢ univ := by ext; simp
  rw [e,← Measure.prod_restrict,Measure.restrict_univ]

theorem locallyIntegrable_of_sourceNorm {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume)
    (hu : sourceNorm volume u ≠ ⊤) : LocallyIntegrable u volume := by
  intro z
  let I := closedBall z.1 1
  let R := ‖z.2‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  let S := closedBall (0 : Space) R
  let τ := (volume : Measure ℝ).restrict I
  letI : IsFiniteMeasure τ := ⟨by change volume.restrict I univ < ⊤; rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let s : Set SpaceTime := Prod.snd ⁻¹' S
  have ms : MeasurableSet s := measurableSet_closedBall.preimage measurable_snd
  let p := s.indicator (fun _ => (1:ℝ))
  let V : Variables ℝ := ⟨p,0,0⟩
  have hsize : V.size = p := by
    funext w
    by_cases hw : w ∈ s <;> simp [Variables.size,localEnergySize,V,p,hw]
  have hV : localEnergy τ p < ⊤ := by
    rw [← hsize]
    apply localEnergy_finite_of_bounded_support τ V hR (show (0:ℝ) ≤ 1 by norm_num)
    · exact Eventually.of_forall fun t x => by by_cases e : (t,x) ∈ s <;> simp [V,p,e]
    · exact Eventually.of_forall fun t x hx => by
        have e : (t,x) ∉ s := fun h => (not_le_of_gt hx) (by simpa [s,S,mem_closedBall] using h)
        simp [V,p,e]
  have ht : τ.prod (volume : Measure Space) ≤ (volume : Measure SpaceTime) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hN : sourceNorm τ (fun w => ‖u w‖) < ⊤ := by
    rw [sourceNorm_of_norm]
    exact (sourceNorm_time_mono Measure.restrict_le_self u).trans_lt hu.lt_top
  have hp : AEStronglyMeasurable p (τ.prod volume) := aestronglyMeasurable_const.indicator ms
  have hpair := pairing_integrable τ hp (hm.mono_measure ht).norm hV hN
  have eqn : (fun w => inner ℝ (p w) ‖u w‖) = s.indicator (fun w => ‖u w‖) := by
    funext w
    by_cases hw : w ∈ s <;> simp [p,hw,Real.inner_apply]
  rw [eqn] at hpair
  have hi := (integrable_indicator_iff ms).mp hpair
  have e : (τ.prod (volume : Measure Space)).restrict s = (volume : Measure SpaceTime).restrict (I ×ˢ S) := by
    change ((volume.restrict I).prod volume).restrict s = (volume.prod volume).restrict (I ×ˢ S)
    have es : s = (univ : Set ℝ) ×ˢ S := by ext; simp [s]
    rw [es,← Measure.prod_restrict,Measure.restrict_univ,← Measure.prod_restrict]
  change Integrable (fun w => ‖u w‖) ((τ.prod volume).restrict s) at hi
  rw [e] at hi
  refine ⟨I ×ˢ S,prod_mem_nhds (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1)) ?_,
    (integrable_norm_iff hm.restrict).mp hi⟩
  apply closedBall_mem_nhds_of_mem
  simp [R,mem_ball]

end ChaplyginBlowup.Dyadic
