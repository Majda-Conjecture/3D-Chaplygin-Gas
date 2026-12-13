import ChaplyginBlowup.FieldSourceNorm
import ChaplyginBlowup.Helmholtz
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Use ball averages to construct a jointly measurable spacetime representative of a measurable family of spatial L² classes. -/
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Dyadic
open Helmholtz
private abbrev ScalarField := Lp ℝ 2 (volume : Measure Space)

private def ballMean (r : ℝ) (F : ScalarField) (x : Space) : ℝ :=
  ⨍ y in closedBall x r, F y

private theorem ballMean_continuous_field (r : ℝ) (x : Space) :
    Continuous fun F : ScalarField => ballMean r F x := by
  have he (F : ScalarField) : ballMean r F x = (volume.real (closedBall x r))⁻¹ *
      ⟪indicatorConstLp (s := closedBall x r) 2 measurableSet_closedBall measure_closedBall_lt_top.ne (1:ℝ), F⟫ := by
    rw [ballMean,setAverage_eq,smul_eq_mul,L2.inner_indicatorConstLp_one]
  simp_rw [he]
  exact continuous_const.mul (continuous_const.inner continuous_id)

private theorem ballMean_measurable_center (r : ℝ) (F : ScalarField) :
    StronglyMeasurable (ballMean r F) := by
  let B := {p : Space × Space | dist p.2 p.1 ≤ r}
  have hm : MeasurableSet B := measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have hmeasure : Measurable (fun x : Space => volume.real (closedBall x r)) :=
    (measurable_measure_prodMk_left (ν := (volume : Measure Space)) hm).ennreal_toReal
  have hI := (((Lp.stronglyMeasurable F).comp_measurable measurable_snd).indicator hm).integral_prod_right'
    (ν := (volume : Measure Space))
  have he (x : Space) : (∫ y, B.indicator (fun p : Space × Space => F p.2) (x,y)) =
      ∫ y in closedBall x r, F y := by
    rw [← integral_indicator measurableSet_closedBall]
    rfl
  have hval : StronglyMeasurable (fun x : Space => ∫ y in closedBall x r, F y) := by
    change StronglyMeasurable (fun x : Space => ∫ y : Space, B.indicator (fun p : Space × Space => F p.2) (x,y)) at hI
    simpa only [he] using hI
  change StronglyMeasurable (fun x : Space => ⨍ y in closedBall x r, F y)
  simp only [setAverage_eq,smul_eq_mul]
  exact hmeasure.inv.stronglyMeasurable.mul hval

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

private theorem ballMean_time_measurable {X : Type*} [MeasurableSpace X]
    (G : X → ScalarField) (hG : StronglyMeasurable G) (r : ℝ) :
    StronglyMeasurable (fun p : X × Space => ballMean r (G p.1) p.2) := by
  borelize (↥ScalarField)
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let k (p : X × Space) : ScalarField × Space := (G p.1,p.2)
  have hk : Measurable k := (hG.measurable.comp measurable_fst).prodMk measurable_snd
  have hmean : StronglyMeasurable (Function.uncurry (ballMean r)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := ballMean r)
      (ballMean_continuous_field r) (ballMean_measurable_center r)
  change StronglyMeasurable ((Function.uncurry (ballMean r)) ∘ k)
  exact hmean.comp_measurable hk

set_option maxHeartbeats 1000000 in
/-- Every strongly measurable time-dependent spatial L² class has a jointly
measurable representative; values on the exceptional time set can be arbitrary. -/
theorem exists_scalar_representative {F : ι → ScalarField} (hF : AEStronglyMeasurable F τ) :
    ∃ U : ι × Space → ℝ, StronglyMeasurable U ∧ ∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] F t := by
  let G := hF.mk F
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => by
      change 0 < 1/((n:ℝ)+1)
      positivity⟩
  let f (n : ℕ) (p : ι × Space) := ballMean (r n) (G p.1) p.2
  have hf (n : ℕ) : StronglyMeasurable (f n) := ballMean_time_measurable G hF.stronglyMeasurable_mk (r n)
  refine ⟨fun p => limUnder atTop (fun n => f n p), StronglyMeasurable.limUnder hf, ?_⟩
  filter_upwards [hF.ae_eq_mk] with t h₁
  change F t = G t at h₁
  rw [h₁]
  have hd := IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure Space)
    ((Lp.memLp (G t)).locallyIntegrable (by norm_num)) 1
  filter_upwards [hd] with x hx
  apply Tendsto.limUnder_eq
  apply hx (fun _ : ℕ => x) r hr
  exact Eventually.of_forall fun n => by simp only [mem_closedBall,dist_self,one_mul]; dsimp [r]; positivity

theorem exists_vector_representative {F : ι → Fields volume} (hF : AEStronglyMeasurable F τ) :
    ∃ U : ι × Space → Space, StronglyMeasurable U ∧ ∀ᵐ t ∂τ, (fun x => U (t,x)) =ᵐ[volume] F t := by
  let P (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).compLpL 2 (volume : Measure Space)
  choose u hm hu using fun i : Fin 3 => exists_scalar_representative τ ((P i).continuous.comp_aestronglyMeasurable hF)
  refine ⟨fun p => ∑ i : Fin 3, u i p • axis i, Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
    (hm i).smul stronglyMeasurable_const), ?_⟩
  filter_upwards [ae_all_iff.mpr hu] with t ht
  have hall (i : Fin 3) : (fun x => u i (t,x)) =ᵐ[volume] fun x => F t x i :=
    (ht i).trans ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).coeFn_compLpL (F t))
  filter_upwards [ae_all_iff.mpr hall] with x hx
  simp only [hx]
  simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (F t x)

end ChaplyginBlowup.Dyadic
