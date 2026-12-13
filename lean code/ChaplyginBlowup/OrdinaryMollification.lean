import ChaplyginBlowup.OrdinarySourceTruncation
import ChaplyginBlowup.AcousticMollification

/-! On a finite time interval spacetime convolution converges strongly to each ordinary source in L¹ₜL²ₓ. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem ordinary_mono_time (I : Set ℝ) (F : SpaceTime → E) : ordinaryNorm (volume.restrict I) F ≤ ordinaryNorm volume F :=
  setLIntegral_le_lintegral _ _

private theorem ordinary_sub_comm (τ : Measure ℝ) (u v : SpaceTime → E) : ordinaryNorm τ (u-v) = ordinaryNorm τ (v-u) :=
  lintegral_congr fun t => eLpNorm_sub_comm (fun x => u (t,x)) (fun x => v (t,x)) 2 volume

private theorem strong_ordinary_on (I : Set ℝ) [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    {u : SpaceTime → E} (hm : StronglyMeasurable u) (hf : ordinaryNorm volume u ≠ ⊤) :
    Tendsto (fun n => ordinaryNorm (volume.restrict I) (mollify (smoothingKernel n) u-u)) atTop (𝓝 0) := by
  let τ := (volume : Measure ℝ).restrict I
  let P m := timeTrunc m u
  let J n (v : SpaceTime → E) := mollify (smoothingKernel n) v
  have hτ : τ.prod (volume : Measure Space) ≤ (volume : Measure SpaceTime) := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hu := ordinary_locallyIntegrable hm.aestronglyMeasurable hf
  have hp (m : ℕ) : MemLp (P m) 2 volume := timeTrunc_memLp m hm hf
  have hJ (n : ℕ) {v : SpaceTime → E} (hv : LocallyIntegrable v volume) : AEStronglyMeasurable (J n v) volume :=
    (smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 hv).continuous.aestronglyMeasurable
  have small (m : ℕ) : Tendsto (fun n => ordinaryNorm τ (J n (P m)-P m)) atTop (𝓝 0) := by
    apply mixed_l1l2_vanish (Eventually.of_forall fun n => ((hJ n ((hp m).locallyIntegrable (by norm_num))).sub (hp m).1).mono_measure hτ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (mollify_l2_zero (hp m))
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun _ => eLpNorm_mono_measure _ hτ)
  have bnd (m n : ℕ) : ordinaryNorm τ (J n u-u) ≤ 2*ordinaryNorm volume (u-P m) + ordinaryNorm τ (J n (P m)-P m) := by
    have hp' := (hp m).locallyIntegrable (by norm_num)
    have hr := hu.sub hp'
    have e : J n u = J n (u-P m)+J n (P m) := by
      funext z
      change mollify (smoothingKernel n) u z =
        mollify (smoothingKernel n) (u - P m) z + mollify (smoothingKernel n) (P m) z
      have he := mollify_add (smoothingKernel_properties n).1.continuous (smoothingKernel_properties n).2.1 hr hp' z
      simpa only [Pi.sub_apply,sub_add_cancel] using he
    have decomp : J n u-u = (J n (u-P m)+(J n (P m)-P m))+(P m-u) := by rw [e]; abel
    rw [decomp]
    let a := J n (u-P m)
    let c := J n (P m)-P m
    have ma := (hJ n hr).mono_measure hτ
    have mc := ((hJ n hp').sub (hp m).1).mono_measure hτ
    have mr := ((hp m).1.sub hm.aestronglyMeasurable).mono_measure hτ
    have ha : ordinaryNorm τ a ≤ ordinaryNorm volume (u-P m) := (ordinary_mono_time I a).trans
      (mollify_ordinaryNorm_le n (hm.aestronglyMeasurable.sub (hp m).1))
    have hback : ordinaryNorm τ (P m-u) ≤ ordinaryNorm volume (u-P m) :=
      (ordinary_sub_comm τ _ _).le.trans (ordinary_mono_time I _)
    calc
      _ ≤ ordinaryNorm τ (a+c)+ordinaryNorm τ (P m-u) := ordinaryNorm_add_le (ma.add mc) mr
      _ ≤ (ordinaryNorm τ a+ordinaryNorm τ c)+ordinaryNorm τ (P m-u) := by gcongr; exact ordinaryNorm_add_le ma mc
      _ ≤ (ordinaryNorm volume (u-P m)+ordinaryNorm τ c)+ordinaryNorm volume (u-P m) := by gcongr
      _ = _ := by rw [two_mul]; ac_rfl
  have tail : Tendsto (fun m => 2*ordinaryNorm volume (u-P m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).tendsto 0).comp (timeTrunc_ordinary_zero hm hf)
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ a) ha).elim,?_⟩
  intro b hb
  obtain ⟨m,hb'⟩ := ((tendsto_order.mp tail).2 b hb).exists
  have hh : Tendsto (fun n => 2*ordinaryNorm volume (u-P m)+ordinaryNorm τ (J n (P m)-P m)) atTop
      (𝓝 (2*ordinaryNorm volume (u-P m))) := by simpa only [add_zero] using
        (tendsto_const_nhds (x := 2*ordinaryNorm volume (u-P m))).add (small m)
  exact ((tendsto_order.mp hh).2 b hb').mono (fun n hn => (bnd m n).trans_lt hn)

theorem mollify_ordinary_on (I : Set ℝ) [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume) (hf : ordinaryNorm volume u ≠ ⊤) :
    Tendsto (fun n => ordinaryNorm (volume.restrict I) (mollify (smoothingKernel n) u-u)) atTop (𝓝 0) := by
  let v := hm.mk u
  have he : u =ᵐ[volume] v := hm.ae_eq_mk
  have hv := strong_ordinary_on I hm.stronglyMeasurable_mk (by rwa [← ordinaryNorm_congr he])
  apply hv.congr
  intro n
  rw [mollify_congr_ae _ he]
  apply ordinaryNorm_congr
  have ht : (volume.restrict I).prod (volume : Measure Space) ≤ (volume : Measure SpaceTime) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  exact (EventuallyEq.rfl.sub ((he.filter_mono (ae_mono ht)).symm))

end ChaplyginBlowup.Acoustic
