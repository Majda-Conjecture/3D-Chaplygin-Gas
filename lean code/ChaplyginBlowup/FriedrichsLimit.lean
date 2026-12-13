import ChaplyginBlowup.FriedrichsBound
import ChaplyginBlowup.MollificationErrorLimit

/-! The Friedrichs commutator tends to zero as the mollification radius tends to zero for every L² input, without assuming that the input has a first derivative. -/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology ContDiff NNReal
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem mollify_sub {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    {u v : SpaceTime → E} (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) (z : SpaceTime) :
    mollify κ (u-v) z = mollify κ u z-mollify κ v z := by
  change (∫ w, κ (z-w) • (u w-v w)) = _
  simp only [smul_sub,integral_sub (mollify_integrable hκ hK hu z) (mollify_integrable hκ hK hv z)]
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
private theorem error_sub {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    (a : SpaceTime → E →L[ℝ] F) {u v : SpaceTime → E} (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (hau : LocallyIntegrable (fun w => a w (u w)) volume) (hav : LocallyIntegrable (fun w => a w (v w)) volume) :
    mollificationError κ a (u-v) = mollificationError κ a u - mollificationError κ a v := by
  funext z
  have he : (fun w => a w ((u-v) w)) = (fun w => a w (u w))-(fun w => a w (v w)) := by
    funext w
    simp only [Pi.sub_apply,map_sub]
  change mollify κ (fun w => a w ((u-v) w)) z-a z (mollify κ (u-v) z) =
    (mollify κ (fun w => a w (u w)) z-a z (mollify κ u z)) - (mollify κ (fun w => a w (v w)) z-a z (mollify κ v z))
  rw [he,mollify_sub hκ hK hau hav z,mollify_sub hκ hK hu hv z,map_sub]
  abel

omit [CompleteSpace E] [CompleteSpace F] in
private theorem error_C1 {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {a : SpaceTime → E →L[ℝ] F} (ha : ContDiff ℝ 1 a) {u : SpaceTime → E} (hu : LocallyIntegrable u volume)
    (hau : LocallyIntegrable (fun w => a w (u w)) volume) : ContDiff ℝ 1 (mollificationError κ a u) :=
  ((smooth_mollify hκ hK hau).of_le (by simp)).sub (ha.clm_apply ((smooth_mollify hκ hK hu).of_le (by simp)))

/-- For a bounded, globally Lipschitz C¹ coefficient, the actual derivative of
Jₙ(a u) − a Jₙ u tends to zero in L² for every u in L². -/
theorem friedrichs_l2_zero {a : SpaceTime → E →L[ℝ] F} (ha : ContDiff ℝ 1 a) {L : ℝ≥0}
    (hLip : LipschitzWith L a) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, ‖a z‖ ≤ M)
    {u : SpaceTime → E} (hu : MemLp u 2 volume) (d : SpaceTime) :
    Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (mollificationError (smoothingKernel n) a u) z d) 2 volume)
      atTop (𝓝 0) := by
  obtain ⟨g,hg,hg0⟩ := smooth_compact_l2_approx hu
  obtain ⟨K,_,hbound⟩ := friedrichs_l2_bound (E := E) (F := F)
  let P (n : ℕ) (f : SpaceTime → E) := fun z => fderiv ℝ (mollificationError (smoothingKernel n) a f) z d
  let B := ENNReal.ofReal (K*((L:ℝ)*‖d‖))
  have hlim : Tendsto (fun m => B*eLpNorm (u-g m) 2 volume) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul (show B ≠ ⊤ from ENNReal.ofReal_ne_top)).tendsto _).comp hg0
  have localP {f : SpaceTime → E} (hf : MemLp f 2 volume) : LocallyIntegrable (fun w => a w (f w)) volume :=
    (field_action_memLp ha.continuous hf hM hb).locallyIntegrable (by norm_num)
  have cP (n : ℕ) {f : SpaceTime → E} (hf : MemLp f 2 volume) : ContDiff ℝ 1 (mollificationError (smoothingKernel n) a f) :=
    error_C1 (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 ha (hf.locallyIntegrable (by norm_num)) (localP hf)
  have bnd (m n : ℕ) : eLpNorm (P n u) 2 volume ≤ B*eLpNorm (u-g m) 2 volume + eLpNorm (P n (g m)) 2 volume := by
    have gv : MemLp (g m) 2 volume := (hg m).1.continuous.memLp_of_hasCompactSupport (hg m).2
    have hv := hu.sub gv
    have dsub : P n u = P n (u-g m) + P n (g m) := by
      funext z
      have hsub := error_sub (smoothingKernel_properties n).1.continuous (smoothingKernel_properties n).2.1 a
        (hu.locallyIntegrable (by norm_num)) (gv.locallyIntegrable (by norm_num)) (localP hu) (localP gv)
      change _ = fderiv ℝ (mollificationError (smoothingKernel n) a (u-g m)) z d + _
      rw [hsub,fderiv_sub ((cP n hu).differentiable one_ne_zero z) ((cP n gv).differentiable one_ne_zero z),sub_apply]
      exact (sub_add_cancel _ _).symm
    have mD {f : SpaceTime → E} (hf : MemLp f 2 volume) : AEStronglyMeasurable (P n f) volume :=
      (((cP n hf).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    rw [dsub]
    exact (eLpNorm_add_le (mD hv) (mD gv) (by norm_num)).trans
      (add_le_add (hbound hLip (ha.differentiable one_ne_zero) hv (localP hv) n d) le_rfl)
  apply tendsto_order.2
  refine ⟨fun k hk => (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ k) hk).elim,?_⟩
  intro b hb₀
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hlim).2 b hb₀).exists
  have hG := fderiv_error_smooth_l2_zero ha hLip hM hb ((hg m).1.of_le (by simp)) (hg m).2 d
  have hR : Tendsto (fun n => B*eLpNorm (u-g m) 2 volume + eLpNorm (P n (g m)) 2 volume)
      atTop (𝓝 (B*eLpNorm (u-g m) 2 volume)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := B*eLpNorm (u-g m) 2 volume)).add hG
  filter_upwards [(tendsto_order.mp hR).2 b hm] with n hn
  exact (bnd m n).trans_lt hn

end ChaplyginBlowup.Acoustic
