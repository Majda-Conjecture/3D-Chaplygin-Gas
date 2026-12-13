import ChaplyginBlowup.OuterClosedParticleEvolution
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! Second-order reflection in a time face. Only three physical time slices
enter the exterior formula. Their coefficients preserve all mixed jets of
total order at most two, including at nonzero spatial positions. -/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def glueTime (a : ℝ) (p q : SpaceTime → E) (z : SpaceTime) : E :=
  if z.1 ≤ a then p z else q z

private theorem glueTime_hasFDerivAt {a : ℝ} {p q : SpaceTime → E}
    {dp dq : SpaceTime → SpaceTime →L[ℝ] E}
    (hp : ∀ z, HasFDerivAt p (dp z) z) (hq : ∀ z, HasFDerivAt q (dq z) z)
    (eq : ∀ z : SpaceTime, z.1 = a → p z = q z)
    (deq : ∀ z : SpaceTime, z.1 = a → dp z = dq z) (z : SpaceTime) :
    HasFDerivAt (glueTime a p q) (glueTime a dp dq z) z := by
  rcases lt_trichotomy z.1 a with h | h | h
  · rw [glueTime,if_pos h.le]
    apply (hp z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with y hy
    exact if_pos (show y.1 ≤ a from le_of_lt hy)
  · let S : Set SpaceTime := {y | y.1 ≤ a}
    let U : Set SpaceTime := {y | a ≤ y.1}
    have left : EqOn (glueTime a p q) p S := fun _ hy => if_pos hy
    have right : EqOn (glueTime a p q) q U := by
      intro y hy
      by_cases h' : y.1 ≤ a
      · exact (if_pos h').trans (eq y (le_antisymm h' hy))
      · exact if_neg h'
    have union : S ∪ U = univ := eq_univ_of_forall fun y => le_total y.1 a
    have l := (hp z).hasFDerivWithinAt.congr' left (show z ∈ S from h.le)
    have r := (hq z).hasFDerivWithinAt.congr' right (show z ∈ U from h.ge)
    rw [← deq z h] at r
    simpa only [glueTime,if_pos h.le,union,hasFDerivWithinAt_univ] using l.union r
  · rw [glueTime,if_neg (not_le.mpr h)]
    apply (hq z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with y hy
    exact if_neg (not_le.mpr (show a < y.1 from hy))

private def timeScale (k : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
  (k • fst ℝ ℝ Space).prod (snd ℝ ℝ Space)

private def sampleTime (a k : ℝ) (z : SpaceTime) : SpaceTime :=
  timeScale k z + ((1-k)*a,0)

private theorem sampleTime_deriv (a k : ℝ) (z : SpaceTime) :
    HasFDerivAt (sampleTime a k) (timeScale k) z :=
  (timeScale k).hasFDerivAt.add_const _

private theorem sampleTime_face {a : ℝ} (k : ℝ) {z : SpaceTime} (h : z.1 = a) :
    sampleTime a k z = z := by
  apply Prod.ext
  · change k*z.1+(1-k)*a = z.1
    rw [h]; ring
  · exact add_zero _

private def reflectedSide (a : ℝ) (f : SpaceTime → E) (z : SpaceTime) : E :=
  (3:ℝ) • f (sampleTime a 0 z) - (3:ℝ) • f (sampleTime a (-1) z) + f (sampleTime a (-2) z)

private def firstSample (a k : ℝ) (df : SpaceTime → SpaceTime →L[ℝ] E) (z : SpaceTime) :=
  (df (sampleTime a k z)).comp (timeScale k)

private def secondSample (a k : ℝ)
    (ddf : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] E) (z : SpaceTime) :=
  (((compL ℝ SpaceTime SpaceTime E).flip (timeScale k)).comp
    (ddf (sampleTime a k z))).comp (timeScale k)

private theorem firstSample_deriv (a k : ℝ) {f : SpaceTime → E} {df : SpaceTime → SpaceTime →L[ℝ] E}
    (d : ∀ z, HasFDerivAt f (df z) z) (z : SpaceTime) :
    HasFDerivAt (fun y => f (sampleTime a k y)) (firstSample a k df z) z :=
  (d _).comp z (sampleTime_deriv a k z)

private theorem secondSample_deriv (a k : ℝ) {df : SpaceTime → SpaceTime →L[ℝ] E}
    {ddf : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] E} (d : ∀ z, HasFDerivAt df (ddf z) z)
    (z : SpaceTime) : HasFDerivAt (firstSample a k df) (secondSample a k ddf z) z :=
  (((compL ℝ SpaceTime SpaceTime E).flip (timeScale k)).hasFDerivAt.comp _ (d _)).comp z
    (sampleTime_deriv a k z)

private def jetCombination {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ → SpaceTime → F) (z : SpaceTime) :=
  (3:ℝ) • s 0 z - (3:ℝ) • s (-1) z + s (-2) z

private theorem first_moment {a : ℝ} (df : SpaceTime → SpaceTime →L[ℝ] E)
    (z : SpaceTime) (hz : z.1 = a) : jetCombination (fun k => firstSample a k df) z = df z := by
  apply ContinuousLinearMap.ext
  intro w
  let u : SpaceTime := (w.1,0)
  let v : SpaceTime := (0,w.2)
  have split : w = u+v := by ext1 <;> simp [u,v]
  have sc (k : ℝ) : timeScale k w = k • u+v := by ext1 <;> simp [timeScale,u,v]
  simp only [jetCombination,firstSample,sampleTime_face _ hz,add_apply,sub_apply,smul_apply,
    comp_apply,sc,map_add,map_smul]
  rw [split,map_add]
  module

private theorem second_moment {a : ℝ} (ddf : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] E)
    (z : SpaceTime) (hz : z.1 = a) : jetCombination (fun k => secondSample a k ddf) z = ddf z := by
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro y
  let u (h : SpaceTime) : SpaceTime := (h.1,0)
  let v (h : SpaceTime) : SpaceTime := (0,h.2)
  have split (h : SpaceTime) : h = u h+v h := by ext1 <;> simp [u,v]
  have sc (k : ℝ) (h : SpaceTime) : timeScale k h = k • u h+v h := by ext1 <;> simp [timeScale,u,v]
  have rhs : ddf z w y = (ddf z (u w)+ddf z (v w)) (u y+v y) := by
    conv_lhs => rw [split w, map_add, split y]
  rw [rhs]
  simp only [jetCombination,secondSample,sampleTime_face _ hz,add_apply,sub_apply,smul_apply,
    comp_apply,flip_apply,compL_apply,sc,map_add,map_smul]
  module

/-- Reflect the positive side of the time face to its left. -/
def reflectTimeLower (a : ℝ) (f : SpaceTime → E) := glueTime a (reflectedSide a f) f

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 3000000 in
theorem contDiffTwo_reflectTimeLower (a : ℝ) {f : SpaceTime → E} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (reflectTimeLower a f) := by
  obtain ⟨df,sdf,df_at⟩ := (contDiff_succ_iff_hasFDerivAt (n := 1)).mp hf
  obtain ⟨ddf,cddf,ddf_at⟩ := contDiff_one_iff_hasFDerivAt.mp sdf
  let p := jetCombination (fun k => firstSample a k df)
  let q := jetCombination (fun k => secondSample a k ddf)
  have p_at (z : SpaceTime) : HasFDerivAt (reflectedSide a f) (p z) z :=
    (((firstSample_deriv a 0 df_at z).const_smul (3:ℝ)).sub
      ((firstSample_deriv a (-1) df_at z).const_smul (3:ℝ))).add (firstSample_deriv a (-2) df_at z)
  have q_at (z : SpaceTime) : HasFDerivAt p (q z) z :=
    (((secondSample_deriv a 0 ddf_at z).const_smul (3:ℝ)).sub
      ((secondSample_deriv a (-1) ddf_at z).const_smul (3:ℝ))).add (secondSample_deriv a (-2) ddf_at z)
  have cq (k : ℝ) : Continuous (secondSample a k ddf) :=
    (continuous_const.clm_comp (cddf.comp ((timeScale k).continuous.add continuous_const))).clm_comp
      continuous_const
  have csum : Continuous q :=
    (((cq 0).const_smul (3:ℝ)).sub ((cq (-1)).const_smul (3:ℝ))).add (cq (-2))
  apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨glueTime a p df,contDiff_one_iff_hasFDerivAt.mpr ⟨glueTime a q ddf,?_,?_⟩,?_⟩
  · exact csum.if_le cddf continuous_fst continuous_const (second_moment ddf)
  · exact glueTime_hasFDerivAt q_at ddf_at (first_moment df) (second_moment ddf)
  · apply glueTime_hasFDerivAt p_at df_at _ (first_moment df)
    intro z hz
    simp only [reflectedSide,sampleTime_face _ hz,sub_self,zero_add]

/-- Clamp only at the outer edge of the reflection collar. -/
def reflectionTime {T : ℝ} (hT : 0 < T) (t : ℝ) : ℝ :=
  projIcc (-(T/4)) (T+T/4) (by linarith) t

/-- The exterior combination reads exclusively from the original closed slab. -/
def closedTimeReflection {T : ℝ} (hT : 0 < T) (f : SpaceTime → E) (z : SpaceTime) : E :=
  let s := reflectionTime hT z.1
  let a : ℝ := projIcc 0 T hT.le s
  (3:ℝ) • f (a,z.2) - (3:ℝ) • f (2*a-s,z.2) + f (3*a-2*s,z.2)

theorem reflectionTime_mem {T : ℝ} (hT : 0 < T) (t : ℝ) :
    reflectionTime hT t ∈ Icc (-(T/4)) (T+T/4) := (projIcc _ _ _ t).property

theorem reflectionTime_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (-(T/4)) (T+T/4)) :
    reflectionTime hT t = t := congrArg Subtype.val (projIcc_of_mem _ ht)

theorem closedTimeReflection_eqOn {T : ℝ} (hT : 0 < T) (f : SpaceTime → E) :
    EqOn (closedTimeReflection hT f) f (Icc 0 T ×ˢ univ) := by
  intro z hz
  have h := hz.1
  simp only [closedTimeReflection,reflectionTime_of_mem hT (show z.1 ∈ Icc (-(T/4)) (T+T/4) from
    ⟨by linarith [h.1],by linarith [h.2]⟩),projIcc_of_mem hT.le h,
    show 2*z.1-z.1=z.1 by ring,show 3*z.1-2*z.1=z.1 by ring,sub_self,zero_add]

theorem reflection_nodes_mem {T : ℝ} (hT : 0 < T) (t : ℝ) :
    let s := reflectionTime hT t
    let a : ℝ := projIcc 0 T hT.le s
    a ∈ Icc 0 T ∧ 2*a-s ∈ Icc 0 T ∧ 3*a-2*s ∈ Icc 0 T := by
  intro s a
  have lim := reflectionTime_mem hT t
  change s ∈ Icc (-(T/4)) (T+T/4) at lim
  refine ⟨(projIcc 0 T hT.le s).property,?_⟩
  rcases le_or_gt s 0 with l | l
  · have ha : a = 0 := congrArg Subtype.val (projIcc_of_le_left hT.le l)
    rw [ha]; constructor <;> constructor <;> linarith only [lim.1,l,hT]
  rcases le_or_gt T s with u | u
  · have ha : a = T := congrArg Subtype.val (projIcc_of_right_le hT.le u)
    rw [ha]; constructor <;> constructor <;> linarith only [lim.2,u,hT]
  have ha : a = s := congrArg Subtype.val (projIcc_of_mem hT.le ⟨l.le,u.le⟩)
  rw [ha]; constructor <;> constructor <;> linarith only [l,u]

theorem closedTimeReflection_congr {T : ℝ} (hT : 0 < T) {f g : SpaceTime → E}
    (h : EqOn f g (Icc 0 T ×ˢ univ)) : closedTimeReflection hT f = closedTimeReflection hT g := by
  funext z
  obtain ⟨a,b,c⟩ := reflection_nodes_mem hT z.1
  simp only [closedTimeReflection,h (show (_,z.2) ∈ Icc 0 T ×ˢ univ from ⟨a,mem_univ _⟩),
    h (show (_,z.2) ∈ Icc 0 T ×ˢ univ from ⟨b,mem_univ _⟩),
    h (show (_,z.2) ∈ Icc 0 T ×ˢ univ from ⟨c,mem_univ _⟩)]

private theorem reflectTimeLower_formula (a : ℝ) (f : SpaceTime → E) (z : SpaceTime) :
    reflectTimeLower a f z = if z.1 ≤ a then
      (3:ℝ) • f (a,z.2) - (3:ℝ) • f (2*a-z.1,z.2) + f (3*a-2*z.1,z.2) else f z := by
  have samp (k : ℝ) : sampleTime a k z = (k*z.1+(1-k)*a,z.2) := Prod.ext rfl (add_zero _)
  simp only [reflectTimeLower,glueTime,reflectedSide,samp]
  ring_nf

private def reverseTime (z : SpaceTime) : SpaceTime := (-z.1,z.2)

private theorem reverseTime_smooth : ContDiff ℝ 2 reverseTime := contDiff_fst.neg.prodMk contDiff_snd

theorem contDiffOn_closedTimeReflection_of_extension {T : ℝ} (hT : 0 < T)
    {g : SpaceTime → E} (hg : ContDiff ℝ 2 g) : ContDiffOn ℝ 2 (closedTimeReflection hT g)
      (Ioo (-(T/4)) (T+T/4) ×ˢ univ) := by
  let L := Ioo (-(T/4)) T ×ˢ (univ : Set Space)
  let R := Ioo (0:ℝ) (T+T/4) ×ˢ (univ : Set Space)
  have left : ContDiffOn ℝ 2 (closedTimeReflection hT g) L := by
    apply (contDiffTwo_reflectTimeLower 0 hg).contDiffOn.congr
    intro z hz
    rw [reflectTimeLower_formula]
    have ht := hz.1
    by_cases h : z.1 ≤ 0
    · simp only [closedTimeReflection,reflectionTime_of_mem hT (show z.1 ∈ Icc (-(T/4)) (T+T/4) from
        ⟨ht.1.le,by linarith [ht.2]⟩),projIcc_of_le_left hT.le h,if_pos h]
    · exact (closedTimeReflection_eqOn hT g (show z ∈ Icc 0 T ×ˢ univ from
        ⟨⟨(lt_of_not_ge h).le,ht.2.le⟩,mem_univ _⟩)).trans (if_neg h).symm
  have right : ContDiffOn ℝ 2 (closedTimeReflection hT g) R := by
    apply ((contDiffTwo_reflectTimeLower (-T) (hg.comp reverseTime_smooth)).comp reverseTime_smooth).contDiffOn.congr
    intro z hz
    change _ = reflectTimeLower (-T) (g ∘ reverseTime) (reverseTime z)
    rw [reflectTimeLower_formula]
    have ht := hz.1
    by_cases h : T ≤ z.1
    · have h' : -z.1 ≤ -T := neg_le_neg h
      simp only [closedTimeReflection,reflectionTime_of_mem hT (show z.1 ∈ Icc (-(T/4)) (T+T/4) from
        ⟨by linarith [ht.1],ht.2.le⟩),projIcc_of_right_le hT.le h,if_pos h',
        Function.comp_apply,reverseTime,neg_neg]
      ring_nf
    · have h' : ¬(reverseTime z).1 ≤ -T := not_le.mpr (neg_lt_neg (lt_of_not_ge h))
      rw [if_neg h']
      simpa only [Function.comp_apply,reverseTime,neg_neg,Prod.mk.eta] using
        closedTimeReflection_eqOn hT g (show z ∈ Icc 0 T ×ˢ univ from ⟨⟨ht.1.le,(lt_of_not_ge h).le⟩,mem_univ _⟩)
  refine (left.union_of_isOpen right (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioo.prod isOpen_univ)).mono ?_
  intro z hz
  by_cases h : z.1 < T
  · exact Or.inl ⟨⟨hz.1.1,h⟩,mem_univ _⟩
  · exact Or.inr ⟨⟨hT.trans_le (le_of_not_gt h),hz.1.2⟩,mem_univ _⟩

end ChaplyginBlowup.Acoustic
