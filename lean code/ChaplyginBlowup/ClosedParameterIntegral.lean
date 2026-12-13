import ChaplyginBlowup.ProfileAngularSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact

/-!
The compact angular integrals extend to a closed time slab by using
within derivatives. The parameter-derivative construction follows
OpenAI, NavierStokesAndEuler, Euler/AnglePrimitiveSpatialRegularity.lean,
revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt.
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval Topology

namespace ChaplyginBlowup.Angle

universe u

variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ X] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuousOn_angleSlice {S : Set X} {F : X × ℝ → E}
    (hF : ContinuousOn F (S ×ˢ (univ : Set ℝ))) {x : X} (hx : x ∈ S) :
    Continuous (fun θ : ℝ => F (x,θ)) :=
  continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun θ _ => ⟨hx,mem_univ θ⟩))

omit [NormedSpace ℝ X] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuous_anglePaths {S : Set X} {a b : ℝ} {F : X × ℝ → E}
    (hF : ContinuousOn F (S ×ˢ (univ : Set ℝ))) :
    Continuous (fun x : S => (⟨fun t : Icc a b => F (x,t),
      (continuousOn_angleSlice hF x.property).comp continuous_subtype_val⟩ :
      C(Icc a b,E))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuousOn_univ.mp
  exact hF.comp (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousOn
    (fun z _ => ⟨z.1.property,mem_univ _⟩)

omit [NormedSpace ℝ X] [CompleteSpace E] in
theorem intervalIntegral_continuousOn_product {S : Set X} (hS : IsClosed S)
    [ProperSpace X] {a b : ℝ} (hab : a ≤ b) {F : X × ℝ → E}
    (hF : ContinuousOn F (S ×ˢ (univ : Set ℝ))) :
    ContinuousOn (fun x => ∫ t in a..b, F (x,t)) S := by
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : S => ∫ t in a..b, F (x,t))
  have hG : Continuous (fun z : S × ℝ => F (z.1,z.2)) := continuousOn_univ.mp
    (hF.comp (continuous_fst.subtype_val.prodMk continuous_snd).continuousOn
      (fun z _ => ⟨z.1.property,mem_univ _⟩))
  have h := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun (x : S) (t : ℝ) => F (x,t)) hG
    (isCompact_Icc : IsCompact (Icc a b))
  simpa only [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc] using h

private def angleParameterDerivative (S : Set X) (F : X × ℝ → E) (z : X × ℝ) : X →L[ℝ] E :=
  (fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) z).comp (inl ℝ X ℝ)

set_option maxHeartbeats 9000000 in
private theorem intervalIntegral_hasFDerivWithinAt_product {S : Set X}
    (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {a b : ℝ} (hab : a ≤ b) {F : X × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) {x : X} (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∫ t in a..b, F (y,t))
      (∫ t in a..b, angleParameterDerivative S F (x,t)) S x := by
  classical
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let A := angleParameterDerivative S F
  have hA : ContDiffOn ℝ ∞ A (S ×ˢ (univ : Set ℝ)) :=
    (hF.fderivWithin (hU.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const
  let D (y : S) : C(Icc a b, X →L[ℝ] E) :=
    ⟨fun t => A (y,t), (continuousOn_angleSlice hA.continuousOn y.property).comp
      continuous_subtype_val⟩
  have hD : Continuous D := continuous_anglePaths hA.continuousOn
  let P (y : X) := if hy : y ∈ S then D ⟨y,hy⟩ else D ⟨x,hx⟩
  have hD' : ContinuousWithinAt P S x := by
    apply (continuousWithinAt_iff_continuousAt_domRestrict _ hx).2
    have he : S.domRestrict P = D := by
      funext y
      simp only [Set.domRestrict,P,dif_pos y.property]
    rw [he]
    exact hD.continuousAt
  have hSub : ContinuousWithinAt (fun y : X => P y-P x) S x :=
    hD'.sub continuousWithinAt_const
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let γ := ε/(1+(b-a))
  have hL : 0 ≤ b-a := sub_nonneg.mpr hab
  have hDen : 0 < 1+(b-a) := by positivity
  have hγ : 0 < γ := div_pos hε hDen
  have hKeep : MapsTo (P x-P x) (univ : Set (Icc a b))
      (Metric.ball (0 : X →L[ℝ] E) γ) := by
    intro t _
    simp only [sub_self,ContinuousMap.zero_apply,Metric.mem_ball,dist_self, hγ]
  have hW := (ContinuousMap.tendsto_nhds_compactOpen.mp hSub)
    univ isCompact_univ _ Metric.isOpen_ball hKeep
  have hGate : {y | ∀ t : Icc a b, ‖P y t-P x t‖ < γ} ∈ 𝓝[S] x := by
    filter_upwards [hW] with y hy t
    simpa only [Metric.mem_ball,ContinuousMap.sub_apply,dist_zero_right] using hy (mem_univ t)
  obtain ⟨δ,hδ,hClose⟩ := Metric.mem_nhdsWithin_iff.mp hGate
  have hb : Metric.ball x δ ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)
  filter_upwards [self_mem_nhdsWithin,hb] with y hy hyδ
  have hBound (z : X) (hz : z ∈ S ∩ Metric.ball x δ) {t : ℝ} (ht : t ∈ Icc a b) :
      ‖A (z,t)-A (x,t)‖ ≤ γ := by
    have h := (hClose ⟨hz.2,hz.1⟩) ⟨t,ht⟩
    simp only [P,dif_pos hz.1,dif_pos hx] at h
    exact h.le
  have hSliceDer (t : ℝ) (z : X) (hz : z ∈ S ∩ Metric.ball x δ) :
      HasFDerivWithinAt (fun w : X => F (w,t)) (A (z,t)) (S ∩ Metric.ball x δ) z := by
    have hin : HasFDerivAt (fun w : X => (w,t)) (inl ℝ X ℝ) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
    have hm : MapsTo (fun w : X => (w,t)) (S ∩ Metric.ball x δ) (S ×ˢ (univ : Set ℝ)) :=
      fun _ hw => ⟨hw.1,mem_univ t⟩
    have hd := (hF.differentiableOn (by simp) (z,t) ⟨hz.1,mem_univ t⟩).hasFDerivWithinAt
    exact hd.comp z hin.hasFDerivWithinAt hm
  let g (t : ℝ) := F (y,t)-F (x,t)-A (x,t) (y-x)
  have hg (t : ℝ) (ht : t ∈ Ι a b) : ‖g t‖ ≤ γ*‖y-x‖ := by
    rw [uIoc_of_le hab] at ht
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (hSliceDer t)
      (fun z hz => hBound z hz ⟨ht.1.le,ht.2⟩) (hS.inter (convex_ball x δ))
      ⟨hx,Metric.mem_ball_self hδ⟩ ⟨hy,hyδ⟩
  have hyc := continuousOn_angleSlice hF.continuousOn hy
  have hxc := continuousOn_angleSlice hF.continuousOn hx
  have hAc := continuousOn_angleSlice hA.continuousOn hx
  let L : (X →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (y-x)
  have hEval : (∫ t in a..b, L (A (x,t))) = L (∫ t in a..b, A (x,t)) :=
    L.intervalIntegral_comp_comm (hAc.intervalIntegrable a b)
  have hAL : Continuous (fun t : ℝ => L (A (x,t))) := L.continuous.comp hAc
  have htEq : (∫ t in a..b, F (y,t))-(∫ t in a..b, F (x,t))-
      (∫ t in a..b, A (x,t)) (y-x) = ∫ t in a..b, g t := by
    rw [← intervalIntegral.integral_sub (hyc.intervalIntegrable a b) (hxc.intervalIntegrable a b)]
    change _ - L (∫ t in a..b, A (x,t)) = _
    rw [← hEval]
    exact (intervalIntegral.integral_sub ((hyc.sub hxc).intervalIntegrable a b)
      (hAL.intervalIntegrable a b)).symm
  change ‖(∫ t in a..b, F (y,t))-(∫ t in a..b, F (x,t))-
    (∫ t in a..b, A (x,t)) (y-x)‖ ≤ ε*‖y-x‖
  rw [htEq]
  calc
    _ ≤ (γ*‖y-x‖)*|b-a| := intervalIntegral.norm_integral_le_of_norm_le_const hg
    _ = (γ*(b-a))*‖y-x‖ := by rw [abs_of_nonneg hL]; ring
    _ ≤ ε*‖y-x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [γ]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hDen).2
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le

set_option maxHeartbeats 9000000 in
theorem intervalIntegral_contDiffOn_product [ProperSpace X] {S : Set X}
    (hS : IsClosed S) (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {a b : ℝ} (hab : a ≤ b) {F : X × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, F (x,t)) S := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing E with
  | zero => exact contDiffOn_zero.mpr (intervalIntegral_continuousOn_product hS hab hF.continuousOn)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    refine ⟨by simp,fun x => ∫ t in a..b, angleParameterDerivative S F (x,t),?_,?_⟩
    · have hD : ContDiffOn ℝ ∞ (angleParameterDerivative S F) (S ×ˢ (univ : Set ℝ)) :=
        (hF.fderivWithin (hU.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp
          (contDiffOn_const (c := inl ℝ X ℝ))
      exact ih hD
    · exact fun x hx => intervalIntegral_hasFDerivWithinAt_product hC hU hab hF hx

theorem normalizedPrimitive_contDiffOn_product [ProperSpace X] {S : Set X}
    (hS : IsClosed S) (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {p : ℝ}
    (hp : 0 ≤ p) {F : X × ℝ → E} (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun w : X × ℝ => normalizedPrimitive p (fun θ => F (w.1,θ)) w.2)
      (S ×ˢ (univ : Set ℝ)) := by
  let U := S ×ˢ (univ : Set ℝ)
  let R (w : X × ℝ) := ∫ t in (0:ℝ)..w.2, F (w.1,t)
  let G (w : (X × ℝ) × ℝ) := F (w.1.1,w.1.2*w.2)
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ (univ : Set ℝ)) :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffOn
      (fun _ hw => ⟨hw.1.1,mem_univ _⟩)
  have hI := intervalIntegral_contDiffOn_product (hS.prod isClosed_univ) (hC.prod convex_univ)
    (hU.prod uniqueDiffOn_univ) zero_le_one hG
  have hR : ContDiffOn ℝ ∞ R U := (contDiffOn_snd.smul hI).congr (by
    intro w _
    change (∫ t in 0..w.2, F (w.1,t)) = w.2 • ∫ t in (0:ℝ)..1, F (w.1,w.2*t)
    simpa only [mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => F (w.1,t)) w.2).symm)
  have hM : ContDiffOn ℝ ∞ (fun x => averageOf p (fun θ => R (x,θ))) S :=
    (intervalIntegral_contDiffOn_product hS hC hU hp hR).const_smul _
  exact hR.sub (hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1))

set_option maxHeartbeats 7600000 in
/-- A derivative in a base direction passes through the actual angular
average, using the within derivative on the full closed base. -/
theorem averageOf_fderivWithin_apply {S : Set X} (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E} (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)))
    {x : X} (hx : x ∈ S) (d : X) :
    fderivWithin ℝ (fun y => averageOf P (fun θ => F (y,θ))) S x d =
      averageOf P (fun θ => fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) (x,θ) (d,0)) := by
  let A := angleParameterDerivative S F
  let L : (X →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E d
  have hA : ContDiffOn ℝ ∞ A (S ×ˢ (univ : Set ℝ)) :=
    (hF.fderivWithin (hU.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const
  have hθ : IntervalIntegrable (fun θ => A (x,θ)) volume 0 P :=
    (continuousOn_angleSlice hA.continuousOn hx).intervalIntegrable 0 P
  have hD := (intervalIntegral_hasFDerivWithinAt_product hC hU hP hF hx).const_smul P⁻¹
  have hDeriv : fderivWithin ℝ (fun y => averageOf P (fun θ => F (y,θ))) S x =
      P⁻¹ • (∫ θ in 0..P, A (x,θ)) := hD.fderivWithin (hU x hx)
  rw [hDeriv]
  change P⁻¹ • L (∫ θ in 0..P, A (x,θ)) = P⁻¹ • ∫ θ in 0..P, L (A (x,θ))
  rw [L.intervalIntegral_comp_comm hθ]

/-- Differentiate the fixed finite angle integral in a direction of the
closed parameter set, including both endpoints of a time slab. -/
theorem intervalIntegral_direction_within {S : Set X} (hC : Convex ℝ S)
    (hU : UniqueDiffOn ℝ S) {a b : ℝ} (hab : a ≤ b) {F : X × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) {x : X} (hx : x ∈ S) (d : X) :
    fderivWithin ℝ (fun y => ∫ s in a..b, F (y,s)) S x d =
      ∫ s in a..b, fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) (x,s) (d,0) := by
  rw [(intervalIntegral_hasFDerivWithinAt_product hC hU hab hF hx).fderivWithin (hU x hx)]
  let L := ContinuousLinearMap.apply ℝ E d
  have hA : ContDiffOn ℝ ∞ (angleParameterDerivative S F) (S ×ˢ (univ : Set ℝ)) :=
    (hF.fderivWithin (hU.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const
  exact (L.intervalIntegral_comp_comm ((continuousOn_angleSlice hA.continuousOn hx).intervalIntegrable a b)).symm

end ChaplyginBlowup.Angle
