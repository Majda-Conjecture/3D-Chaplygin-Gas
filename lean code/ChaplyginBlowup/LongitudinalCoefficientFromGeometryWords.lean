import ChaplyginBlowup.LongitudinalReciprocalWordCosts

/-! Physical estimates for the inverse-symbol coefficient at a moving
label. Its mixed derivatives follow from those of the original sound
speed and normal with a positive lower bound on their denominator. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

private theorem sum_gets {D : Type*} (p : List D) {E : Type*} [AddCommMonoid E] (f : D → E) :
    (p.map f).sum = ∑ i : Fin p.length, f (p.get i) := by
  calc
    _ = ((List.ofFn p.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]

set_option maxHeartbeats 2300000 in
theorem slab_bilinear_subword_estimate {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T A r s U V : ℝ} (ht : 0 < T) (ha : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (B : E →L[ℝ] F →L[ℝ] G)
    (f : SpaceTime → E) (g : SpaceTime → F) (l : List SpaceTime) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S → ∀ z ∈ S,
    (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v f z‖ ≤ U*weight v.length A r) →
    (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v g z‖ ≤ V*weight v.length A s) →
    ‖orderedDerivativeWithin S l (fun y => B (f y) (g y)) z‖ ≤
      (3*‖B‖*U*V)*weight l.length A (max r s) := by
  intro S sf sg z hz left right
  have us : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  let P := derivativePartitions l
  let term (p : List SpaceTime × List SpaceTime) := B (orderedDerivativeWithin S p.1 f z) (orderedDerivativeWithin S p.2 g z)
  let W (p : List SpaceTime × List SpaceTime) := weight p.1.length A r*weight p.2.length A s
  let C := ‖B‖*U*V
  have cp : 0 ≤ C := mul_nonneg (mul_nonneg B.opNorm_nonneg hu) hv
  have law := orderedDerivativeWithin_slab_clm_apply ht l (B.contDiff.comp_contDiffOn sf) sg hz
  have eq : orderedDerivativeWithin S l (fun y => B (f y) (g y)) z = (P.map term).sum := by
    refine law.trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    rw [orderedDerivativeWithin_map us sf B q.1 hz]
    rfl
  have bound (i : Fin P.length) : ‖term (P.get i)‖ ≤ C*W (P.get i) := by
    let v := (P.get i).1
    let w := (P.get i).2
    have sub := subwords_of_derivative_partition (w := l) (List.get_mem P i)
    have f' := left v sub.1
    have g' := right w sub.2
    have pos : 0 ≤ U*weight v.length A r := (norm_nonneg _).trans f'
    calc
      _ ≤ ‖B (orderedDerivativeWithin S v f z)‖ * ‖orderedDerivativeWithin S w g z‖ := (B _).le_opNorm _
      _ ≤ (‖B‖*(U*weight v.length A r))*(V*weight w.length A s) :=
        mul_le_mul ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left f' B.opNorm_nonneg)) g'
          (norm_nonneg _) (mul_nonneg B.opNorm_nonneg pos)
      _ = _ := by dsimp only [C,W,v,w]; ring
  have cost := ordered_partition_angle_weight_sum l 0 ha hr hs
  simp only [Nat.add_zero] at cost
  rw [eq,sum_gets]
  calc
    _ ≤ ∑ i : Fin P.length, ‖term (P.get i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin P.length, C*W (P.get i) := Finset.sum_le_sum (fun i _ => bound i)
    _ = C*∑ i : Fin P.length, W (P.get i) := (Finset.mul_sum _ _ _).symm
    _ ≤ C*(3*weight l.length A (max r s)) := mul_le_mul_of_nonneg_left cost cp
    _ = _ := by dsimp only [C]; ring

set_option maxHeartbeats 3700000 in
theorem inverse_symbol_word_of_sound_and_normal {T A r C M δ : ℝ} (ht : 0 < T)
    (ha : 0 ≤ A) (hr : 0 ≤ r) (hc : 0 ≤ C) (hm : 0 ≤ M) (hδ : 0 < δ)
    (c : SpaceTime → ℝ) (m : SpaceTime → Space) (l : List SpaceTime) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let I := (innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)
    let L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    let B := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)
    let V := 3*‖I‖*M*M
    let Q := 3*‖L‖*C*V
    let R := (1+3*δ⁻¹*Q)*r
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ m S → ∀ z ∈ S, δ ≤ |c z| * ‖m z‖^2 →
    (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v c z‖ ≤ C*weight v.length A r) →
    (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v m z‖ ≤ M*weight v.length A r) →
    ‖orderedDerivativeWithin S l (fun y => (c y*‖m y‖^2)⁻¹ • m y) z‖ ≤
      (3*‖B‖*δ⁻¹*M)*weight l.length A R := by
  intro S I L B V Q R sc sm z hz gate cb mb
  let D (y : SpaceTime) := c y*‖m y‖^2
  have wM := (contDiff_norm_sq ℝ).comp_contDiffOn sm
  have sd : ContDiffOn ℝ ∞ D S := sc.mul wM
  have vp : 0 ≤ V := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) I.opNorm_nonneg) hm) hm
  have qp : 0 ≤ Q := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) L.opNorm_nonneg) hc) vp
  have ip := (inv_pos.mpr hδ).le
  have den : δ ≤ |D z| := by simpa only [D,abs_mul,abs_of_nonneg (sq_nonneg ‖m z‖)] using gate
  have nz := abs_pos.mp (hδ.trans_le den)
  have invBound : ‖(D z)⁻¹‖ ≤ δ⁻¹ := by
    rw [Real.norm_eq_abs,abs_inv]; exact (inv_le_inv₀ (hδ.trans_le den) hδ).mpr den
  have vr (v : List SpaceTime) (sub : v.Sublist l) :
      ‖orderedDerivativeWithin S v (fun y => ‖m y‖^2) z‖ ≤ V*weight v.length A r := by
    have same : (fun y => ‖m y‖^2) = (fun y => I (m y) (m y)) := funext (fun y => (real_inner_self_eq_norm_sq (m y)).symm)
    rw [same]
    simpa only [max_self] using slab_bilinear_subword_estimate ht ha hr hr hm hm I m m v sm sm z hz
      (fun p h => mb p (h.trans sub)) (fun p h => mb p (h.trans sub))
  have cost (v : List SpaceTime) (sub : v.Sublist l) : ‖orderedDerivativeWithin S v D z‖ ≤ Q*weight v.length A r := by
    have same : (fun y => L (c y) (‖m y‖^2)) = D := funext (fun y => by
      change c y • ‖m y‖^2 = c y * ‖m y‖^2
      rw [smul_eq_mul])
    simpa only [same,max_self] using slab_bilinear_subword_estimate ht ha hr hr hc vp L c (fun y => ‖m y‖^2) v
      sc wM z hz (fun p h => cb p (h.trans sub)) (fun p h => vr p (h.trans sub))
  obtain ⟨g,sg,localInv⟩ := exists_profile_smooth_inv (sq_pos_of_ne_zero nz)
  let u := g ∘ D
  have near : u =ᶠ[𝓝[S] z] (fun y => (D y)⁻¹) := (sd.continuousOn z hz).eventually (localInv (D z) le_rfl)
  have estimate (v : List SpaceTime) (sub : v.Sublist l) : ‖orderedDerivativeWithin S v u z‖ ≤ δ⁻¹*weight v.length A R := by
    rw [(orderedDerivativeWithin_eventuallyEq near v).self_of_nhdsWithin hz]
    exact reciprocal_closed_word_bound ht hr ha ip qp D v sd z hz nz invBound (fun p h _ => cost p (h.trans sub))
  have larger : r ≤ R := le_mul_of_one_le_left hr (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) ip) qp))
  have pR := hr.trans larger
  have loc : (fun y => B (u y) (m y)) =ᶠ[𝓝[S] z] (fun y => (c y*‖m y‖^2)⁻¹ • m y) :=
    near.mono (fun y hy => congrArg (fun a : ℝ => a • m y) hy)
  rw [← (orderedDerivativeWithin_eventuallyEq loc l).self_of_nhdsWithin hz]
  simpa only [max_eq_left larger] using slab_bilinear_subword_estimate ht ha pR hr ip hm B u m l
    (sg.comp_contDiffOn sd) sm z hz estimate mb

end ChaplyginBlowup.Acoustic
