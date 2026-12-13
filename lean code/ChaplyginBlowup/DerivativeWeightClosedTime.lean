import ChaplyginBlowup.ClosedSlabTimeLeibniz
import ChaplyginBlowup.WeightedSlabJetNorm
import ChaplyginBlowup.DerivativeWeightProduct
import ChaplyginBlowup.DerivativeWeightRingInverse

/-! Spatial derivative weights for the zeroth and first time grades on
one closed slab, with the endpoints interpreted by within derivatives. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.DerivativeWeight

open Acoustic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The first two time grades with one all-order spatial weight. -/
structure ClosedTimeTensorBounds (T H A r : ℝ) (u : SpaceTime → E) : Prop where
  smooth : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set Space))
  bound : ∀ j ≤ 1, ∀ n (t : Icc (0:ℝ) T) x,
    ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space))
      (List.replicate j ((1,0):SpaceTime)) u (t,y)) x‖ ≤ H*weight n A r

theorem ClosedTimeTensorBounds.mono {T H A r H' A' r' : ℝ} {u : SpaceTime → E}
    (h : ClosedTimeTensorBounds T H A r u) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hH' : H ≤ H') (hA' : A ≤ A') (hr' : r ≤ r') : ClosedTimeTensorBounds T H' A' r' u where
  smooth := h.smooth
  bound j hj n t x := by
    refine (h.bound j hj n t x).trans ?_
    have := hH.trans hH'
    have := hr.trans hr'
    unfold weight
    gcongr

private theorem bilinear_spatial_bound (B : E →L[ℝ] F →L[ℝ] G)
    {f : Space → E} {g : Space → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {H K A r : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (hA : 0 ≤ A) (hr : 0 ≤ r) (n : ℕ) (x : Space)
    (hF : ∀ m, ‖iteratedFDeriv ℝ m f x‖ ≤ H*weight m A r)
    (hG : ∀ m, ‖iteratedFDeriv ℝ m g x‖ ≤ K*weight m A r) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤ (3*‖B‖*H*K)*weight n A r := by
  refine (B.norm_iteratedFDeriv_le_of_bilinear hf hg x
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).trans ?_
  have hw (m : ℕ) : 0 ≤ weight m A r := by unfold weight; positivity
  have h : (∑ m ∈ Finset.range (n+1), (n.choose m:ℝ)*‖iteratedFDeriv ℝ m f x‖*
      ‖iteratedFDeriv ℝ (n-m) g x‖) ≤ 3*(H*K)*weight n A r := by
    calc
      _ ≤ ∑ m ∈ Finset.range (n+1), (H*K*weight n A r)*((n.choose m:ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro m hm
        have hj : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        calc
          _ ≤ (n.choose m:ℝ)*(H*weight m A r)*(K*weight (n-m) A r) := by
            have hJ : 0 ≤ (n.choose m:ℝ) := Nat.cast_nonneg _
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hF m) hJ) (hG (n-m))
              (norm_nonneg _) (mul_nonneg hJ (mul_nonneg hH (hw m)))
          _ = (H*K)*((n.choose m:ℝ)*weight m A r*weight (n-m) A r) := by ring
          _ ≤ (H*K)*(((n.choose m:ℝ)⁻¹)*weight n A r) :=
            mul_le_mul_of_nonneg_left (choose_mul_weights_le hj hA hr hr le_rfl le_rfl) (mul_nonneg hH hK)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_inv_choose_le_three n) (mul_nonneg (mul_nonneg hH hK) (hw n))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg B)).trans_eq (by ring)

set_option maxHeartbeats 7200000 in
theorem ClosedTimeTensorBounds.bilinear {T H K A r : ℝ} (hT : 0 < T)
    {f : SpaceTime → E} {g : SpaceTime → F} (B : E →L[ℝ] F →L[ℝ] G)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hf : ClosedTimeTensorBounds T H A r f) (hg : ClosedTimeTensorBounds T K A r g) :
    ClosedTimeTensorBounds T (6*‖B‖*H*K) A r (fun z => B (f z) (g z)) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hfs : ContDiffOn ℝ ∞ f S := hf.smooth
  have hgs : ContDiffOn ℝ ∞ g S := hg.smooth
  let D (j k : ℕ) (t : I) (y : Space) :=
    B (orderedDerivativeWithin S (d j) f (t,y)) (orderedDerivativeWithin S (d k) g (t,y))
  have fs (j : ℕ) (t : I) : ContDiff ℝ ∞ (fun y => orderedDerivativeWithin S (d j) f (t,y)) :=
    (orderedDerivativeWithin_contDiffOn hS hfs (d j)).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have gs (j : ℕ) (t : I) : ContDiff ℝ ∞ (fun y => orderedDerivativeWithin S (d j) g (t,y)) :=
    (orderedDerivativeWithin_contDiffOn hS hgs (d j)).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have ds (j k : ℕ) (t : I) : ContDiff ℝ ∞ (D j k t) := (B.contDiff.comp (fs j t)).clm_apply (gs k t)
  have part {j k : ℕ} (hj : j ≤ 1) (hk : k ≤ 1) (n : ℕ) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ n (D j k t) x‖ ≤ (3*‖B‖*H*K)*weight n A r :=
    bilinear_spatial_bound B (fs j t) (gs k t) hH hK hA hr n x (fun m => hf.bound j hj m t x)
      (fun m => hg.bound k hk m t x)
  refine ⟨(B.contDiff.comp_contDiffOn hfs).clm_apply hgs,?_⟩
  intro j hj n t x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · change ‖iteratedFDeriv ℝ n (D 0 0 t) x‖ ≤ _
    exact (part (by decide) (by decide) n t x).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [show 0 ≤ ‖B‖*H*K by positivity]) (by unfold weight; positivity))
  have read (y : Space) :
      orderedDerivativeWithin S (d 1) (fun z => B (f z) (g z)) (t,y) = D 0 1 t y+D 1 0 t y := by
    have h := orderedDerivativeWithin_slab_time_clm_apply hT 1
      (B.contDiff.comp_contDiffOn hfs) hgs (show (↑t,y) ∈ S from ⟨t.property,mem_univ y⟩)
    change orderedDerivativeWithin S (d 1) (fun z => B (f z) (g z)) (t,y) = _ at h
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.choose_zero_right,Nat.choose_self,
      Nat.sub_zero,Nat.sub_self,one_nsmul,zero_add] at h
    rw [h]
    have hm (j : ℕ) :
        orderedDerivativeWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space)) (List.replicate j ((1,0):SpaceTime))
          (B ∘ f) (t,y) = B (orderedDerivativeWithin S (d j) f (t,y)) :=
      orderedDerivativeWithin_map hS hfs B (d j) (show (↑t,y) ∈ S from ⟨t.property,mem_univ y⟩)
    rw [hm 0,hm 1]
  change ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin S (d 1) (fun z => B (f z) (g z)) (t,y)) x‖ ≤ _
  rw [show (fun y => orderedDerivativeWithin S (d 1) (fun z => B (f z) (g z)) (t,y)) = D 0 1 t + D 1 0 t from funext read]
  let hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  rw [iteratedFDeriv_add_apply ((ds 0 1 t).of_le hn).contDiffAt ((ds 1 0 t).of_le hn).contDiffAt]
  exact ((norm_add_le _ _).trans (add_le_add (part (by decide) (by decide) n t x)
    (part (by decide) (by decide) n t x))).trans_eq (by ring)

theorem ClosedTimeTensorBounds.sub {T H K A r : ℝ} (hT : 0 < T)
    {f g : SpaceTime → E} (hf : ClosedTimeTensorBounds T H A r f)
    (hg : ClosedTimeTensorBounds T K A r g) :
    ClosedTimeTensorBounds T (H+K) A r (f-g) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨hf.smooth.sub hg.smooth,?_⟩
  intro j hj n t x
  let d := List.replicate j ((1,0):SpaceTime)
  let u (y : Space) := orderedDerivativeWithin S d f (t,y)
  let v (y : Space) := orderedDerivativeWithin S d g (t,y)
  have slice {w : SpaceTime → E} (hw : ContDiffOn ℝ ∞ w S) :
      ContDiff ℝ ∞ (fun y => orderedDerivativeWithin S d w (t,y)) :=
    (orderedDerivativeWithin_contDiffOn hS hw d).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have hu : ContDiff ℝ ∞ u := slice hf.smooth
  have hv : ContDiff ℝ ∞ v := slice hg.smooth
  let neg := -ContinuousLinearMap.id ℝ E
  have h (y : Space) : orderedDerivativeWithin S d (f-g) (t,y) = (u-v) y := by
    have hz : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
    have formula : f-g = f+(neg ∘ g) := funext fun z => sub_eq_add_neg _ _
    rw [formula,orderedDerivativeWithin_add_eq hS hf.smooth (neg.contDiff.comp_contDiffOn hg.smooth) d hz,
      Pi.add_apply,orderedDerivativeWithin_map hS hg.smooth neg d hz]
    exact (sub_eq_add_neg _ _).symm
  change ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin S d (f-g) (t,y)) x‖ ≤ _
  rw [funext h]
  let hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  rw [iteratedFDeriv_sub_apply (hu.of_le hn).contDiffAt (hv.of_le hn).contDiffAt]
  exact ((norm_sub_le _ _).trans (add_le_add (hf.bound j hj n t x) (hg.bound j hj n t x))).trans_eq
    (add_mul _ _ _).symm

set_option maxHeartbeats 8500000 in
/-- The spatial radius of the reciprocal depends on the actual inverse
bound. Its first time rate uses the square of that same reciprocal. -/
theorem ClosedTimeTensorBounds.inv {T H A r P : ℝ} (hT : 0 < T) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hP : 1 ≤ P) {f : SpaceTime → ℝ}
    (hf : ClosedTimeTensorBounds T H A r f)
    (hRange : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), P⁻¹ ≤ f z) :
    let R := r*(P*H+2)*Real.exp A
    let M := P+9*‖ContinuousLinearMap.mul ℝ ℝ‖^2*P^2*H
    ClosedTimeTensorBounds T M A R (fun z => (f z)⁻¹) := by
  intro R M
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let u (z : SpaceTime) := (f z)⁻¹
  let B := ContinuousLinearMap.mul ℝ ℝ
  have hP' := zero_lt_one.trans_le hP
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hp (z : SpaceTime) (hz : z ∈ S) : 0 < f z := (inv_pos.mpr hP').trans_le (hRange z hz)
  have hU : ContDiffOn ℝ ∞ u S := hf.smooth.inv fun z hz => (hp z hz).ne'
  have hrR : r ≤ R := by
    dsimp only [R]
    rw [mul_assoc]
    apply le_mul_of_one_le_right hr
    exact one_le_mul_of_one_le_of_one_le (by linarith only [mul_nonneg hP'.le hH]) (Real.one_le_exp hA)
  have hR := hr.trans hrR
  have wUp (n : ℕ) : weight n A r ≤ weight n A R := by
    unfold weight
    gcongr
  have inverse (n : ℕ) (t : I) (x : Space) : ‖iteratedFDeriv ℝ n (fun y => u (t,y)) x‖ ≤ P*weight n A R := by
    have hF : ContDiff ℝ ∞ (fun y => f (t,y)) := hf.smooth.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
    have hUnit (y : Space) (_ : y ∈ (univ : Set Space)) : IsUnit (f (t,y)) :=
      (isUnit_iff_ne_zero.mpr (hp (t,y) ⟨t.property,mem_univ y⟩).ne')
    have hInv : ‖Ring.inverse (f (t,x))‖ ≤ P := by
      rw [Ring.inverse_eq_inv,Real.norm_of_nonneg (inv_nonneg.mpr (hp (t,x) ⟨t.property,mem_univ x⟩).le)]
      exact (inv_le_comm₀ (hp (t,x) ⟨t.property,mem_univ x⟩) hP').mpr (hRange _ ⟨t.property,mem_univ x⟩)
    have h := norm_iteratedFDerivWithin_ringInverse_le_weight (mem_univ x) uniqueDiffOn_univ
      hF.contDiffOn hUnit hA hH hr hInv
      (fun k _ => by simpa only [iteratedFDerivWithin_univ] using (show ‖iteratedFDeriv ℝ k (fun y => f (t,y)) x‖ ≤ H*weight k A r from hf.bound 0 (by decide) k t x)) n
    rwa [iteratedFDerivWithin_univ,Ring.inverse_eq_inv'] at h
  refine ⟨hU,?_⟩
  intro j hj n t x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact (inverse n t x).trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; exact le_add_of_nonneg_right (by positivity))
      (by unfold weight; positivity))
  let V (y : Space) := u (t,y)
  let Q (y : Space) := B (V y) (V y)
  let Dt (z : SpaceTime) := fderivWithin ℝ f S z (1,0)
  let W (y : Space) := Dt (t,y)
  have hv : ContDiff ℝ ∞ V := hU.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun y => ⟨t.property,mem_univ y⟩)
  have hw : ContDiff ℝ ∞ W := ((hf.smooth.fderivWithin hs (m := ∞) (by simp)).clm_apply
    contDiffOn_const).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have hq : ContDiff ℝ ∞ Q := (B.contDiff.comp hv).clm_apply hv
  have capQ (k : ℕ) : ‖iteratedFDeriv ℝ k Q x‖ ≤ 3*‖B‖*P*P*weight k A R :=
    bilinear_spatial_bound B hv hv hP'.le hP'.le hA hR k x (fun m => inverse m t x) (fun m => inverse m t x)
  have capW (k : ℕ) : ‖iteratedFDeriv ℝ k W x‖ ≤ H*weight k A R :=
    (hf.bound 1 le_rfl k t x).trans (mul_le_mul_of_nonneg_left (wUp k) hH)
  have hEq (y : Space) :
      orderedDerivativeWithin S (List.replicate 1 ((1,0):SpaceTime)) u (t,y) = -(B (Q y) (W y)) := by
    have hz : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ y⟩
    have h := (hasDerivAt_inv (hp (t,y) hz).ne').comp_hasFDerivWithinAt ((t:ℝ),y)
      ((hf.smooth.differentiableOn (by simp) (t,y) hz).hasFDerivWithinAt)
    change fderivWithin ℝ u S (t,y) (1,0) = _
    rw [show fderivWithin ℝ u S (t,y) = _ from h.fderivWithin (hs (t,y) hz)]
    change -(f (t,y)^2)⁻¹*Dt (t,y) = -((f (t,y))⁻¹*(f (t,y))⁻¹*Dt (t,y))
    rw [← inv_pow,pow_two,neg_mul]
  change ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin S (List.replicate 1 ((1,0):SpaceTime)) u (t,y)) x‖ ≤ _
  rw [funext hEq]
  change ‖iteratedFDeriv ℝ n (-(fun y => B (Q y) (W y))) x‖ ≤ _
  rw [iteratedFDeriv_neg_apply,norm_neg]
  apply (bilinear_spatial_bound B hq hw (by positivity) hH hA hR n x capQ capW).trans
  refine mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity)
  dsimp only [M,B]
  nlinarith only [hP']

end ChaplyginBlowup.DerivativeWeight
