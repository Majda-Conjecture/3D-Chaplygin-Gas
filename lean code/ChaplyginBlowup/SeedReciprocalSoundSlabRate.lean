import ChaplyginBlowup.SeedGevreyPositivePower
import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.MomentumTime

/-! Reciprocal sound speed and its actual closed-slab time derivative,
using the fixed sound-speed range on the prepared base. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 3600000 in
theorem reciprocalSound_closedTime_grade {T t R A D μ : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hR : 0 < R) (hA : 0 ≤ A) (hD : 0 ≤ D) {c : SpaceTime → ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let ci (z : SpaceTime) := (c z)⁻¹
    let Dt (f : SpaceTime → ℝ) (z : SpaceTime) := fderivWithin ℝ f S z (1,0)
    let L := -(lsmul ℝ ℝ (E := ℝ))
    let Q := max R ((3*R)*(A*(3*2)+2))
    ContDiffOn ℝ ∞ c S → (∀ z ∈ S, c z ∈ Icc ((2:ℝ)⁻¹) 2) →
    SpatialGevreySup (fun x => c (t,x)) A R →
    SpatialGevreySup (fun x => Dt c (t,x)) (D*μ^2) R →
    SpatialGevreySup (fun x => ci (t,x)) (2^3) (2*Q) ∧
    SpatialGevreySup (fun x => Dt ci (t,x)) ((‖L‖*2^3*D)*μ^2) (2*Q) := by
  intro S ci Dt L Q hc hRange hG hD₁
  let f (x : Space) := c (t,x)
  let d (x : Space) := Dt c (t,x)
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hs {g : SpaceTime → ℝ} (hg : ContDiffOn ℝ ∞ g S) : ContDiff ℝ ∞ (fun x => g (t,x)) :=
    contDiffOn_univ.mp (hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hf : ContDiff ℝ ∞ f := hs hc
  have hd : ContDiff ℝ ∞ d := hs ((hc.fderivWithin hu (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1,0):SpaceTime))))
  have hfR (x : Space) : f x ∈ Icc ((2:ℝ)⁻¹) 2 := hRange (t,x) ⟨ht,mem_univ x⟩
  have hfP (x : Space) := (by norm_num : (0:ℝ) < (2:ℝ)⁻¹).trans_le (hfR x).1
  have hi := spatialGevreySup_positivePower hf (by norm_num : (1:ℝ) ≤ 2) hA hR.le (p := -1)
    (by norm_num) hfR hG
  have hsq := spatialGevreySup_positivePower hf (by norm_num : (1:ℝ) ≤ 2) hA hR.le (p := -2)
    (by norm_num) hfR hG
  have hQ := hR.le.trans (le_max_left R ((3*R)*(A*(3*2)+2)))
  simp only [Real.rpow_neg_one] at hi
  refine ⟨spatialGevreySup_mono (by norm_num) (by positivity) le_rfl
    ((le_max_right _ _).trans (show Q ≤ 2*Q by linarith)) hi,?_⟩
  let g (x : Space) := ((f x)^2)⁻¹
  have hpow (x : Space) : (f x)^(-(2:ℝ)) = g x := by
    rw [Real.rpow_neg (hfP x).le,Real.rpow_two]
  simp_rw [hpow] at hsq
  have hg : ContDiff ℝ ∞ g := (hf.pow 2).inv (fun x => pow_ne_zero _ (hfP x).ne')
  have hProd := SpatialGevreySup.bilinear L hg hd (by norm_num : 0 ≤ (2:ℝ)^3)
    (mul_nonneg hD (sq_nonneg μ)) hQ
    (spatialGevreySup_mono (by norm_num) (by positivity) le_rfl (le_max_right _ _) hsq)
    (spatialGevreySup_mono (mul_nonneg hD (sq_nonneg μ)) hR.le le_rfl (le_max_left _ _) hD₁)
  have he (x : Space) : Dt ci (t,x) = L (g x) (d x) := by
    have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
    have hz' := (hasDerivAt_inv (hfP x).ne').comp_hasFDerivWithinAt (t,x)
      ((hc.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt)
    have he' : fderivWithin ℝ ci S (t,x) = _ := hz'.fderivWithin (hu _ hz)
    change fderivWithin ℝ ci S (t,x) (1,0) = _
    rw [he']
    change -(c (t,x)^2)⁻¹ * d x = -((g x)*(d x))
    rw [neg_mul]
  simp_rw [he]
  simpa only [Q,mul_assoc] using hProd

end ChaplyginBlowup.Seed
