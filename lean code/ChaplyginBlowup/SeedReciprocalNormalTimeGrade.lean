import ChaplyginBlowup.SeedReciprocalNormalTime

/-! The derivative of b=m/|m|² retains the Mach factor of the time
derivative of m; its spatial radius is independent of Mach. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 12000000 in
theorem firstAcoustic_reciprocalNormal_time_spatialGrade {T t A R P μ : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hA : 0 ≤ A) (hR : 0 < R) (hP : 1 ≤ P) (hμ : 0 ≤ μ) {m : SpaceTime → Space} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Dt (f : SpaceTime → Space) (z : SpaceTime) := fderivWithin ℝ f S z (1,0)
    let b (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
    let I := innerSL ℝ (E := Space)
    let L := lsmul ℝ ℝ (E := Space)
    let r := max (2*R) ((3*(2*R))*((‖I‖*A*A)*(3*P)+2))
    let B := ‖L‖*P^3*A
    let K := ‖L‖*P^3*(A+‖L‖*(2*(‖I‖*A*A))*B)
    ContDiffOn ℝ ∞ m S → (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
    SpatialGevreySup (fun x => m (t,x)) A R →
    SpatialGevreySup (fun x => Dt m (t,x)) (A*μ) R →
    SpatialGevreySup (fun x => b (t,x)) B (2*r) ∧
      SpatialGevreySup (fun x => Dt b (t,x)) (K*μ) (8*r) := by
  intro S Dt b I L r B K hm hRange hmG hmtG
  have hP₀ := zero_lt_one.trans_le hP
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hm₀ (z : SpaceTime) (hz : z ∈ S) : m z ≠ 0 := by
    intro he
    have h := (hRange z hz).1
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (inv_pos.mpr hP₀).not_ge h
  obtain ⟨hb,hRate⟩ := firstAcoustic_reciprocalNormal_time hT hm hm₀
  let n (x : Space) := m (t,x)
  let a (x : Space) := Dt m (t,x)
  let g (x : Space) := ⟪n x,n x⟫_ℝ
  let h (x : Space) := (g x)⁻¹
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hn : ContDiff ℝ ∞ n := hSlice hm
  have ha : ContDiff ℝ ∞ a := hSlice ((hm.fderivWithin hU (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1,0):SpaceTime))))
  have hg := hn.inner ℝ hn
  have hRange' (x : Space) : g x ∈ Icc P⁻¹ P := by
    simpa only [g,n,real_inner_self_eq_norm_sq] using hRange (t,x) ⟨ht,mem_univ x⟩
  have hh : ContDiff ℝ ∞ h := hg.inv fun x => ((inv_pos.mpr hP₀).trans_le (hRange' x).1).ne'
  have hgs : SpatialGevreySup g (‖I‖*A*A) (2*R) := SpatialGevreySup.bilinear I hn hn hA hA hR.le hmG hmG
  have hi := spatialGevreySup_positivePower hg hP (by positivity) (by positivity) (p := -1)
    (by norm_num) hRange' hgs
  simp only [Real.rpow_neg_one] at hi
  have hr₂ : 2*R ≤ r := le_max_left _ _
  have hr : 0 ≤ r := (by positivity : 0 ≤ 2*R).trans hr₂
  have hRr : R ≤ r := (by linarith : R ≤ 2*R).trans hr₂
  have hP3 := pow_nonneg hP₀.le 3
  have hiG : SpatialGevreySup h (P^3) r := spatialGevreySup_mono hP3 (by positivity) le_rfl (le_max_right _ _) hi
  let β (x : Space) := h x • n x
  have hβs : ContDiff ℝ ∞ β := hh.smul hn
  have hβ : SpatialGevreySup β B (2*r) :=
    SpatialGevreySup.bilinear L hh hn hP3 hA hr hiG (spatialGevreySup_mono hA hR.le le_rfl hRr hmG)
  have hbEq : (fun x => b (t,x)) = β := by funext x; simp only [β,b,h,g,n,real_inner_self_eq_norm_sq]
  refine ⟨hbEq ▸ hβ,?_⟩
  let inner2 : Space →L[ℝ] Space →L[ℝ] ℝ := I+I
  let v (x : Space) := 2*⟪n x,a x⟫_ℝ
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (hn.inner ℝ ha)
  have hInner : ‖inner2‖ ≤ 2*‖I‖ := by simpa only [inner2,two_mul] using norm_add_le I I
  have hs := SpatialGevreySup.bilinear inner2 hn ha hA (mul_nonneg hA hμ) hR.le hmG hmtG
  have hvRead : (fun x => inner2 (n x) (a x)) = v := by
    funext x
    simp only [inner2,I,v,add_apply,two_mul]
    rfl
  rw [hvRead] at hs
  have hAmpl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInner hA) (mul_nonneg hA hμ)
  have hs' : SpatialGevreySup v ((2*‖I‖)*A*(A*μ)) (2*r) :=
    spatialGevreySup_mono (by positivity) (by positivity) hAmpl (by linarith) hs
  have hvβ := SpatialGevreySup.bilinear L hv hβs (by positivity) (by dsimp only [B]; positivity)
    (by positivity) hs' hβ
  have haG := spatialGevreySup_mono (mul_nonneg hA hμ) hR.le le_rfl (show R ≤ 2*(2*r) by linarith) hmtG
  have hsDiff := haG.sub ha (hv.smul hβs) hvβ
  have hinv := spatialGevreySup_mono hP3 hr le_rfl (show r ≤ 2*(2*r) by linarith) hiG
  have hFull := SpatialGevreySup.bilinear L hh (ha.sub (hv.smul hβs)) hP3
    (by dsimp only [B]; positivity) (by positivity) hinv hsDiff
  have he : (fun x => Dt b (t,x)) = fun x => h x • (a x-v x • β x) := by
    funext x
    rw [show Dt b (t,x) = _ from hRate (t,x) ⟨ht,mem_univ x⟩]
    simp only [h,g,real_inner_self_eq_norm_sq,β,v,n,a,Dt,S]
  rw [he]
  have hBudget : ‖L‖*P^3*(A*μ+‖L‖*(2*‖I‖*A*(A*μ))*B) = K*μ := by dsimp only [K]; ring
  rw [hBudget,show 2*(2*(2*r)) = 8*r by ring] at hFull
  exact hFull

end ChaplyginBlowup.Seed
