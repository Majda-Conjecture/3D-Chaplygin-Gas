import ChaplyginBlowup.AcousticMollifiedForcing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-! A time cutoff gives bounded Lipschitz coefficients on all of spacetime that agree with the background near the interior time interval under consideration. -/
noncomputable section

open Filter Set Metric ContinuousLinearMap
open scoped ContDiff NNReal Topology

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_le_time_space {f : SpaceTime → E} {z : SpaceTime} (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z (1,0)‖ + ‖fderiv ℝ (fun y => f (z.1,y)) z.2‖ := by
  let L := fderiv ℝ f z
  let K := fderiv ℝ (fun y => f (z.1,y)) z.2
  have hs : K = L.comp (inr ℝ ℝ Space) :=
    (hf.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro d
  have hsplit : d = d.1 • ((1:ℝ),(0:Space)) + (0,d.2) := by ext <;> simp
  have he : L d = d.1 • L (1,0) + K d.2 := by
    rw [hs]
    change L d = d.1 • L (1,0) + L (0,d.2)
    rw [← map_smul, ← map_add, ← hsplit]
  change ‖L d‖ ≤ (‖L (1,0)‖ + ‖K‖) * ‖d‖
  rw [he]
  calc
    _ ≤ ‖d.1‖ * ‖L (1,0)‖ + ‖K‖ * ‖d.2‖ :=
      (norm_add_le ..).trans (add_le_add (by rw [norm_smul]) (K.le_opNorm _))
    _ ≤ ‖d‖ * ‖L (1,0)‖ + ‖K‖ * ‖d‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le d) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_snd_le d) (norm_nonneg _))
    _ = _ := by ring

private theorem fderiv_bounded_on_window {f : SpaceTime → E} {I K : Set ℝ} {B : ℝ → ℝ}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hf : ContDiffOn ℝ 1 f (I ×ˢ (univ : Set Space)))
    (hB : AntitoneOn B (Ioi 0))
    (hd : ∀ t ∈ K, ∀ x : Space, ‖fderiv ℝ f (t,x) (1,0)‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ B ‖x‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ K, ∀ x : Space, ‖fderiv ℝ f (t,x)‖ ≤ M := by
  let S := closedBall (0 : Space) 1
  have hOpen : IsOpen (I ×ˢ (univ : Set Space)) := hI.prod isOpen_univ
  have hc := (hf.continuousOn_fderiv_of_isOpen hOpen le_rfl).mono (prod_mono hKI (subset_univ S))
  obtain ⟨N,hN⟩ := (hK.prod (isCompact_closedBall (0 : Space) 1)).exists_bound_of_continuousOn hc
  let M := max 0 (max N (2 * B 1))
  refine ⟨M,le_max_left ..,?_⟩
  intro t ht x
  by_cases hx : ‖x‖ ≤ 1
  · have hs : (t,x) ∈ K ×ˢ S := ⟨ht,by simpa only [S,mem_closedBall,dist_zero_right] using hx⟩
    exact (hN (t,x) hs).trans ((le_max_left ..).trans (le_max_right 0 _))
  · have hIn : (t,x) ∈ I ×ˢ (univ : Set Space) := ⟨hKI ht,trivial⟩
    have hDiff := (hf.contDiffAt (hOpen.mem_nhds hIn)).differentiableAt one_ne_zero
    have hOrder : B ‖x‖ ≤ B 1 := hB (by norm_num) (lt_trans zero_lt_one (lt_of_not_ge hx)) (le_of_lt (lt_of_not_ge hx))
    obtain ⟨htime,hspace⟩ := hd t ht x
    apply (fderiv_le_time_space hDiff).trans
    exact (by linarith [htime.trans hOrder,hspace.trans hOrder] :
      ‖fderiv ℝ f (t,x) (1,0)‖ + ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ 2 * B 1).trans
        ((le_max_right N _).trans (le_max_right 0 _))

private theorem time_cutoff_contDiff_lipschitz {k : ℕ∞ω} (hk : 1 ≤ k) {f : SpaceTime → E} {I : Set ℝ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ k η) (hK : HasCompactSupport η)
    (hηrange : ∀ t, η t ∈ Icc (0:ℝ) 1) (hI : IsOpen I) (hKI : tsupport η ⊆ I)
    (hf : ContDiffOn ℝ k f (I ×ˢ (univ : Set Space))) (f₀ : E)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hval : ∀ t ∈ tsupport η, ∀ x, ‖f (t,x) - f₀‖ ≤ M)
    (hderiv : ∀ t ∈ tsupport η, ∀ x, ‖fderiv ℝ f (t,x)‖ ≤ D) :
    let F := fun z : SpaceTime => η z.1 • (f z - f₀) + f₀
    ContDiff ℝ k F ∧ ∃ L : ℝ≥0, LipschitzWith L F := by
  let β := fun z : SpaceTime => η z.1
  let F := fun z : SpaceTime => β z • (f z - f₀) + f₀
  have hβ : ContDiff ℝ k β := hη.comp contDiff_fst
  have hOpen : IsOpen (I ×ˢ (univ : Set Space)) := hI.prod isOpen_univ
  have hdAt {z : SpaceTime} (hz : z.1 ∈ tsupport η) : ContDiffAt ℝ k f z :=
    hf.contDiffAt (hOpen.mem_nhds ⟨hKI hz,trivial⟩)
  have hnear {z : SpaceTime} (hz : z.1 ∉ tsupport η) : F =ᶠ[𝓝 z] fun _ => f₀ := by
    filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage continuous_fst).mem_nhds hz] with w hw
    have he : β w = 0 := by
      change η w.1 = 0
      exact image_eq_zero_of_notMem_tsupport (show w.1 ∉ tsupport η from hw)
    simp [F,he]
  have hF : ContDiff ℝ k F := by
    refine contDiff_iff_contDiffAt.mpr (fun z => ?_)
    by_cases hz : z.1 ∈ tsupport η
    · exact (hβ.contDiffAt.smul ((hdAt hz).sub contDiffAt_const)).add contDiffAt_const
    · exact contDiffAt_const.congr_of_eventuallyEq (hnear hz)
  obtain ⟨L,hLip⟩ := hη.lipschitzWith_of_hasCompactSupport hK (ne_of_gt (zero_lt_one.trans_le hk))
  have hβlip := hLip.comp (fst ℝ ℝ Space).lipschitz
  let A : ℝ := (L * ‖fst ℝ ℝ Space‖₊ : ℝ≥0)
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hDb (z : SpaceTime) : ‖fderiv ℝ β z‖ ≤ A := norm_fderiv_le_of_lipschitz ℝ hβlip
  refine ⟨hF,⟨⟨D + A*M, by positivity⟩,lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (ne_of_gt (zero_lt_one.trans_le hk))) ?_⟩⟩
  intro z
  change ‖fderiv ℝ F z‖ ≤ D + A*M
  by_cases hz : z.1 ∈ tsupport η
  · have hdf := (hdAt hz).differentiableAt (ne_of_gt (zero_lt_one.trans_le hk))
    have h : fderiv ℝ F z =
        β z • fderiv ℝ f z + (fderiv ℝ β z).smulRight (f z - f₀) := by
      change fderiv ℝ (fun w => β w • (f w - f₀) + f₀) z = _
      rw [fderiv_add_const, fderiv_fun_smul (hβ.differentiable (ne_of_gt (zero_lt_one.trans_le hk)) z) (hdf.sub_const _), fderiv_sub_const]
    rw [h]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · change ‖η z.1 • fderiv ℝ f z‖ ≤ D
      rw [norm_smul, Real.norm_of_nonneg (hηrange z.1).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hηrange z.1).2).trans (hderiv z.1 hz z.2)
    · rw [norm_smulRight_apply]
      exact mul_le_mul (hDb z) (hval z.1 hz z.2) (norm_nonneg _) hA
  · simp only [(hnear hz).fderiv_eq,fderiv_fun_const]
    simpa using (show 0 ≤ D + A*M by positivity)

/-- The extended fields agree with the manuscript background on an open neighborhood
of the observation window. Their global Lipschitz constants need no uniform bound
as the window approaches either endpoint. -/
theorem acoustic_background_window_of_contDiff {k : ℕ∞ω}
    (hk : 1 ≤ k) (hkTop : k ≤ ∞) {T a b cMin cMax ν : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (hcMin : 0 < cMin) (hcMax : cMin ≤ cMax) (hν : 0 ≤ ν)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (hc : ContDiffOn ℝ k c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ k v (Ioo 0 T ×ˢ (univ : Set Space)))
    (hval : ∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x))
    (ht : ∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖)
    (hx : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hB : AntitoneOn B (Ioi 0)) :
    ∃ (C : SpaceTime → ℝ) (V : SpaceTime → Space) (J : Set ℝ) (Lc Lv : ℝ≥0),
      IsOpen J ∧ Icc a b ⊆ J ∧ J ⊆ Ioo 0 T ∧
      EqOn C c (J ×ˢ (univ : Set Space)) ∧ EqOn V v (J ×ˢ (univ : Set Space)) ∧
      ContDiff ℝ k C ∧ ContDiff ℝ k V ∧ LipschitzWith Lc C ∧ LipschitzWith Lv V ∧
      ∀ z, cMin ≤ C z ∧ C z ≤ cMax ∧ ‖V z‖ ≤ ν*C z := by
  let ε := min a (T-b)/4
  have hε : 0 < ε := div_pos (lt_min ha (sub_pos.mpr hb)) (by norm_num)
  have hεa : 2*ε < a := by dsimp [ε]; linarith [min_le_left a (T-b)]
  have hεb : 2*ε < T-b := by dsimp [ε]; linarith [min_le_right a (T-b)]
  let m := (a+b)/2
  let r := (b-a)/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let η : ContDiffBump m := ⟨r+ε,r+2*ε,by positivity,by linarith⟩
  let J := Ioo (a-ε) (b+ε)
  have hJ : J ⊆ Ioo 0 T := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsub : Icc a b ⊆ J := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hK : tsupport (η : ℝ → ℝ) ⊆ Ioo 0 T := by
    intro t ht
    rw [η.tsupport_eq,mem_closedBall,Real.dist_eq] at ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    change -(r+2*ε) ≤ t-m at h₁
    change t-m ≤ r+2*ε at h₂
    dsimp [r,m] at h₁ h₂
    exact ⟨by linarith,by linarith⟩
  have hOne (t : ℝ) (ht : t ∈ J) : η t = 1 := by
    apply η.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq]
    change |t-m| ≤ r+ε
    apply abs_le.mpr
    dsimp [m,r]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨Dc,hDc,bdc⟩ := fderiv_bounded_on_window isOpen_Ioo η.hasCompactSupport hK
    (hc.of_le hk) hB (fun t ht' x => ⟨(ht t (hK ht') x).1,(hx t (hK ht') x).1⟩)
  obtain ⟨Dv,hDv,bdv⟩ := fderiv_bounded_on_window isOpen_Ioo η.hasCompactSupport hK
    (hv.of_le hk) hB (fun t ht' x => ⟨(ht t (hK ht') x).2,(hx t (hK ht') x).2⟩)
  let C (z : SpaceTime) := η z.1 * (c z-cMin) + cMin
  let V (z : SpaceTime) := η z.1 • v z
  have range (t : ℝ) : η t ∈ Icc (0:ℝ) 1 := ⟨η.nonneg,η.le_one⟩
  have bc (t : ℝ) (ht' : t ∈ tsupport (η : ℝ → ℝ)) (x : Space) : ‖c (t,x)-cMin‖ ≤ cMax-cMin := by
    obtain ⟨hl,hu,_⟩ := hval t (hK ht') x
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hl)]
    exact sub_le_sub_right hu _
  obtain ⟨hC,Lc,lc⟩ := time_cutoff_contDiff_lipschitz hk (η.contDiff.of_le hkTop) η.hasCompactSupport range isOpen_Ioo hK
    hc cMin (sub_nonneg.mpr hcMax) hDc bc bdc
  obtain ⟨hV,Lv,lv⟩ := time_cutoff_contDiff_lipschitz hk (η.contDiff.of_le hkTop) η.hasCompactSupport range isOpen_Ioo hK
    hv 0 (mul_nonneg hν (hcMin.trans_le hcMax).le) hDv
    (fun t ht' x => by
      obtain ⟨_,hu,hv'⟩ := hval t (hK ht') x
      simpa only [sub_zero] using hv'.trans (mul_le_mul_of_nonneg_left hu hν)) bdv
  refine ⟨C,V,J,Lc,Lv,isOpen_Ioo,hsub,hJ,?_,?_,hC,?_,lc,?_,?_⟩
  · intro z hz
    simp [C,hOne z.1 hz.1]
  · intro z hz
    simp [V,hOne z.1 hz.1]
  · simpa only [sub_zero,add_zero] using hV
  · simpa only [sub_zero,add_zero] using lv
  · intro z
    by_cases hz : z.1 ∈ tsupport (η : ℝ → ℝ)
    · obtain ⟨hl,hu,hv'⟩ := hval z.1 (hK hz) z.2
      have hle : η z.1 * (c z-cMin) ≤ c z-cMin :=
        mul_le_of_le_one_left (sub_nonneg.mpr hl) η.le_one
      have cGap : η z.1*c z ≤ C z := by dsimp [C]; nlinarith only [mul_nonneg hcMin.le (sub_nonneg.mpr (range z.1).2)]
      refine ⟨by dsimp [C]; linarith [mul_nonneg (range z.1).1 (sub_nonneg.mpr hl)], by dsimp [C]; linarith,?_⟩
      change ‖η z.1 • v z‖ ≤ ν*C z
      rw [norm_smul, Real.norm_of_nonneg (range z.1).1]
      exact (mul_le_mul_of_nonneg_left hv' (range z.1).1).trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left cGap hν)
    · have hz₀ : η z.1 = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [C,V,hz₀,hcMax,mul_nonneg hν hcMin.le]

theorem acoustic_background_window {T a b cMin cMax ν : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (hcMin : 0 < cMin) (hcMax : cMin ≤ cMax) (hν : 0 ≤ ν)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)))
    (hval : ∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x))
    (ht : ∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖)
    (hx : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hB : AntitoneOn B (Ioi 0)) :
    ∃ (C : SpaceTime → ℝ) (V : SpaceTime → Space) (J : Set ℝ) (Lc Lv : ℝ≥0),
      IsOpen J ∧ Icc a b ⊆ J ∧ J ⊆ Ioo 0 T ∧
      EqOn C c (J ×ˢ (univ : Set Space)) ∧ EqOn V v (J ×ˢ (univ : Set Space)) ∧
      ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ V ∧ LipschitzWith Lc C ∧ LipschitzWith Lv V ∧
      ∀ z, cMin ≤ C z ∧ C z ≤ cMax ∧ ‖V z‖ ≤ ν*C z :=
  acoustic_background_window_of_contDiff (by simp) le_rfl ha hab hb hcMin hcMax hν hc hv hval ht hx hB

/-- One choice of smoothing scale works throughout a compact observation window. -/
theorem smoothingKernel_inside_compact {K J : Set ℝ} (hK : IsCompact K) (hJ : IsOpen J) (hsub : K ⊆ J) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ K, KernelTimeInside (smoothingKernel n) t J := by
  obtain ⟨ε,hε,ht⟩ := hK.exists_thickening_subset_open hJ hsub
  filter_upwards [(tendsto_order.mp smoothingRadius_zero).2 ε hε] with n hn t ht' y hy
  rw [(smoothingKernel_properties n).2.2.2.2,mem_closedBall,dist_zero_right] at hy
  apply ht
  apply mem_thickening_iff.mpr
  refine ⟨t,ht',?_⟩
  rw [Real.dist_eq,show t-y.1-t = -y.1 by ring,abs_neg]
  exact (norm_fst_le y).trans_lt (hy.trans_lt hn)

end ChaplyginBlowup.Acoustic
