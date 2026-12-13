import ChaplyginBlowup.ClosedBackgroundSpatialCaps
import ChaplyginBlowup.ClosedSlabDensityNeighborhood

/-! The original closed Sobolev sound speed supplies the positive extension
and the normalized density bound used by the finite-time inverse. -/

noncomputable section

open Set MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-! Compact-time clamping also supplies global qualitative bounds on the extended coefficients. -/

/-- Extend the original sound speed from its closed Sobolev time jets.
The radial gradient budget is required only on the open physical interval.
The extension agrees with the original sound speed also at both endpoints. -/
theorem exists_bounded_closedSobolev_sound_with_radial_density {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (c : ℝ → Space → ℝ) (U V W : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hV : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t))
    (hW : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hc : ∀ t : Icc (0:ℝ) T, Continuous (c t))
    (hRep : ∀ t : Icc (0:ℝ) T, (U [] t : Space → ℝ) =ᵐ[volume] fun x => c t x-1)
    (hMin : ∀ t ∈ Icc (0:ℝ) T, ∀ x, m ≤ c t x)
    {B : ℝ → ℝ} (hBm : Measurable B) (hB : ∀ r, 0 ≤ B r)
    (hRad : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖)
    (hSmall : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤
      ENNReal.ofReal (annularDensityThreshold*m/4)) :
    ∃ (η : ℝ) (C : SpaceTime → ℝ), 0 < η ∧
      (∃ M K : ℝ≥0, ∀ t x, |C (t,x)| ≤ M ∧ ‖fderiv ℝ (fun y => C (t,y)) x‖ ≤ K) ∧ Continuous C ∧
      EqOn C (Function.uncurry c) (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ContDiffOn ℝ 2 C (Ioo (-η) (T+η) ×ˢ (univ : Set Space)) ∧
      (∀ t, ContDiff ℝ ∞ (fun x => C (t,x))) ∧
      (∀ z, m/2 ≤ C z) ∧
      ∀ t x, |relativeDensity (fun y => (C (t,y))⁻¹) x| ≤ annularDensityThreshold := by
  obtain ⟨F,G,H,hFG,hRate,hSlice,hJoint,hWord⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  let g (t : ℝ) := F [] t + BoundedContinuousFunction.const Space (1:ℝ)
  have hg : Continuous g :=
    (continuous_iff_continuousAt.mpr (fun t => ((hRate [] t).1).continuousAt)).add continuous_const
  have hgJoint : ContDiff ℝ 2 (fun z : SpaceTime => g z.1 z.2) :=
    (hJoint []).add contDiff_const
  have hgSlice (t : ℝ) : ContDiff ℝ ∞ (fun x => g t x) := ((hSlice [] t).1).add contDiff_const
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) : (g t : Space → ℝ) = c t := by
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    have he := Measure.eq_of_ae_eq (((hFG [] s).1).symm.trans (hRep s))
      (F [] s).continuous ((hc s).sub continuous_const)
    funext x
    change F [] t x+1 = c t x
    exact (congrArg (fun q : ℝ => q+1) (congrFun he x)).trans (sub_add_cancel _ _)
  have hgMin (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : m ≤ g t x := by
    rw [show g t x = c t x from congrFun (hEq t ht) x]
    exact hMin t ht x
  have hgRad (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      ‖fderiv ℝ (g t : Space → ℝ) x‖ ≤ B ‖x‖ := by
    have hD : Continuous (fun s : ℝ => fderiv ℝ (g s : Space → ℝ) x) :=
      (ContDiff.fderiv (f := fun s y => g s y) hgJoint (g := fun _ : ℝ => x)
        (contDiff_const (n := (1:ℕ∞ω))) (by norm_num)).continuous
    have hi : Ioo 0 T ⊆ {s : ℝ | ‖fderiv ℝ (g s : Space → ℝ) x‖ ≤ B ‖x‖} := by
      intro s hs
      change ‖fderiv ℝ (g s : Space → ℝ) x‖ ≤ B ‖x‖
      rw [hEq s (Ioo_subset_Icc_self hs)]
      exact hRad s hs x
    have hall := closure_minimal hi (isClosed_le hD.norm continuous_const)
    rw [closure_Ioo hT.ne] at hall
    exact hall ht
  obtain ⟨η,C,hη,hC,hAgree,hSmooth,hSlices,hLower,hDensity⟩ :=
    exists_global_sound_extension_with_density_bound hT.le hm g hg hgJoint hgSlice hgMin hBm hB hgRad hSmall
  let J := Icc (-η) (T+η)
  have hEnds : -η ≤ T+η := by linarith
  let clamp (t : ℝ) : J := projIcc (-η) (T+η) hEnds t
  let C' (z : SpaceTime) := C (clamp z.1,z.2)
  have heJ (z : SpaceTime) (hz : z.1 ∈ J) : C' z = C z := by
    dsimp only [C',clamp]
    rw [projIcc_of_mem hEnds hz]
  have hSJ (z : SpaceTime) (hz : z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space)) : z.1 ∈ J :=
    ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  obtain ⟨M,K,hCaps⟩ := exists_compact_time_spatial_caps F
    (fun l => continuous_iff_continuousAt.mpr fun t => ((hRate l t).1).continuousAt) hWord (-η) (T+η)
  refine ⟨η,C',hη,?_,hC.comp ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd),
    fun z hz => (heJ z (hSJ z hz)).trans ((hAgree ⟨hSJ z hz,mem_univ _⟩).trans (congrFun (hEq z.1 hz.1) z.2)),
    hSmooth.congr (fun z hz => heJ z (Ioo_subset_Icc_self hz.1)),
    fun t => hSlices (clamp t),fun z => hLower (clamp z.1,z.2),fun t x => hDensity (clamp t) x⟩
  refine ⟨M+1,K,?_⟩
  intro t x
  let s := clamp t
  have he : (fun y => C' (t,y)) = fun y => F [] s y+1 := funext fun y =>
    hAgree (show ((s:ℝ),y) ∈ J ×ˢ (univ : Set Space) from ⟨s.property,mem_univ _⟩)
  obtain ⟨hVal,hDer⟩ := hCaps s s.property x
  refine ⟨?_,?_⟩
  · rw [congrFun he x,← Real.norm_eq_abs]
    exact (norm_add_le _ _).trans (by simpa using add_le_add hVal (le_refl ‖(1:ℝ)‖))
  · rw [he,fderiv_add_const]
    exact hDer

/-- Extend the original sound speed from its closed Sobolev time jets.
The radial gradient budget is required only on the open physical interval.
The extension agrees with the original sound speed also at both endpoints. -/
theorem exists_closedSobolev_sound_with_radial_density {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (c : ℝ → Space → ℝ) (U V W : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hV : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t))
    (hW : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hc : ∀ t : Icc (0:ℝ) T, Continuous (c t))
    (hRep : ∀ t : Icc (0:ℝ) T, (U [] t : Space → ℝ) =ᵐ[volume] fun x => c t x-1)
    (hMin : ∀ t ∈ Icc (0:ℝ) T, ∀ x, m ≤ c t x)
    {B : ℝ → ℝ} (hBm : Measurable B) (hB : ∀ r, 0 ≤ B r)
    (hRad : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖)
    (hSmall : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤
      ENNReal.ofReal (annularDensityThreshold*m/4)) :
    ∃ (η : ℝ) (C : SpaceTime → ℝ), 0 < η ∧ Continuous C ∧
      EqOn C (Function.uncurry c) (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ContDiffOn ℝ 2 C (Ioo (-η) (T+η) ×ˢ (univ : Set Space)) ∧
      (∀ t, ContDiff ℝ ∞ (fun x => C (t,x))) ∧
      (∀ z, m/2 ≤ C z) ∧
      ∀ t x, |relativeDensity (fun y => (C (t,y))⁻¹) x| ≤ annularDensityThreshold := by
  obtain ⟨η,C,hη,_,h⟩ := exists_bounded_closedSobolev_sound_with_radial_density hT hm c U V W
    hU hV hW hUV hVW hc hRep hMin hBm hB hRad hSmall
  exact ⟨η,C,hη,h⟩

end ChaplyginBlowup.Acoustic
