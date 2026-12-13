import ChaplyginBlowup.OuterCentralVorticityEquation
import ChaplyginBlowup.OuterReferencePeak

/-! Nonzero initial vorticity of the reference solution. A stationary center
and an unbounded sequence of later curls force its initial curl to be nonzero. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup

private theorem curl_zero_iff_symmetric_axes (v : Space → Space) (x : Space) :
    curl v x = 0 ↔ ∀ i k : Fin 3, fderiv ℝ v x (axis i) k = fderiv ℝ v x (axis k) i := by
  constructor
  · intro h i k
    have ha : fderiv ℝ v x (axis 1) 2-fderiv ℝ v x (axis 2) 1 = 0 :=
      congrArg (fun z : Space => z 0) h
    have hb : fderiv ℝ v x (axis 2) 0-fderiv ℝ v x (axis 0) 2 = 0 :=
      congrArg (fun z : Space => z 1) h
    have hc : fderiv ℝ v x (axis 0) 1-fderiv ℝ v x (axis 1) 0 = 0 :=
      congrArg (fun z : Space => z 2) h
    fin_cases i <;> fin_cases k <;> first
      | rfl | exact sub_eq_zero.mp ha | exact (sub_eq_zero.mp ha).symm
      | exact sub_eq_zero.mp hb | exact (sub_eq_zero.mp hb).symm
      | exact sub_eq_zero.mp hc | exact (sub_eq_zero.mp hc).symm
  · intro h
    apply PiLp.ext
    intro i
    fin_cases i
    · exact sub_eq_zero.mpr (h 1 2)
    · exact sub_eq_zero.mpr (h 2 0)
    · exact sub_eq_zero.mpr (h 0 1)

open Acoustic

/-- On any compact subinterval before the terminal time, zero initial curl
at a stationary center stays zero. The estimate uses only the local velocity
gradient of the same smooth Euler solution. -/
theorem SolvesOn.curl_center_eq_zero_of_initial {u : Flow} {T t : ℝ} (hu : SolvesOn u T)
    (ht : t ∈ Ico 0 T) (hCenter : ∀ s ∈ Ico 0 T, u.v s 0 = 0)
    (h₀ : curl (u.v 0) 0 = 0) : curl (u.v t) 0 = 0 := by
  let S := Ico (0:ℝ) T ×ˢ (univ : Set Space)
  let U := flowSoundField u
  let Z := classicalSoundJet S U
  let J (s : ℝ) (l : List (Fin 3)) := Z l (s,0)
  let A (s : ℝ) : OuterVelocityMatrix := fun i k => (J s [i]).snd k
  let W (s : ℝ) : OuterVelocityMatrix := fun i k => A s i k-A s k i
  let W' (s : ℝ) := outerSkewRate (A s) (W s)
  let I := Icc (0:ℝ) t
  have htS {s : ℝ} (hs : s ∈ I) : s ∈ Ico 0 T := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hU := flowSoundField_contDiffOn hu
  have hD (s : ℝ) (hs : s ∈ I) (l : List (Fin 3)) :
      HasFDerivWithinAt (Z l) (soundJetDifferential l (J s)) S (s,0) :=
    hasFDerivWithinAt_classicalSoundJet hu.positiveTime hU (flowSoundField_equation hu) l _
      ⟨htS hs,mem_univ _⟩
  have hAxis (s : ℝ) (hs : s ∈ I) (i k : Fin 3) :
      A s i k = fderiv ℝ (u.v s) 0 (axis i) k :=
    congrArg (fun y : Space => y k) (outerReferenceFlow_velocity_axis (htS hs) Z (hD s hs []) i).symm
  have hHess (s : ℝ) (hs : s ∈ I) (i k : Fin 3) : (J s [i,k]).fst = (J s [k,i]).fst := by
    have hf := hU.comp_contDiff (show ContDiff ℝ ∞ (fun x : Space => (s,x)) from
      contDiff_const.prodMk contDiff_id) (fun _ => ⟨htS hs,mem_univ _⟩)
    have hSlice (l : List (Fin 3)) := classicalSoundJet_eq_slice (uniqueDiffOn_Ico 0 T) hU
      (htS hs) (0:Space) l
    apply congrArg WithLp.fst
    change classicalSoundJet S U [i,k] (s,0) = classicalSoundJet S U [k,i] (s,0)
    rw [hSlice,hSlice]
    exact directional_comm isOpen_univ (axis i) (axis k) hf.contDiffOn (mem_univ _)
  have hTime (s : ℝ) (hs : s ∈ I) (l : List (Fin 3)) :
      HasDerivWithinAt (fun a => J a l) (soundPhysicalRHS l (J s)) I s := by
    have h := (hD s hs l).comp s (hasFDerivAt_prodMk_left s (0:Space)).hasFDerivWithinAt
      (show MapsTo (fun a : ℝ => (a,(0:Space))) I S from fun _ ha => ⟨htS ha,mem_univ _⟩)
    simpa [J,soundJetDifferential,Function.comp_def] using h.hasDerivWithinAt
  have hEntry (s : ℝ) (hs : s ∈ I) (i k : Fin 3) :
      HasDerivWithinAt (fun a => A a i k) ((soundPhysicalRHS [i] (J s)).snd k) I s :=
    ((EuclideanSpace.proj k).comp (WithLp.sndL 2 ℝ ℝ Space)).hasFDerivAt.comp_hasDerivWithinAt s
      (hTime s hs [i])
  have hWd (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt W (W' s) I s := by
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun k => ?_
    have h := (hEntry s hs i k).sub (hEntry s hs k i)
    rw [soundPhysicalRHS_central_skew (J s) (hCenter s (htS hs)) (hHess s hs)] at h
    exact h
  have hAc : ContinuousOn A I := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun k s hs =>
    (hEntry s hs i k).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  have hW₀ : W 0 = 0 := by
    ext i k
    exact sub_eq_zero.mpr ((hAxis 0 ⟨le_rfl,ht.1⟩ i k).trans
      (((curl_zero_iff_symmetric_axes _ _).mp h₀ i k).trans (hAxis 0 ⟨le_rfl,ht.1⟩ k i).symm))
  have hZero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 6*K)
    (fun s hs => (hWd s hs).continuousWithinAt)
    (fun s hs => (hWd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    hW₀ (fun s hs => (norm_outerSkewRate_le (A s) (W s)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK s (Ico_subset_Icc_self hs))
        (by norm_num : (0:ℝ) ≤ 6)) (norm_nonneg _))) t ⟨ht.1,le_rfl⟩
  apply (curl_zero_iff_symmetric_axes _ _).mpr
  intro i k
  rw [← hAxis t ⟨ht.1,le_rfl⟩ i k,← hAxis t ⟨ht.1,le_rfl⟩ k i]
  exact sub_eq_zero.mp (congrArg (fun M : OuterVelocityMatrix => M i k) hZero)

/-- The vortical initial-data condition follows from the actual center
trajectory and the peaks of the very same reference solution. -/
theorem SolvesOn.initial_curl_ne_zero_of_center_blowup {u : Flow} {T : ℝ} (hu : SolvesOn u T)
    (hCenter : ∀ t ∈ Ico 0 T, u.v t 0 = 0) (hBlow : OriginBlowup u T) :
    curl u.trace.v 0 ≠ 0 := by
  intro h₀
  obtain ⟨t,ht,hPeak⟩ := hBlow 1 zero_lt_one 0 ⟨le_rfl,hu.positiveTime⟩
  rw [hu.curl_center_eq_zero_of_initial ⟨ht.1.le,ht.2⟩ hCenter h₀,norm_zero] at hPeak
  exact (by norm_num : ¬ (1:ℝ) < 0) hPeak

end ChaplyginBlowup
