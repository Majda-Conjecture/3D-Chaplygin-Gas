import ChaplyginBlowup.SeedPositiveTimeRecursion
import ChaplyginBlowup.CompactL2Curve
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.TimeSobolevTrace

/-! Higher positive time derivatives have the spatial traces of the
same smooth flow. A fixed support ball for each solution is enough for
continuity, with no size estimate taken from the volume of that ball. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev TimeSobolev

theorem exists_continuousL2Trace_of_compact_support {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {K : Set Space} (hK : IsCompact K) {f : SpaceTime → E}
    (hF : ContinuousOn f (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hZ : ∀ t ∈ Icc 0 T, ∀ x ∉ K, f (t,x) = 0) :
    ∃ V : Trace T (Lp E 2 (volume : Measure Space)), ∀ t : Icc (0:ℝ) T,
      (V t : Space → E) =ᵐ[volume] fun x => f (t,x) := by
  let I := Icc (0:ℝ) T
  have hMem (t : I) : MemLp (fun x => f (t,x)) 2 (volume : Measure Space) := by
    have hC : Continuous (fun x => f (t,x)) :=
      continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    apply hC.memLp_of_hasCompactSupport
    exact hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra h; exact hx (hZ t t.property x h)) hK.isClosed)
  let U (t : I) := (hMem t).toLp (fun x => f (t,x))
  let L (t : ℝ) := if h : t ∈ I then U ⟨t,h⟩ else 0
  have hL (t : ℝ) (ht : t ∈ I) : (L t : Space → E) =ᵐ[volume] fun x => f (t,x) := by
    rw [show L t = U ⟨t,ht⟩ from dif_pos ht]
    exact (hMem ⟨t,ht⟩).coeFn_toLp
  have hC := continuousOn_spatialL2_of_common_support isCompact_Icc hK
    (hF.mono (prod_mono Subset.rfl (subset_univ _))) hZ hL
  have he : (I.domRestrict L) = U := funext fun t => dif_pos t.property
  refine ⟨⟨U,he ▸ continuousOn_iff_continuous_domRestrict.mp hC⟩,fun t => (hMem t).coeFn_toLp⟩

theorem soundSlabTimeJet_const_outside {T : ℝ} {K : Set Space} (hK : IsClosed K)
    {Z : SpaceTime → AcousticFibre}
    (hZ : ∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, Z (t,x) = soundRest) :
    ∀ n, ∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K,
      soundSlabTimeJet (Icc (0:ℝ) T ×ˢ (univ : Set Space)) Z n (t,x) =
        if n = 0 then soundRest else 0 := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  intro n
  induction n with
  | zero =>
    intro t ht x hx
    exact hZ t ht x hx
  | succ n ih =>
    intro t ht x hx
    have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
    have hNx : Kᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx)
    have hNear : ∀ᶠ p : SpaceTime in 𝓝[S] (t,x), p.2 ∉ K :=
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.continuousAt (x := (t,x))).preimage_mem_nhds hNx)
    have he : soundSlabTimeJet S Z n =ᶠ[𝓝[S] (t,x)]
        fun _ => if n=0 then soundRest else 0 := by
      filter_upwards [self_mem_nhdsWithin,hNear] with z hs hz'
      exact ih z.1 hs.1 z.2 hz'
    change fderivWithin ℝ (soundSlabTimeJet S Z n) S (t,x) (1,0) = _
    rw [he.fderivWithin_eq_of_mem hz]
    simp only [fderivWithin_const_apply,zero_apply,Nat.succ_ne_zero,if_false]

set_option maxHeartbeats 11500000 in
theorem exists_soundSlabTimeJet_L2_traces {T : ℝ} (hT : 0 < T)
    {K : Set Space} (hK : IsCompact K) {Z : SpaceTime → AcousticFibre} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ Z S →
    (∀ t ∈ I, ∀ x ∉ K, Z (t,x) = soundRest) →
    ∀ k : ℕ, 0 < k →
      ∃ V : List (Fin 3) → Trace T (HilbertSpatialL2 AcousticFibre),
        ∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume]
          orderedDerivative (l.map axis) (fun x => soundSlabTimeJet S Z k (t,x)) := by
  intro I S hZ hSupport k hk
  let W := soundSlabTimeJet S Z k
  have hW : ContDiffOn ℝ ∞ W S := soundSlabTimeJet_smoothOn hT hZ k
  have hW₀ (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : W (t,x) = 0 := by
    simpa only [W,Nat.ne_of_gt hk,if_false] using soundSlabTimeJet_const_outside hK.isClosed hSupport k t ht x hx
  have hEach (l : List (Fin 3)) :
      ∃ V : Trace T (HilbertSpatialL2 AcousticFibre), ∀ t : I,
        (V t : Space → AcousticFibre) =ᵐ[volume] orderedDerivative (l.map axis) (fun x => W (t,x)) := by
    let Y := classicalSoundJet S W l
    have hY : ContDiffOn ℝ ∞ Y S := orderedDerivativeWithin_contDiffOn
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hW _
    have hWslice (t : ℝ) (ht : t ∈ I) (x : Space) :
        Y (t,x) = orderedDerivative (l.map axis) (fun y => W (t,y)) x :=
      classicalSoundJet_eq_slice (uniqueDiffOn_Icc hT) hW ht x l
    have hY₀ (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : Y (t,x) = 0 := by
      rw [hWslice t ht x]
      have hZero : EqOn (fun y => W (t,y)) (fun _ => (0:AcousticFibre)) Kᶜ :=
        fun y hy => hW₀ t ht y hy
      rw [orderedDerivative_congr hK.isClosed.isOpen_compl (l.map axis) hZero hx]
      cases l with
      | nil => rfl
      | cons i l =>
        rw [orderedDerivative_const_nonempty (0:AcousticFibre) _ (by simp)]
        rfl
    obtain ⟨V,hV⟩ := exists_continuousL2Trace_of_compact_support hK hY.continuousOn hY₀
    exact ⟨V,fun t => (hV t).trans (Eventually.of_forall (hWslice t t.property))⟩
  choose V hV using hEach
  exact ⟨V,hV⟩

end ChaplyginBlowup.Seed
