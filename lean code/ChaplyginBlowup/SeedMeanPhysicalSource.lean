import ChaplyginBlowup.SeedPositiveTimeTrace
import ChaplyginBlowup.CompactSmoothL2Jets
import ChaplyginBlowup.SymmetricSlabGevreyWordNorm
import ChaplyginBlowup.SeedGevreySpatialShift

/-! Take the genuine closed Hilbert traces of a smooth mean source
and of its rectilinear time derivative. Compact support is used for
continuity, while the quantitative bounds use the source's own norms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 9200000 in
theorem exists_slabSource_coordinateTraces {T : ℝ} (hT : 0 < T)
    {K : Set Space} (hK : IsCompact K) {G : SpaceTime → AcousticFibre} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ G S → (∀ t ∈ I, ∀ x ∉ K, G (t,x) = 0) →
      let D := soundSlabTimeJet S G 1
      ∃ F Fd : Word → Trace T H,
        (∀ l (t : I), (F l t : Space → AcousticFibre) =ᵐ[volume]
          orderedDerivative (l.map axis) (fun x => G (t,x))) ∧
        (∀ l (t : I), (Fd l t : Space → AcousticFibre) =ᵐ[volume]
          orderedDerivative (l.map axis) (fun x => D (t,x))) ∧
        (∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t)) ∧
        (∀ t l i, IsSpatialWeakDerivative (axis i) (Fd l t) (Fd (i::l) t)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (F [])) (Fd [] t) I t := by
  intro I S hG hSupport D
  have hD : ContDiffOn ℝ ∞ D S := soundSlabTimeJet_smoothOn hT hG 1
  have hD₀ (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : D (t,x) = 0 := by
    have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
    have hNx : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx)
    have hNear : ∀ᶠ q : SpaceTime in 𝓝[S] (t,x), q.2 ∉ K :=
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.continuousAt (x := (t,x))).preimage_mem_nhds hNx)
    have he : G =ᶠ[𝓝[S] (t,x)] fun _ => (0:AcousticFibre) := by
      filter_upwards [self_mem_nhdsWithin,hNear] with q hq hqo
      exact hSupport q.1 hq.1 q.2 hqo
    change fderivWithin ℝ G S (t,x) (1,0) = _
    rw [he.fderivWithin_eq_of_mem hz,fderivWithin_const_apply,zero_apply]
  have hEach (P : SpaceTime → AcousticFibre) (hP : ContDiffOn ℝ ∞ P S)
      (hP₀ : ∀ t ∈ I, ∀ x ∉ K, P (t,x) = 0) :
      ∃ F : Word → Trace T H,
        (∀ l (t : I), (F l t : Space → AcousticFibre) =ᵐ[volume]
          orderedDerivative (l.map axis) (fun x => P (t,x))) ∧
        ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t) := by
    have hOne (l : Word) :
        ∃ V : Trace T H, ∀ t : I, (V t : Space → AcousticFibre) =ᵐ[volume]
          orderedDerivative (l.map axis) (fun x => P (t,x)) := by
      let Y := classicalSoundJet S P l
      have hY : ContDiffOn ℝ ∞ Y S := orderedDerivativeWithin_contDiffOn
        ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hP _
      have hSlice (t : I) (x : Space) : Y (t,x) =
          orderedDerivative (l.map axis) (fun y => P (t,y)) x :=
        classicalSoundJet_eq_slice (uniqueDiffOn_Icc hT) hP t.property x l
      have hZero (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : Y (t,x) = 0 := by
        have hEq : EqOn (fun y => P (t,y)) (fun _ => (0:AcousticFibre)) Kᶜ :=
          fun y hy => hP₀ t ht y hy
        rw [show Y (t,x) = _ from hSlice ⟨t,ht⟩ x,
          orderedDerivative_congr hK.isClosed.isOpen_compl _ hEq hx]
        cases l with
        | nil => rfl
        | cons i l =>
          rw [orderedDerivative_const_nonempty (0:AcousticFibre) _ (by simp)]
          rfl
      obtain ⟨V,hV⟩ := exists_continuousL2Trace_of_compact_support hK hY.continuousOn hZero
      exact ⟨V,fun t => (hV t).trans (Eventually.of_forall (hSlice t))⟩
    choose F hF using hOne
    refine ⟨F,hF,?_⟩
    intro t l i
    let φ : SpatialTest AcousticFibre := ⟨fun x => P (t,x),
      contDiffOn_univ.mp (hP.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩)),
      hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
        (fun x hx => by by_contra h; exact hx (hP₀ t t.property x h)) hK.isClosed),
      fun _ _ => trivial⟩
    have he (w : Word) : F w t = spatialTestL2 (spatialTestJet φ (w.map axis)) := by
      apply Lp.ext
      have hφ := spatialTestL2_ae (spatialTestJet φ (w.map axis))
      rw [spatialTestJet_coe] at hφ
      exact (hF w t).trans hφ.symm
    rw [he l,he (i::l)]
    exact spatialTestJet_hasWeakDerivative φ (l.map axis) (axis i)
  obtain ⟨F,hF,hFw⟩ := hEach G hG hSupport
  obtain ⟨Fd,hFd,hFdw⟩ := hEach D hD hD₀
  refine ⟨F,Fd,hF,hFd,hFw,hFdw,?_⟩
  intro t
  have hdt (r : ℝ) (hr : r ∈ I) (x : Space) :
      HasDerivWithinAt (fun s => G (s,x)) (D (r,x)) I r := by
    have hIn : MapsTo (fun s : ℝ => (s,x)) I S := fun s hs => ⟨hs,mem_univ x⟩
    have hL : HasFDerivWithinAt (fun s : ℝ => (s,x)) (inl ℝ ℝ Space) I r :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) r x).hasFDerivWithinAt
    exact ((hG.differentiableOn (by simp) (r,x) ⟨hr,mem_univ x⟩).hasFDerivWithinAt.comp r hL hIn).hasDerivWithinAt
  have hRep (P : SpaceTime → AcousticFibre) (V : Word → Trace T H)
      (hV : ∀ l (t : I), (V l t : Space → AcousticFibre) =ᵐ[volume]
        orderedDerivative (l.map axis) (fun x => P (t,x))) (r : ℝ) (hr : r ∈ I) :
      ((traceExtension hT.le (V []) r : H) : Space → AcousticFibre) =ᵐ[volume] fun x => P (r,x) := by
    simpa only [traceExtension,projIcc_of_mem hT.le hr,List.map_nil,orderedDerivative] using hV [] ⟨r,hr⟩
  have ht : traceExtension hT.le (Fd []) t = Fd [] t := by
    simp only [traceExtension,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  rw [← ht]
  exact spatialL2_hasDerivWithinAt_of_common_support hK (hD.continuousOn.mono
    (prod_mono Subset.rfl (subset_univ _))) hdt
    (fun r hr x hx => ⟨hSupport r hr x hx,hD₀ r hr x hx⟩)
    (hRep G F hF) (hRep D Fd hFd) t.property

theorem spatialGevreyL2_of_seedWordPartial {r C : ℝ} (hr : 0 < r)
    (f : Space → AcousticFibre) (U : Word → H)
    (hRep : ∀ l, (U l : Space → AcousticFibre) =ᵐ[volume] orderedDerivative (l.map axis) f)
    (hBudget : ∀ N, seedWordPartial r N U ≤ C) :
    SpatialGevreyL2 f C r⁻¹ := by
  intro l D
  have hMem := (Lp.memLp (U l)).ae_eq (hRep l)
  have hEq : ‖U l‖ = lpNorm D 2 volume := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep l),toReal_eLpNorm hMem.1]
  refine ⟨hMem,?_⟩
  rw [← hEq]
  exact (le_div_weight_of_seedWordPartial hr l U (hBudget l.length)).trans_eq (by
    unfold seedGevreyWeight
    rw [div_div_eq_mul_div,div_eq_mul_inv,← inv_pow]
    ring)

end ChaplyginBlowup.Seed
