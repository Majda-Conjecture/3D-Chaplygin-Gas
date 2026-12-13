import ChaplyginBlowup.SeedGevreySpatialLinear
import ChaplyginBlowup.SeedFixedHistoryBaseTimeGrades

/-! Reassemble the two physical Mach grades as the actual Hilbert-valued
forcing in the mean equation, also for the source differentiated in time. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem meanFibre_time_grade_of_components {T R A B : ℝ} (hT : 0 < T) (n : ℕ)
    (t : Icc (0:ℝ) T) (F : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d := List.replicate n ((1,0):SpaceTime)
    let L := soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)
    let P := soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)
    ContDiffOn ℝ ∞ F S →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (F z).fst) (t,x)) A R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (F z).snd) (t,x)) B R →
    SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) n (t,x)) (‖L‖*A+‖P‖*B) R := by
  intro S d L P hF ga gb
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let v (x : Space) := orderedDerivativeWithin S d (fun z => (F z).fst) (t,x)
  let c (x : Space) := orderedDerivativeWithin S d (fun z => (F z).snd) (t,x)
  have sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : SpaceTime → E}
      (hg : ContDiffOn ℝ ∞ g S) : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S d g (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hS hg d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have sv : ContDiff ℝ ∞ v := sm hF.fst
  have sc : ContDiff ℝ ∞ c := sm hF.snd
  have read (x : Space) : soundSlabTimeJet S (soundFibreEquiv ∘ F) n (t,x) = L (v x)+P (c x) := by
    have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    let j := orderedDerivativeWithin S d F (t,x)
    have gv : v x = j.fst := orderedDerivativeWithin_map hS hF (fst ℝ Space ℝ) d here
    have gc : c x = j.snd := orderedDerivativeWithin_map hS hF (snd ℝ Space ℝ) d here
    change orderedDerivativeWithin S d (soundFibreEquiv.toContinuousLinearMap ∘ F) (t,x) = _
    rw [orderedDerivativeWithin_map hS hF soundFibreEquiv.toContinuousLinearMap d here,gv,gc]
    change soundFibreEquiv j = soundFibreEquiv (j.fst,0)+soundFibreEquiv (0,j.snd)
    rw [← map_add]; congr 1; simp
  simp_rw [read]
  exact (ga.postcomp sv L).add (L.contDiff.comp sv) (P.contDiff.comp sc) (gb.postcomp sc P)

end ChaplyginBlowup.Seed
