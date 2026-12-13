import ChaplyginBlowup.RayAmplitudePathSmooth
import ChaplyginBlowup.ClosedSlabTraceCurrying

/-! A smooth initial label trace makes the existing homogeneous ray
amplitude jointly smooth through both faces of its closed time window. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Ray
open TimeSobolev Acoustic

set_option maxHeartbeats 14500000 in
theorem closed_amplitude_contDiffOn_of_initial_label {T : ℝ} (hT : 0 < T)
    (M : SpaceTime → Space →L[ℝ] Space) (m : SpaceTime → Space) (u : Space → ℝ → Space) :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ M slab → ContDiffOn ℝ ∞ m slab →
    (∀ x ∈ slab, m x ≠ 0) → ContDiff ℝ ∞ (fun a => u a 0) →
    (∀ a (t : I), HasDerivWithinAt (u a) (amplitudeRhs (M (t,a)) (m (t,a)) (u a t)) I t) →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => u z.2 z.1) slab := by
  intro I slab hm hNormal nonzero initial rate
  obtain ⟨A,hA,readA⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ M hm
  obtain ⟨n,hn,readN⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ m hNormal
  let U (a : Space) : Trace T Space :=
    ⟨fun t => u a t,(show ContinuousOn (u a) I from fun t ht => (rate a ⟨t,ht⟩).continuousWithinAt).domRestrict⟩
  have readU (a : Space) : EqOn (traceExtension hT.le (U a)) (u a) I := by
    intro t ht
    rw [traceExtension,projIcc_of_mem hT.le ht]
    rfl
  have dU (a : Space) (t : I) : HasDerivWithinAt (traceExtension hT.le (U a))
      (amplitudeRhs (A a t) (n a t) (U a t)+(0 : Trace T Space) t) I (t:ℝ) := by
    rw [readA a (mem_univ _) t,readN a (mem_univ _) t,ContinuousMap.zero_apply,add_zero]
    exact (rate a t).congr_of_mem (readU a) t.property
  have smoothA : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (A z.2) z.1) slab := by
    refine hm.congr (fun p hp => ?_)
    rw [traceExtension,projIcc_of_mem hT.le hp.1]
    exact readA p.2 (mem_univ _) ⟨p.1,hp.1⟩
  have smoothN : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (n z.2) z.1) slab := by
    refine hNormal.congr (fun p hp => ?_)
    rw [traceExtension,projIcc_of_mem hT.le hp.1]
    exact readN p.2 (mem_univ _) ⟨p.1,hp.1⟩
  have smoothU := amplitudePath_smoothOn hT (contDiffOn_univ.mp hA) (contDiffOn_univ.mp hn)
    (fun a t => by rw [readN a (mem_univ _) t]; exact nonzero (t,a) ⟨t.property,mem_univ _⟩)
    initial (F := fun _ => 0) contDiff_const (fun _ => rfl) dU smoothA smoothN
    (by simpa only [traceExtension,ContinuousMap.zero_apply] using
      (contDiffOn_const (c := (0:Space)) (s := slab)))
  exact smoothU.congr (fun p hp => (readU p.2 hp.1).symm)

end ChaplyginBlowup.Ray
