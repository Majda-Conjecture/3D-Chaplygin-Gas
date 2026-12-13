import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.SoundTraceCoordinates
import ChaplyginBlowup.SmoothBilinearSobolev
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! Recover physical scalar and vector Sobolev derivatives of a component
of the same acoustic state, including the spatial differential. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 4800000 in
theorem soundProjected_coordinateJet_l2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AcousticFibre →L[ℝ] E)
    (Z : List (Fin 3) → Space → AcousticFibre) (V : List (Fin 3) → H)
    (hZ : ∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (hV : ∀ l, (V l : Space → AcousticFibre) =ᵐ[volume] Z l)
    (l : List (Fin 3)) :
    let D := orderedDerivative (l.map axis) (P ∘ Z [])
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ ‖P‖*‖V l‖ := by
  intro D
  have hRep := soundSpatialJets_eq_orderedDerivative Z hZ l
  have hMem : MemLp (Z l) 2 (volume : Measure Space) := (Lp.memLp (V l)).ae_eq (hV l)
  have hNorm : lpNorm (Z l) 2 volume = ‖V l‖ := by
    rw [← toReal_eLpNorm hMem.1, ← eLpNorm_congr_ae (hV l), Lp.norm_def]
  have h := orderedDerivative_linearLp P (soundSpatialJets_contDiff Z hZ []) (l.map axis)
    (hRep ▸ hMem)
  refine ⟨h.1, ?_⟩
  rw [hRep] at hNorm
  exact h.2.trans_eq (congrArg (‖P‖ * ·) hNorm)

set_option maxHeartbeats 7200000 in
theorem soundProjected_spatialDifferentialJet_l2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AcousticFibre →L[ℝ] E) (a : E)
    (Z : List (Fin 3) → Space → AcousticFibre) (V : List (Fin 3) → H)
    (hZ : ∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (hV : ∀ l, (V l : Space → AcousticFibre) =ᵐ[volume] Z l)
    (l : List (Fin 3)) :
    let D := orderedDerivative (l.map axis) (fderiv ℝ (fun x => a+P (Z [] x)))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ ‖P‖*∑ i : Fin 3, ‖V (l++[i])‖ := by
  intro D
  let f (x : Space) := a+P (Z [] x)
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (P.contDiff.comp (soundSpatialJets_contDiff Z hZ []))
  have hD : ContDiff ℝ ∞ D := contDiffOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ _ (hf.fderiv_right (m := ∞) (by simp)).contDiffOn)
  have hAxis (i : Fin 3) (x : Space) : D x (axis i) = P (Z (l++[i]) x) := by
    let L : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (axis i)
    have he : L ∘ fderiv ℝ f = P ∘ Z [i] := by
      funext y
      change fderiv ℝ f y (axis i) = P (Z [i] y)
      change fderiv ℝ (fun y => a+P (Z [] y)) y (axis i) = _
      rw [soundTrace_projected_fderiv P Z hZ, comp_apply, soundSpatialDifferential_axis]
    have hL := orderedDerivative_map isOpen_univ (l.map axis) L
      (hf.fderiv_right (m := ∞) (by simp)).contDiffOn (mem_univ x)
    change orderedDerivative (l.map axis) (L ∘ fderiv ℝ f) x = D x (axis i) at hL
    rw [he] at hL
    rw [← hL, orderedDerivative_map isOpen_univ (l.map axis) P
      (soundSpatialJets_contDiff Z hZ [i]).contDiffOn (mem_univ x)]
    have hTail := soundSpatialJets_eq_orderedDerivative (fun j => Z (j++[i]))
      (fun j y => hZ (j++[i]) y) l
    exact congrArg (fun g : Space → AcousticFibre => P (g x)) hTail.symm
  let G (i : Fin 3) (x : Space) := ‖P (Z (l++[i]) x)‖
  have hP (i : Fin 3) : MemLp (P ∘ Z (l++[i])) 2 (volume : Measure Space) ∧
      lpNorm (P ∘ Z (l++[i])) 2 volume ≤ ‖P‖*‖V (l++[i])‖ := by
    have h := soundProjected_coordinateJet_l2 P Z V hZ hV (l++[i])
    have he : orderedDerivative ((l++[i]).map axis) (P ∘ Z []) = P ∘ Z (l++[i]) := by
      funext y
      rw [orderedDerivative_map isOpen_univ _ P
        (soundSpatialJets_contDiff Z hZ []).contDiffOn (mem_univ y),
        ← soundSpatialJets_eq_orderedDerivative Z hZ]
    simpa only [he] using h
  have hG (i : Fin 3) : MemLp (G i) 2 (volume : Measure Space) := (hP i).1.norm
  have hBound (x : Space) : ‖D x‖ ≤ (∑ i : Fin 3, G i) x := by
    simpa only [Finset.sum_apply,hAxis,G] using opNorm_le_sum_axis (D x)
  have hSum := memLp_finsetSum' Finset.univ (fun i _ => hG i)
  refine ⟨hSum.mono hD.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => (hBound x).trans (le_abs_self _)), ?_⟩
  refine (lpNorm_mono_real hSum hBound).trans ((lpNorm_sum_le (fun i _ => hG i) (by norm_num)).trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hNorm : lpNorm (G i) 2 volume = lpNorm (P ∘ Z (l++[i])) 2 volume := by
    change lpNorm (fun x => ‖(P ∘ Z (l++[i])) x‖) 2 volume = _
    exact lpNorm_norm (hP i).1.1 2
  rw [hNorm]
  exact (hP i).2

end ChaplyginBlowup.Acoustic
