import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.SoundTraceCoordinates
import ChaplyginBlowup.NewtonianPoisson

/-! The gradient of sound speed and divergence of velocity are continuous
Hilbert paths given by the Cartesian derivatives of the same state. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open Newtonian TimeSobolev

private theorem exists_soundSpatialLinearSum_trace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (P : Fin 3 → AcousticFibre →L[ℝ] E)
    (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre))
    (V : List (Fin 3) → Trace T (HilbertSpatialL2 AcousticFibre))
    (hZ : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x)
    (hV : ∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) :
    ∃ D : List (Fin 3) → Trace T (Lp E 2 (volume : Measure Space)),
      ∀ l t, (D l t : Space → E) =ᵐ[volume]
        orderedDerivative (l.map axis) (fun x => ∑ i : Fin 3, P i (Z [i] t x)) := by
  let A (i : Fin 3) := (P i).compLpL 2 (volume : Measure Space)
  let L (i : Fin 3) (l : List (Fin 3)) : Trace T (Lp E 2 (volume : Measure Space)) :=
    ⟨fun t => A i (V (l++[i]) t),(A i).continuous.comp (V (l++[i])).continuous⟩
  let D (l : List (Fin 3)) := ∑ i : Fin 3, L i l
  refine ⟨D,fun l t => ?_⟩
  have hRep (i : Fin 3) : (A i (V (l++[i]) t) : Space → E) =ᵐ[volume]
      fun x => P i (Z (l++[i]) t x) := by
    filter_upwards [(P i).coeFn_compLpL (V (l++[i]) t),hV (l++[i]) t] with x hx hy
    exact hx.trans (congrArg (P i) hy)
  have hSum : D l t = ∑ i : Fin 3, A i (V (l++[i]) t) :=
    ContinuousMap.sum_apply univ (fun i : Fin 3 => L i l) t
  rw [hSum]
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i : Fin 3 => A i (V (l++[i]) t)),
    ae_all_iff.mpr hRep] with x hx hTerms
  rw [hx,orderedDerivative_finset_sum isOpen_univ (l.map axis) univ
    (fun i y => P i (Z [i] t y))
    (fun i _ => ((P i).contDiff.comp (soundSpatialJets_contDiff _ (fun j y => hZ j t y) [i])).contDiffOn)
    (mem_univ x)]
  apply sum_congr rfl
  intro i _
  have hMap := orderedDerivative_map isOpen_univ (l.map axis) (P i)
    (soundSpatialJets_contDiff _ (fun j y => hZ j t y) [i]).contDiffOn (mem_univ x)
  have hJet := soundSpatialJets_eq_orderedDerivative (fun j y => Z (j++[i]) t y) (fun j y => hZ (j++[i]) t y) l
  exact (hTerms i).trans ((congrArg (fun f : Space → AcousticFibre => P i (f x)) hJet).trans hMap.symm)

set_option maxHeartbeats 9500000 in
theorem exists_soundGradientDivergence_traces {T : ℝ}
    (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre))
    (V : List (Fin 3) → Trace T (HilbertSpatialL2 AcousticFibre))
    (hZ : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x)
    (hV : ∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t)
    (c : Icc (0:ℝ) T → Space → ℝ) (v : Icc (0:ℝ) T → Space → Space)
    (hState : ∀ t x, c t x = 1+(Z [] t x).fst ∧ v t x = (Z [] t x).snd) :
    ∃ (G : List (Fin 3) → Trace T (HilbertSpatialL2 Space))
      (Q : List (Fin 3) → Trace T (HilbertSpatialL2 ℝ)),
      (∀ l t, (G l t : Space → Space) =ᵐ[volume] orderedDerivative (l.map axis) (gradient (c t))) ∧
      ∀ l t, (Q l t : Space → ℝ) =ᵐ[volume] orderedDerivative (l.map axis) (divergence (v t)) := by
  let A := WithLp.fstL 2 ℝ ℝ Space
  let B := WithLp.sndL 2 ℝ ℝ Space
  let P (i : Fin 3) := A.smulRight (axis i)
  let R (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp B
  obtain ⟨G,hG⟩ := exists_soundSpatialLinearSum_trace P Z V hZ hV
  obtain ⟨Q,hQ⟩ := exists_soundSpatialLinearSum_trace R Z V hZ hV
  have hC (t : Icc 0 T) (x : Space) : fderiv ℝ (c t) x =
      A.comp (soundSpatialDifferential (fun i => Z [i] t x)) := by
    rw [show c t = (fun y => 1+A (Z [] t y)) from funext fun y => (hState t y).1]
    exact soundTrace_projected_fderiv A _ (fun j y => hZ j t y) 1 x []
  have hVel (t : Icc 0 T) (x : Space) : fderiv ℝ (v t) x =
      B.comp (soundSpatialDifferential (fun i => Z [i] t x)) := by
    rw [show v t = (fun y => B (Z [] t y)) from funext fun y => (hState t y).2]
    exact (B.hasFDerivAt.comp x (hZ [] t x)).fderiv
  have hGrad (t : Icc (0:ℝ) T) : gradient (c t) = fun x => ∑ i : Fin 3, P i (Z [i] t x) := by
    funext x
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradient (c t) x)]
    apply sum_congr rfl
    intro i _
    have hi : ⟪gradient (c t) x,axis i⟫ = A (Z [i] t x) := by
      rw [inner_gradient_left,hC,comp_apply,soundSpatialDifferential_axis]
    rw [inner_axis] at hi
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
      P,smulRight_apply] using congrArg (fun a : ℝ => a • axis i) hi
  have hDiv (t : Icc (0:ℝ) T) : divergence (v t) = fun x => ∑ i : Fin 3, R i (Z [i] t x) := by
    funext x
    simp only [divergence,hVel,comp_apply,soundSpatialDifferential_axis,R]
    rfl
  exact ⟨G,Q,fun l t => (hGrad t).symm ▸ hG l t,fun l t => (hDiv t).symm ▸ hQ l t⟩

end ChaplyginBlowup.Acoustic
