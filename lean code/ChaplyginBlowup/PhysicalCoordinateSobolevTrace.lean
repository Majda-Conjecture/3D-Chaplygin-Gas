import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.WeakFourierRealTrace

/-! Cartesian derivative paths give the actual Fourier Sobolev trace of
each real component on the same closed interval. -/

noncomputable section

open Set Finset Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private def extendCoordinateTrace (T : ℝ) :
    List Space → (List (Fin 3) → Trace T (HilbertSpatialL2 K)) → Trace T (HilbertSpatialL2 K)
  | [], U => U []
  | e::l, U => ∑ i : Fin 3, e i • extendCoordinateTrace T l (fun j => U (i::j))

private theorem extendCoordinateTrace_ae {T : ℝ} (t : Icc (0:ℝ) T)
    (l : List Space) {f : Space → K} (hf : ContDiff ℝ ∞ f)
    (U : List (Fin 3) → Trace T (HilbertSpatialL2 K))
    (hU : ∀ j, (U j t : Space → K) =ᵐ[volume] orderedDerivative (j.map axis) f) :
    (extendCoordinateTrace T l U t : Space → K) =ᵐ[volume] orderedDerivative l f := by
  induction l generalizing f U with
  | nil => exact hU []
  | cons e l ih =>
    let g (i : Fin 3) := directional (axis i) f
    have hg (i : Fin 3) : ContDiff ℝ ∞ (g i) := contDiffOn_univ.mp
      (directional_contDiffOn isOpen_univ (axis i) hf.contDiffOn)
    let V (i : Fin 3) := extendCoordinateTrace T l (fun j => U (i::j)) t
    have hV (i : Fin 3) : (V i : Space → K) =ᵐ[volume] orderedDerivative l (g i) := by
      apply ih (hg i)
      intro j
      refine (hU (i::j)).trans (Eventually.of_forall fun x => ?_)
      exact (orderedDerivative_directional isOpen_univ (j.map axis) (axis i) hf.contDiffOn (mem_univ x)).symm
    have hSum : extendCoordinateTrace T (e::l) U t = ∑ i : Fin 3, e i • V i := by
      simp only [extendCoordinateTrace,ContinuousMap.sum_apply,ContinuousMap.smul_apply,V]
    have hAE (i : Fin 3) : (e i • V i : HilbertSpatialL2 K) =ᵐ[volume]
        fun x => e i • orderedDerivative l (g i) x := by
      filter_upwards [Lp.coeFn_smul (e i) (V i),hV i] with x hx hy
      exact hx.trans (congrArg (e i • ·) hy)
    rw [hSum]
    filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i : Fin 3 => e i • V i), ae_all_iff.mpr hAE]
      with x hx hTerms
    rw [hx]
    have hAxis : ∑ i : Fin 3, e i • axis i = e := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
    symm
    calc
      orderedDerivative (e::l) f x = fderiv ℝ (orderedDerivative l f) x (∑ i : Fin 3, e i • axis i) :=
        congrArg (fderiv ℝ (orderedDerivative l f) x) hAxis.symm
      _ = ∑ i : Fin 3, e i • fderiv ℝ (orderedDerivative l f) x (axis i) := by
        simp only [map_sum,map_smul]
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (congrArg (e i • ·)
          ((orderedDerivative_directional isOpen_univ l (axis i) hf.contDiffOn (mem_univ x)).symm)).trans
          (hTerms i).symm

set_option maxHeartbeats 8800000 in
theorem exists_weightedTransform_trace_of_physicalCoordinatePaths {T M : ℝ}
    (hM : 0 ≤ M) (m : ℕ) (P : K →L[ℝ] ℝ) (f : Icc (0:ℝ) T → Space → K)
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (U : List (Fin 3) → Trace T (HilbertSpatialL2 K))
    (hU : ∀ l t, (U l t : Space → K) =ᵐ[volume] orderedDerivative (l.map axis) (f t))
    (hBound : ∀ l : List (Fin 3), l.length ≤ m → ∀ t, ‖U l t‖ ≤ M) :
    let A := (Complex.ofRealCLM.comp P).compLpL 2 (volume : Measure Space)
    ∃ G : Trace T SpatialL2, ‖G‖ ≤ (2:ℝ)^m*(‖A‖*M) ∧
      ∀ t : Icc (0:ℝ) T,
        IsWeightedTransform m (A (U [] t)) (G t) ∧
        (A (U [] t) : Space → ℂ) =ᵐ[volume] fun x => Complex.ofReal (P (f t x)) := by
  intro A
  let V (l : List Space) := extendCoordinateTrace T l U
  have hV (l : List Space) (t : Icc (0:ℝ) T) :
      (V l t : Space → K) =ᵐ[volume] orderedDerivative l (f t) :=
    extendCoordinateTrace_ae t l (hf t) U (fun j => hU j t)
  have hCoordinate (j : List (Fin 3)) (t : Icc (0:ℝ) T) : V (j.map axis) t = U j t :=
    Lp.ext ((hV (j.map axis) t).trans (hU j t).symm)
  have hWeak (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun l => V l t) := by
    obtain ⟨J,hJ,hJDiff⟩ := exists_smoothSpatialL2Jets (hf t) m (fun j _ =>
      (Lp.memLp (U j t)).ae_eq (hU j t))
    have he (l : List Space) (hl : l.length ≤ m) : V l t = J l :=
      Lp.ext ((hV l t).trans (hJ l hl).symm)
    intro l e hl
    change IsSpatialWeakDerivative e (V l t) (V (e::l) t)
    rw [he l hl.le,he (e::l) (by simp only [List.length_cons]; omega)]
    exact hJDiff l hl e
  have hBound' (k : ℕ) (hk : k ≤ m) (I : Fin k → Fin 3) (t : Icc (0:ℝ) T) :
      ‖V (List.ofFn (fun j => axis (I j))) t‖ ≤ M := by
    rw [List.ofFn_comp' I axis,hCoordinate]
    exact hBound _ (by simpa only [List.length_ofFn] using hk) t
  obtain ⟨G,hG,hF⟩ := exists_weightedTransform_trace_of_real_component hM m P V hWeak hBound'
  refine ⟨G,hG,fun t => ⟨hF t,?_⟩⟩
  have hCo := (Complex.ofRealCLM.comp P).coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (U [] t)
  filter_upwards [hCo,hU [] t] with x hx hy
  change A (U [] t) x = Complex.ofReal (P (f t x))
  exact hx.trans (congrArg (fun y => Complex.ofReal (P y)) hy)

end ChaplyginBlowup.Sobolev
