import ChaplyginBlowup.LongitudinalPrimitiveWeightedCylinder
import ChaplyginBlowup.ClosedProfileAngularPrimitiveWords

/-! At every time in a closed interval, including its two faces, take any
physical derivative word of the normalized angular primitive. A positive
angular order uses the preceding angular derivative of the same source.
The amplitude weight at the chosen time is never differentiated. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Angle
open Acoustic

theorem normalizedPrimitive_closed_word_cylinder {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (closedI : IsClosed I)
    (convexI : Convex ℝ I) (uniqueI : UniqueDiffOn ℝ I) {p : ℝ} (hp : 0 < p)
    (w : Space → ℝ) (hw : Continuous w) (t : I) (l : List SpaceTime) (j : ℕ)
    (F : SpaceTime × ℝ → E) {A : ℝ} (ha : 0 ≤ A) :
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let jet (k : ℕ) (f : SpaceTime × ℝ → E) (y : Space × ℝ) :=
      orderedDerivativeWithin S l (fun z => orderedDerivativeWithin Ω (α k) f (z,y.2)) (t,y.1)
    let J (f : Space × ℝ → E) (y : Space × ℝ) := w y.1 • f y
    let P (y : SpaceTime × ℝ) := normalizedPrimitive p (fun β => F (y.1,β)) y.2
    let C := max 1 (2*p)
    ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun β => F (z,β)) p ∧ averageOf p (fun β => F (z,β)) = 0) →
    (∀ y, ‖jet (j-1) F y‖ ≤ A) →
    (∀ y, ‖jet j P y‖ ≤ C*A) ∧
    eLpNorm (J (jet j P)) 2 ν ≤ ENNReal.ofReal C*eLpNorm (J (jet (j-1) F)) 2 ν ∧
    (MemLp (J (jet (j-1) F)) 2 ν → MemLp (J (jet j P)) 2 ν) := by
  intro S Ω ν α jet J P C sf pm bound
  have closedS : IsClosed S := closedI.prod isClosed_univ
  have convexS : Convex ℝ S := convexI.prod convex_univ
  have hs : UniqueDiffOn ℝ S := uniqueI.prod uniqueDiffOn_univ
  have here (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  have sp : ContDiffOn ℝ ∞ P Ω := normalizedPrimitive_contDiffOn_product closedS convexS hs hp.le sf
  cases j with
  | zero =>
    let H (y : Space × ℝ) := orderedDerivativeWithin S l (fun z => F (z,y.2)) (t,y.1)
    have hH : ContDiff ℝ ∞ H := by
      have both := orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sf (l.map fun e => (e,0))
      apply contDiffOn_univ.mp
      apply (both.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
        (fun (y : Space × ℝ) _ => ⟨here y.1,mem_univ y.2⟩)).congr
      intro y _
      exact parameterWord_slice hs sf l y.2 (here y.1)
    have per (x : Space) : Function.Periodic (fun θ => H (x,θ)) p := fun θ =>
      orderedDerivativeWithin_congr_eqOn (fun z hz => (pm z hz).1 θ) l (here x)
    have zeros (e : List SpaceTime) :
        orderedDerivativeWithin S e (fun _ : SpaceTime => (0:E))=0 := by
      induction e with
      | nil => rfl
      | cons a e ih => funext z; simp only [orderedDerivativeWithin,ih,Pi.zero_def,fderivWithin_const_apply,zero_apply]
    have mean (x : Space) : averageOf p (fun θ => H (x,θ)) = 0 := by
      change averageOf p (fun θ => orderedDerivativeWithin S l (fun z => F (z,θ)) (t,x)) = 0
      rw [← orderedDerivativeWithin_angleAverage closedS convexS hs hp.le sf l (here x),
        orderedDerivativeWithin_congr_eqOn (fun z hz => (pm z hz).2) l (here x),zeros]
      rfl
    have form : jet 0 P = fun y => normalizedPrimitive p (fun θ => H (y.1,θ)) y.2 := by
      funext y
      exact orderedDerivativeWithin_normalizedPrimitive closedS convexS hs hp.le sf l (here y.1) y.2
    rw [form]
    have L₂ := weighted_normalizedPrimitive_cylinder_l2 hp w hw H hH
    refine ⟨fun y => ?_,L₂.1.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_max_right 1 (2*p))) _),L₂.2⟩
    exact (normalizedPrimitive_norm_le hp (hH.continuous.comp (continuous_const.prodMk continuous_id))
      (per y.1) (mean y.1) (fun θ => bound (y.1,θ)) y.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  | succ k =>
    have form : jet (k+1) P = jet k F := by
      funext y
      apply orderedDerivativeWithin_congr_eqOn _ l (here y.1)
      intro z hz
      have cont : Continuous (fun s : ℝ => F (z,s)) := continuousOn_univ.mp
        (sf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun s _ => ⟨hz,mem_univ s⟩))
      have hd : deriv (normalizedPrimitive p (fun s => F (z,s))) = fun s => F (z,s) :=
        funext fun s => (normalizedPrimitive_hasDerivAt p cont s).deriv
      change orderedDerivativeWithin Ω (α (k+1)) P (z,y.2) = orderedDerivativeWithin Ω (α k) F (z,y.2)
      calc
        _ = iteratedDeriv (k+1) (normalizedPrimitive p (fun s => F (z,s))) y.2 :=
          closedProfile_angleJet_eq_iteratedDeriv hs sp (k+1) hz y.2
        _ = iteratedDeriv k (fun s => F (z,s)) y.2 := by rw [iteratedDeriv_succ',hd]
        _ = _ := (closedProfile_angleJet_eq_iteratedDeriv hs sf k hz y.2).symm
    simp only [Nat.add_one_sub_one] at bound ⊢
    rw [form]
    have c₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal C := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 (2*p))
    exact ⟨fun y => (bound y).trans (le_mul_of_one_le_left ha (le_max_left _ _)),
      (one_mul (eLpNorm (J (jet k F)) 2 ν)).symm.le.trans (mul_le_mul_left c₁ _),id⟩

end ChaplyginBlowup.Angle
