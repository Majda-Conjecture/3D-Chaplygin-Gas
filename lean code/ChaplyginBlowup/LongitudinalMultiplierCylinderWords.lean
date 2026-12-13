import ChaplyginBlowup.LongitudinalMixedWordOnLabelSupport
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Each slow derivative is assigned either to the coefficient or to
the oscillatory field. Only the inverse image of the original label
support requires coefficient bounds. The physical weight is multiplied
after taking the mixed derivative. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem closedProfileAngleWord_multiplier_on_labels {T : ℝ} (ht : 0 < T)
    {K : Set Space} (hK : IsClosed K) (Y : SpaceTime → Space)
    (A : SpaceTime → E →L[ℝ] F) (U : SpaceTime × ℝ → E)
    (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (w : Space → ℝ) (hw : Continuous w) (ν : Measure (Space × ℝ))
    (H B D : List SpaceTime → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let parts := derivativePartitions l
    let a (i : Fin parts.length) := (parts.get i).1
    let u (i : Fin parts.length) := (parts.get i).2
    let input (i : Fin parts.length) := closedProfileAngleWord t (u i) j U
    let result := closedProfileAngleWord t l j (fun z => A z.1 (U z))
    ContinuousOn Y S → ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ U Ω →
    (∀ z ∈ Ω, Y z.1 ∉ K → U z = 0) →
    (∀ i, 0 ≤ H (a i) ∧ ∀ x, Y (t,x) ∈ K → ‖orderedDerivativeWithin S (a i) A (t,x)‖ ≤ H (a i)) →
    (∀ i, (∀ y, ‖input i y‖ ≤ B (u i)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • input i y) 2 ν ≤ ENNReal.ofReal (D (u i))) →
    (∀ y, ‖result y‖ ≤ ∑ i, H (a i)*B (u i)) ∧
    eLpNorm (fun y : Space × ℝ => w y.1 • result y) 2 ν ≤
      ∑ i, ENNReal.ofReal (H (a i))*ENNReal.ofReal (D (u i)) := by
  intro S Ω parts a u input result cy sA sU off coeff bounds
  have hi := uniqueDiffOn_Icc ht
  have hs : UniqueDiffOn ℝ S := hi.prod uniqueDiffOn_univ
  let C (i : Fin parts.length) (y : Space × ℝ) := orderedDerivativeWithin S (a i) A (t,y.1)
  let term (i : Fin parts.length) (y : Space × ℝ) := C i y (input i y)
  have hsum (y : Space × ℝ) : result y = ∑ i, term i y := by
    let J (z : SpaceTime) := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U (z,y.2)
    let z : SpaceTime := (t,y.1)
    have hz : z ∈ S := ⟨t.property,mem_univ _⟩
    have sJ : ContDiffOn ℝ ∞ J S := (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sU _).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => ⟨h,mem_univ y.2⟩)
    have eq := orderedDerivativeWithin_congr_eqOn
      (fun z hz => closedProfile_angleJet_multiplier hs sA sU j hz y.2) l hz
    let fld (p : List SpaceTime × List SpaceTime) := orderedDerivativeWithin S p.1 A z
      (orderedDerivativeWithin S p.2 J z)
    change result y = _
    calc
      _ = orderedDerivativeWithin S l (fun z => A z (J z)) z := eq
      _ = (parts.map fld).sum := orderedDerivativeWithin_slab_clm_apply ht l sA sJ hz
      _ = ((List.ofFn parts.get).map fld).sum :=
        congrArg (fun L : List (List SpaceTime × List SpaceTime) => (L.map fld).sum) (List.ofFn_get parts).symm
      _ = _ := by simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]; rfl
  have point (i : Fin parts.length) (y : Space × ℝ) : ‖term i y‖ ≤ H (a i)*‖input i y‖ := by
    by_cases inside : Y (t,y.1) ∈ K
    · exact ((C i y).le_opNorm (input i y)).trans
        (mul_le_mul_of_nonneg_right ((coeff i).2 y.1 inside) (norm_nonneg _))
    · have zero : input i y = 0 := closedProfileAngleWord_off_labels t hK Y U cy off (u i) j y inside
      simp only [term,zero,map_zero,norm_zero,mul_zero,le_rfl]
  let weightedTerm (i : Fin parts.length) (y : Space × ℝ) := w y.1 • term i y
  have meas (i : Fin parts.length) : AEStronglyMeasurable (weightedTerm i) ν := by
    have cA : Continuous (C i) := continuousOn_univ.mp
      ((orderedDerivativeWithin_contDiffOn hs sA (a i)).continuousOn.comp
        (continuous_const.prodMk continuous_fst).continuousOn (fun _ _ => ⟨t.property,mem_univ _⟩))
    have cU := (closedProfileAngleWord_contDiff hi t (u i) j sU).continuous
    exact ((hw.comp continuous_fst).smul (cA.clm_apply cU)).aestronglyMeasurable
  have weighted (i : Fin parts.length) : eLpNorm (weightedTerm i) 2 ν ≤
      ENNReal.ofReal (H (a i))*ENNReal.ofReal (D (u i)) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun y : Space × ℝ => w y.1 • input i y)
      (Filter.Eventually.of_forall (fun y => ?_)) 2).trans (mul_le_mul_right (bounds i).2 _)
    change ‖w y.1 • term i y‖ ≤ H (a i)*‖w y.1 • input i y‖
    rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (point i y) (norm_nonneg _)
  refine ⟨fun y => ?_,?_⟩
  · rw [hsum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ =>
      (point i y).trans (mul_le_mul_of_nonneg_left ((bounds i).1 y) (coeff i).1)))
  · have eq : (fun y : Space × ℝ => w y.1 • result y) = ∑ i, weightedTerm i := by
      funext y
      rw [hsum,Finset.smul_sum,Finset.sum_apply]
    rw [eq]
    exact (eLpNorm_sum_le (f := weightedTerm) (s := Finset.univ) (fun i _ => meas i) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (Finset.sum_le_sum (fun i _ => weighted i))

end ChaplyginBlowup.Acoustic
