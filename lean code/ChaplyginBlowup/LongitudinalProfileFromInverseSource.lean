import ChaplyginBlowup.LongitudinalPrimitiveMixedWord
import ChaplyginBlowup.SoundProfileExpansion

/-! The longitudinal profile selected by the forced transverse step is
periodic, has zero mean, and has angular derivative given by the same
inverse acoustic symbol. Its ordered jets use the joint weighted cylinder
norm of that source. Smoothness of the symbol outside the moving
oscillatory support is unnecessary. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace ChaplyginBlowup.Acoustic
open Angle

theorem longitudinalProfile_closed_word_from_inverseSource {I : Set ℝ}
    (closedI : IsClosed I) (convexI : Convex ℝ I) (uniqueI : UniqueDiffOn ℝ I)
    {p : ℝ} (hp : 0 < p) (w : Space → ℝ) (hw : Continuous w)
    (t : I) (l : List SpaceTime) (j : ℕ) (c : SpaceTime → ℝ) (m : SpaceTime → Space)
    (R P : SoundProfile) {B : ℝ} (hB : 0 ≤ B) :
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let F (y : SpaceTime × ℝ) := -phaseAcousticInverse (c y.1) (m y.1) (R y)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let jet (k : ℕ) (U : SoundProfile) (y : Space × ℝ) :=
      orderedDerivativeWithin S l (fun z => orderedDerivativeWithin Ω (α k) U (z,y.2)) (t,y.1)
    let W (u : Space × ℝ → SoundState) (y : Space × ℝ) := w y.1 • u y
    let C := max 1 (2*p)
    ContDiffOn ℝ ∞ P Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) →
    (∀ z ∈ S, ∀ θ, HasDerivAt (fun s => P (z,s)) (F (z,θ)) θ) →
    (∀ y, ‖jet (j-1) F y‖ ≤ B) →
    (∀ y, ‖jet j P y‖ ≤ C*B) ∧
    eLpNorm (W (jet j P)) 2 ν ≤ ENNReal.ofReal C*eLpNorm (W (jet (j-1) F)) 2 ν ∧
    (MemLp (W (jet (j-1) F)) 2 ν → MemLp (W (jet j P)) 2 ν) := by
  intro S Ω ν F α jet W C sm angular rate bound
  have hs : UniqueDiffOn ℝ S := uniqueI.prod uniqueDiffOn_univ
  have smoothF : ContDiffOn ℝ ∞ F Ω := by
    apply (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sm (α 1)).congr
    intro y hy
    exact (rate y.1 hy.1 y.2).deriv.symm.trans (by
      simpa only [iteratedDeriv_one] using
        (closedProfile_angleJet_eq_iteratedDeriv hs sm 1 hy.1 y.2).symm)
  have contF (z) (hz : z ∈ S) : Continuous (fun θ : ℝ => F (z,θ)) := continuousOn_univ.mp
    (smoothF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ => ⟨hz,mem_univ θ⟩))
  have contP (z) (hz : z ∈ S) : Continuous (fun θ : ℝ => P (z,θ)) := continuousOn_univ.mp
    (sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ => ⟨hz,mem_univ θ⟩))
  have ftc (z) (hz : z ∈ S) (s : ℝ) :
      (∫ θ in (0:ℝ)..s, F (z,θ)) = P (z,s)-P (z,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => rate z hz θ) ((contF z hz).intervalIntegrable _ _)
  have angF (z) (hz : z ∈ S) :
      Function.Periodic (fun θ => F (z,θ)) p ∧ averageOf p (fun θ => F (z,θ)) = 0 := by
    have per (θ : ℝ) : F (z,θ+p) = F (z,θ) := by
      have shift : HasDerivAt (fun β => P (z,β+p)) (F (z,θ+p)) θ :=
        HasDerivAt.comp_add_const θ p (f := fun β => P (z,β)) (rate z hz (θ+p))
      rw [show (fun β => P (z,β+p)) = (fun β => P (z,β)) from funext (angular z hz).1] at shift
      exact shift.unique (rate z hz θ)
    refine ⟨per,?_⟩
    have ends : P (z,p) = P (z,0) := by simpa only [zero_add] using (angular z hz).1 0
    rw [averageOf,ftc z hz p,ends,sub_self,smul_zero]
  let Q (y : SpaceTime × ℝ) := normalizedPrimitive p (fun β => F (y.1,β)) y.2
  have eqP : EqOn P Q Ω := by
    intro y hy
    let z := y.1
    have count : averageOf p (fun s => P (z,s)-P (z,0)) = averageOf p (fun s => P (z,s))-P (z,0) := by
      simp only [averageOf]
      rw [intervalIntegral.integral_sub ((contP z hy.1).intervalIntegrable _ _) intervalIntegrable_const,
        smul_sub,intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
    change P (z,y.2) = (∫ s in (0:ℝ)..y.2, F (z,s))-averageOf p (fun θ => ∫ s in (0:ℝ)..θ, F (z,s))
    simp_rw [ftc z hy.1]
    rw [count,(angular z hy.1).2]
    abel
  have same : jet j P = jet j Q := by
    funext y
    apply orderedDerivativeWithin_congr_eqOn _ l (show (t.val,y.1) ∈ S from ⟨t.property,mem_univ y.1⟩)
    exact fun z hz => orderedDerivativeWithin_congr_eqOn eqP (α j) (show (z,y.2) ∈ Ω from ⟨hz,mem_univ y.2⟩)
  rw [same]
  exact normalizedPrimitive_closed_word_cylinder closedI convexI uniqueI hp w hw t l j F hB smoothF angF bound

end ChaplyginBlowup.Acoustic
