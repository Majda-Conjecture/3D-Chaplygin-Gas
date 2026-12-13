import ChaplyginBlowup.SeedAngularMeanSpatialGrade

/-! Average a physical derivative of the same source, including time
derivatives evaluated at the endpoints of the seed background. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem closedWord_angleAverage_spatial_grade {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T p A R : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (l : List SpaceTime) (t : Icc (0:ℝ) T)
    {F : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)) →
    (∀ β ∈ Icc (0:ℝ) p, SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => F (z,β)) (t,x)) A R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => averageOf p (fun β => F (z,β))) (t,x)) A R := by
  intro S hF g
  let J (q : Space × ℝ) := orderedDerivativeWithin S l (fun z => F (z,q.2)) (t,q.1)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ht (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ _⟩
  have hj : ContDiff ℝ ∞ J := by
    have joint := orderedDerivativeWithin_contDiffOn (hS.prod uniqueDiffOn_univ) hF (l.map fun d => (d,0))
    apply contDiffOn_univ.mp
    apply (joint.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun (q : Space × ℝ) _ => ⟨ht q.1,mem_univ q.2⟩)).congr
    exact fun q _ => parameterWord_slice hS hF l q.2 (ht q.1)
  have form (x : Space) := orderedDerivativeWithin_angleAverage (isClosed_Icc.prod isClosed_univ)
    ((convex_Icc _ _).prod convex_univ) hS hp.le hF l (ht x)
  simp_rw [form]
  exact spatialGevreyL2_angleAverage hp hA hR hj g

end ChaplyginBlowup.Seed
