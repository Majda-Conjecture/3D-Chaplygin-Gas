import ChaplyginBlowup.SeedClosedAngularPrimitiveJets
import ChaplyginBlowup.SeedSpatialGevreyAngularPrimitive

/-! Apply the angular primitive to the actual differentiated source on
a whole time slab. Compact support and zero mean of each within derivative
follow from the original remainder. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Angle Acoustic

theorem closedWord_normalizedPrimitive_spatial_grade {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p T : ℝ} (hp : 0 < p) (hT : 0 < T)
    {K : Set Space} (hK : IsCompact K) {F : SpaceTime × ℝ → E} (t : Icc (0:ℝ) T)
    (l : List SpaceTime) (θ : ℝ) {A R : ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)) →
    (∀ y ∈ S, y.2 ∉ K → ∀ β, F (y,β) = 0) →
    (∀ y ∈ S, Function.Periodic (fun β => F (y,β)) p ∧ averageOf p (fun β => F (y,β)) = 0) →
    (∀ β, SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun y => F (y,β)) (t,x)) A R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l
      (fun y => normalizedPrimitive p (fun β => F (y,β)) θ) (t,x)) (2*p*A) R := by
  intro S hF off pm g
  have hs : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ht (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ _⟩
  let J (w : Space × ℝ) := orderedDerivativeWithin S l (fun y => F (y,w.2)) (t,w.1)
  have hj : ContDiff ℝ ∞ J := by
    have joint := orderedDerivativeWithin_contDiffOn (hu.prod uniqueDiffOn_univ) hF (l.map fun d => (d,0))
    apply contDiffOn_univ.mp
    apply (joint.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun (w : Space × ℝ) _ => ⟨ht w.1,mem_univ w.2⟩)).congr
    intro w _
    exact parameterWord_slice hu hF l w.2 (ht w.1)
  have vanish (β : ℝ) (l : List SpaceTime) :
      ∀ y ∈ S, y.2 ∉ K → orderedDerivativeWithin S l (fun z => F (z,β)) y = 0 := by
    induction l with
    | nil => exact fun y hy ho => off y hy ho β
    | cons d l ih =>
      intro y hy ho
      have nh : ∀ᶠ z in 𝓝[S] y, z.2 ∉ K := mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.continuousAt (x := y)).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds ho))
      have eq : orderedDerivativeWithin S l (fun z => F (z,β)) =ᶠ[𝓝[S] y] fun _ => (0:E) := by
        filter_upwards [self_mem_nhdsWithin,nh] with z hz hzo
        exact ih z hz hzo
      change fderivWithin ℝ _ S y d = 0
      rw [eq.fderivWithin_eq_of_mem hy,fderivWithin_const_apply]
      rfl
  have zero (l : List SpaceTime) : orderedDerivativeWithin S l (fun _ : SpaceTime => (0:E)) = 0 := by
    induction l with
    | nil => rfl
    | cons d l ih => funext y; simp only [orderedDerivativeWithin,ih,Pi.zero_def,fderivWithin_const_apply,zero_apply]
  have bound := spatialGevreyL2_normalizedPrimitive hK hp hj
    (fun x hx s => vanish s l _ (ht x) hx)
    (fun x s => orderedDerivativeWithin_congr_eqOn (fun y hy => (pm y hy).1 s) l (ht x))
    (fun x => by
      change averageOf p (fun β => orderedDerivativeWithin S l (fun y => F (y,β)) (t,x)) = 0
      rw [← orderedDerivativeWithin_angleAverage hs hc hu hp.le hF l (ht x),
        orderedDerivativeWithin_congr_eqOn (fun y hy => (pm y hy).2) l (ht x),zero]
      rfl)
    g θ
  have form (x : Space) := orderedDerivativeWithin_normalizedPrimitive hs hc hu hp.le hF l (ht x) θ
  simp_rw [form]
  exact bound

end ChaplyginBlowup.Seed
