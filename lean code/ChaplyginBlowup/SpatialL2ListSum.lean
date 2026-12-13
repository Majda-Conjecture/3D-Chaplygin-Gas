import ChaplyginBlowup.SpatialWeakDerivative

/-! Compare finite lists of L² fields with pointwise representatives. -/

noncomputable section

open Filter MeasureTheory

namespace ChaplyginBlowup

theorem spatialL2_coe_listSum {D E : Type*} [NormedAddCommGroup E] (l : List D)
    (W : D → HilbertSpatialL2 E) (f : D → Space → E)
    (h : ∀ j ∈ l, (W j : Space → E) =ᵐ[volume] f j) :
    ((l.map W).sum : Space → E) =ᵐ[volume] (l.map f).sum := by
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil] using Lp.coeFn_zero E 2 (volume : Measure Space)
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Lp.coeFn_add (W j) (l.map W).sum).trans
      ((h j List.mem_cons_self).add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk))))

end ChaplyginBlowup
