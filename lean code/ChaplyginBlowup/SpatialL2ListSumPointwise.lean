import ChaplyginBlowup.SpatialL2ListSum

noncomputable section

open Filter MeasureTheory

namespace ChaplyginBlowup

/-- Read the finite sum in its pointwise form. -/
theorem spatialL2_coe_listSum_apply {D E : Type*} [NormedAddCommGroup E] (l : List D)
    (W : D → HilbertSpatialL2 E) (f : D → Space → E)
    (h : ∀ j ∈ l, (W j : Space → E) =ᵐ[volume] f j) :
    ∀ᵐ x ∂(volume : Measure Space), (l.map W).sum x = (l.map fun i => f i x).sum := by
  filter_upwards [spatialL2_coe_listSum l W f h] with x hx
  rw [hx]
  let e := Pi.evalAddMonoidHom (fun _ : Space => E) x
  change e ((l.map f).sum) = _
  simp only [map_list_sum,List.map_map,Function.comp_def] <;> rfl

end ChaplyginBlowup
