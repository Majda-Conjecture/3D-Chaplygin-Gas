import ChaplyginBlowup.TimeSobolevTrace

/-! Restrict a closed time trace to its actual initial subinterval. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction along the inclusion of the shorter slab. -/
def restrictTrace {S T : ℝ} (hST : S ≤ T) : Trace T F →L[ℝ] Trace S F := by
  let q : C(Icc (0:ℝ) S,Icc (0:ℝ) T) :=
    ⟨fun t => ⟨t, t.property.1,t.property.2.trans hST⟩,continuous_subtype_val.subtype_mk _⟩
  let R : Trace T F →ₗ[ℝ] Trace S F :=
    { toFun := fun f => f.comp q
      map_add' := fun f g => ContinuousMap.ext fun _ => rfl
      map_smul' := fun a f => ContinuousMap.ext fun _ => rfl }
  refine R.mkContinuous 1 ?_
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  exact f.norm_coe_le_norm (q t)

theorem restrictTrace_apply {S T : ℝ} (hST : S ≤ T) (f : Trace T F) (t : Icc (0:ℝ) S) :
    restrictTrace hST f t = f ⟨t,t.property.1,t.property.2.trans hST⟩ := rfl

end ChaplyginBlowup.TimeSobolev
