import ChaplyginBlowup.TransverseHistoryTimeForceNorms

/-! The prescribed mean and the actual historical force give additive
contributions in the spatial norm of the same historical slice. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace V]
    {ν : Measure V} {p : ℝ≥0∞}

set_option maxHeartbeats 4300000 in
theorem historicalSlice_lpNorm_le_of_prescribedMean_and_force {T C K M : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (a : V → E) (f W : V → Trace T E)
    (hLocal : ∀ x, ‖W x‖ ≤ C*‖a x‖+K*‖traceToLp hT (f x)‖)
    (ha : MemLp a p ν) (hForce : MemLp (fun x => ‖traceToLp hT (f x)‖) p ν)
    (hForceBound : lpNorm (fun x => ‖traceToLp hT (f x)‖) p ν ≤ Real.sqrt T*M)
    (t : Icc (0:ℝ) T) (hW : AEStronglyMeasurable (fun x => W x t) ν) :
    MemLp (fun x => W x t) p ν ∧ lpNorm (fun x => W x t) p ν ≤ C*lpNorm a p ν+K*(Real.sqrt T*M) := by
  let d : V → ℝ := C • (fun x => ‖a x‖)
  let b : V → ℝ := K • (fun x => ‖traceToLp hT (f x)‖)
  have hd : MemLp d p ν := ha.norm.const_smul C
  have hb : MemLp b p ν := hForce.const_smul K
  have hDom (x : V) : ‖W x t‖ ≤ (d+b) x :=
    ((W x).norm_coe_le_norm t).trans (hLocal x)
  refine ⟨(hd.add hb).mono' hW (Eventually.of_forall hDom), (lpNorm_mono_real (hd.add hb) hDom).trans ?_⟩
  refine (lpNorm_add_le hd hp).trans ?_
  dsimp only [d,b]
  rw [lpNorm_const_smul, lpNorm_const_smul, lpNorm_norm ha.1,
    show (↑‖C‖₊ : ℝ) = C from Real.norm_of_nonneg hC,
    show (↑‖K‖₊ : ℝ) = K from Real.norm_of_nonneg hK]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hForceBound hK)

end ChaplyginBlowup.Ray
