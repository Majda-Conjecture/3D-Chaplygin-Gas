import ChaplyginBlowup.SlowRaySmoothHistoryTrace

/-! Two original stationary histories with the same coefficients and
endpoint have the same uncut amplitude, including both time faces. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open TimeSobolev Ray

set_option maxHeartbeats 7000000 in
theorem closed_history_amplitude_eqOn_of_same_data {T : ℝ} (hT : 0 < T)
    {H K M N : ℝ → Space →L[ℝ] Space} {m n u v : ℝ → Space} {Y : Space}
    (hH : ContinuousOn H (Icc 0 T)) (hK : ContinuousOn K (Icc 0 T))
    (pressure : EqOn H K (Icc 0 T)) (matrix : EqOn M N (Icc 0 T)) (normal : EqOn m n (Icc 0 T))
    (left : IsTransverseH1History hT hH M m Y u) (right : IsTransverseH1History hT hK N n Y v) :
    EqOn u v (Icc 0 T) := by
  obtain ⟨a,w,a₀,aT,da,_,orthA,traceA,_,_,minA⟩ := left
  obtain ⟨b,z,b₀,bT,db,_,orthB,traceB,_,_,minB⟩ := right
  have comp₁ := minA z ((traceB _).trans b₀) ((traceB _).trans bT) (fun t => by
    rw [traceB,normal t.property]
    exact (orthB t t.property).1)
  have comp₂ := minB w ((traceA _).trans a₀) ((traceA _).trans aT) (fun t => by
    rw [traceA,← normal t.property]
    exact (orthA t t.property).1)
  rw [← historyForm_eq_of_closed_agreement hT hH hK pressure z,
    ← historyForm_eq_of_closed_agreement hT hH hK pressure w] at comp₂
  have same : z = w := comp₁.2.mp (le_antisymm comp₂.1 comp₁.1)
  have eq : EqOn a b (Icc 0 T) := by
    intro t ht
    have eq := traceA ⟨t,ht⟩
    rw [← same,traceB] at eq
    exact eq.symm
  intro t ht
  have h₁ := (da t ht).hasDerivWithinAt (s := Icc 0 T)
  have h₂ := (db t ht).hasDerivWithinAt (s := Icc 0 T)
  have d := (h₁.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
    ((h₂.congr_of_mem eq ht).derivWithin (uniqueDiffOn_Icc hT t ht))
  rw [eq ht,matrix ht] at d
  exact add_left_cancel d

end ChaplyginBlowup.Seed
