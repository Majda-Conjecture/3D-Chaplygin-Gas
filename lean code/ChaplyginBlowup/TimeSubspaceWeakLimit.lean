import ChaplyginBlowup.TimeSubspaceProjection
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual time-slice projection is preserved by Hilbert weak limits. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem mem_timeSubspace_of_weak_limit {ι : Type*} {l : Filter ι} [l.NeBot] {T : ℝ}
    (W : Submodule ℝ H) [CompleteSpace W] {u : ι → TimeL2 T H} {v : TimeL2 T H}
    (hu : ∀ i, u i ∈ timeSubspace W T)
    (hlim : ∀ z : TimeL2 T H, Tendsto (fun i => ⟪u i,z⟫) l (𝓝 ⟪v,z⟫)) :
    v ∈ timeSubspace W T := by
  let V := timeSubspace W T
  apply V.starProjection_eq_self_iff.1
  apply ext_inner_right ℝ
  intro z
  rw [V.inner_starProjection_left_eq_right]
  apply tendsto_nhds_unique (hlim (V.starProjection z))
  apply (hlim z).congr'
  exact Eventually.of_forall fun i => by
    change ⟪u i,z⟫ = ⟪u i,V.starProjection z⟫
    rw [← V.inner_starProjection_left_eq_right,V.starProjection_eq_self_iff.2 (hu i)]

theorem trace_mem_timeSubspace {T : ℝ} (hT : 0 < T) (W : Submodule ℝ H) [CompleteSpace W]
    (u : Trace T H) (hu : traceToLp hT.le u ∈ timeSubspace W T) (t : Icc (0 : ℝ) T) :
    u t ∈ W := by
  let P := W.starProjection
  let U := traceExtension hT.le u
  have hU : Continuous U := u.continuous.comp continuous_projIcc
  have hAE : (fun s => P (U s)) =ᵐ[timeMeasure T] U := by
    filter_upwards [(mem_timeSubspace_iff W _).mp hu,traceToLp_ae hT.le u] with s hs h
    change (traceToLp hT.le u) s = U s at h
    exact W.starProjection_eq_self_iff.2 (h ▸ hs)
  have hOpen : EqOn (fun s => P (U s)) U (Ioo 0 T) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hAE)
      isOpen_Ioo (P.continuous.comp hU).continuousOn hU.continuousOn
  have hCl : Icc (0 : ℝ) T ⊆ closure (Ioo 0 T) := by
    rw [closure_Ioo (ne_of_lt hT)]
  have hEq := hOpen.of_subset_closure (P.continuous.comp hU).continuousOn hU.continuousOn
    Ioo_subset_Icc_self hCl t.property
  have ht : U t = u t := by
    change traceExtension hT.le u t = _
    rw [traceExtension,projIcc_of_mem _ t.property]
  apply W.starProjection_eq_self_iff.1
  change P (u t) = u t
  exact congrArg P ht.symm |>.trans (hEq.trans ht)

end ChaplyginBlowup.TimeSobolev
