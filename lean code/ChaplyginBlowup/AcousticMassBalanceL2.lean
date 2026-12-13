import ChaplyginBlowup.AcousticScalarResidual
import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Square integrability of the scalar sources of the actual weak acoustic drive. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem WeakBalanceOn.locallyIntegrable_source_of_same_flux {I : Set ℝ} (hI : IsOpen I)
    {u B H : SpaceTime → ℝ} {A : SpaceTime → Space}
    (hB : LocallyIntegrableOn B (I ×ˢ (univ : Set Space)) volume)
    (hEqB : WeakBalanceOn I u A B) (hEqH : WeakBalanceOn I u A H) :
    LocallyIntegrableOn H (I ×ˢ (univ : Set Space)) volume := by
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hDiff : LocallyIntegrableOn (H-B) O volume := by
    intro z hz
    obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hO z hz
    let χ : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
    have hSupp : tsupport (χ : SpaceTime → ℝ) ⊆ Prod.fst ⁻¹' I := by
      intro x hx
      rw [χ.tsupport_eq] at hx
      have hClose : dist x z ≤ r/2 := Metric.mem_closedBall.mp hx
      have hNear : x ∈ Metric.ball z r :=
        Metric.mem_ball.mpr (hClose.trans_lt (by linarith))
      exact (hBall hNear).1
    have hTest := ((hEqH.sub hEqB) χ χ.contDiff χ.hasCompactSupport hSupp).1
    have hProduct : Integrable (fun x => (H-B) x*χ x) (volume : Measure SpaceTime) := by
      have eq : balanceTest (u-u) (A-A) (H-B) χ = fun x => (H-B) x*χ x := by
        funext x
        simp only [balanceTest,Pi.sub_apply,sub_self,zero_mul,inner_zero_left,sub_zero,zero_add]
      rwa [eq] at hTest
    refine ⟨Metric.ball z (r/4),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (by positivity)),?_⟩
    apply (integrableOn_congr_fun _ Metric.isOpen_ball.measurableSet).mp hProduct.integrableOn
    intro x hx
    change (H-B) x*χ x = (H-B) x
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),mul_one]
  have hSum : B+(H-B) = H := by
    funext z
    change B z+(H z-B z) = H z
    ring
  rw [← hSum]
  exact hB.add hDiff

set_option maxHeartbeats 12000000 in
/-- The bounded background drift and the original weak mass balances give
both sources in physical space-time `L²`. -/
theorem AcousticDriveSolution.weightedMassSources_memLp_of_balance
    {T a R : ℝ} {hT : 0 < T} {c f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J) :
    let I := Icc (0:ℝ) T
    let O := Ioo 0 T ×ˢ (univ : Set Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let F (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let H (z : SpaceTime) := weightedScalarBase a R c f u z+
      weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    ContinuousOn γ O →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) H →
    MemLp F 2 (slabVolume T) ∧ MemLp H 2 (slabVolume T) := by
  intro I O γ F H hγ hγSpatial Γ hΓ hΓ₀ hBalance
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  letI : IsLocallyFiniteMeasure (slabVolume T) := by
    unfold slabVolume
    infer_instance
  have hDrift := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace
    (n := 0) (m := 2) le_rfl Γ (fun t x => γ (t,x)) hγSpatial hΓ hΓ₀
  obtain ⟨g,hg,hRep⟩ := hDrift [] (by simp)
  obtain ⟨C,hC⟩ := (isCompact_range hg.norm).bddAbove
  have hBound (z : SpaceTime) (hz : z ∈ O) : ‖γ z‖ ≤ C := by
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    have hEq : g t z.2 = γ z := hRep t z.2
    rw [← hEq]
    exact ((g t).norm_coe_le_norm z.2).trans (hC (mem_range_self t))
  have hΓmul : MemLp (fun z => 2*γ z) ∞ (slabVolume T) := by
    apply memLp_top_of_bound ((continuousOn_const.mul hγ).aestronglyMeasurable hO.measurableSet)
      (2*C)
    have hSlab : ∀ᵐ z ∂slabVolume T, z ∈ O := ae_restrict_mem hO.measurableSet
    filter_upwards [hSlab] with z hz
    change ‖(2:ℝ)*γ z‖ ≤ 2*C
    rw [norm_mul,Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (hBound z hz) zero_le_two
  have hScalar {V : Variables ℝ}
      (hV : MemLp V.kineticPair 2 ((timeMeasure T).prod volume)) : MemLp V.p 2 (slabVolume T) := by
    rw [slabVolume_eq_prod T]
    exact (WithLp.fstL 2 ℝ ℝ Space).comp_memLp' hV
  letI : ENNReal.HolderTriple (⊤ : ℝ≥0∞) 2 2 := ⟨by simp⟩
  have hF : MemLp F 2 (slabVolume T) :=
    (hScalar Y.source_l2).add ((hScalar Y.state_l2).mul' hΓmul)
  have hFloc : LocallyIntegrableOn F O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hF.locallyIntegrable (by norm_num))
  have hHloc : LocallyIntegrableOn H O volume :=
    WeakBalanceOn.locallyIntegrable_source_of_same_flux isOpen_Ioo hFloc Y.mass_equation hBalance
  have hEq : F =ᵐ[slabVolume T] H :=
    WeakBalanceOn.source_ae_eq isOpen_Ioo hFloc hHloc Y.mass_equation hBalance
  exact ⟨hF,(memLp_congr_ae hEq).1 hF⟩

end ChaplyginBlowup.Acoustic
