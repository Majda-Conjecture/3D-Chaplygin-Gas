import ChaplyginBlowup.AcousticBesselTimeGraph
import ChaplyginBlowup.AcousticWeakSpatialBalance
import ChaplyginBlowup.AcousticDriveSolution

/-! The actual weak potential equation gives the time derivative of the
Bessel inverse of the acoustic divergence. The pressure gradient is in L²;
its potential is only required to be in the homogeneous Sobolev space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

theorem memLp_timeSlice_rep {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {f : SpaceTime → E} (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space))) :
    let A := productL2Slices (E := E) (μ := timeMeasure T) (ν := volume) (hf.toLp f)
    ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume] A t := by
  intro A
  filter_upwards [productL2Slices_ae (hf.toLp f),Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp]
    with t h₁ h₂
  exact EventuallyEq.trans (EventuallyEq.symm h₂) (EventuallyEq.symm h₁)

set_option maxHeartbeats 10000000 in
theorem AcousticDriveSolution.besselPotentialGradient_timeGraph
    {T : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v J : SpaceTime → Space}
    {f : SpaceTime → ℝ} (Z : AcousticDriveSolution T hT c v f J) (i : Fin 3) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let flux (z : SpaceTime) := scalarFlux (c z) (v z) (Z.state.q z) (Z.state.p z)
    MemLp flux 2 μ →
    ∃ (U B : TimeL2 T ScalarL2) (A : TimeL2 T ScalarL2),
      (∀ᵐ t ∂τ, (fun x => Z.state.q (t,x) i) =ᵐ[volume] U t) ∧
      (∀ᵐ t ∂τ, (fun x => Z.source.q (t,x) i) =ᵐ[volume] B t) ∧
      (∀ᵐ t ∂τ, (fun x => flux (t,x)) =ᵐ[volume] A t) ∧
      let S := (besselGradientL2 i).comp complexifySpatialL2
      let H (j : Fin 3) := ((besselHessianL2 i j).comp complexifySpatialL2).comp (spatialComponent j)
      let F := (spatialAxisInsert i).compLpL 2 τ A
      let Z₀ := S.compLpL 2 τ U
      let Z₁ := S.compLpL 2 τ B+∑ j : Fin 3, (H j).compLpL 2 τ F
      WithLp.toLp 2 (Z₀,Z₁) ∈ H1 (E := Sobolev.SpatialL2) T := by
  intro τ μ flux hA
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hQ : MemLp Z.state.q 2 μ := Q.lipschitz.comp_memLp Q.map_zero Z.state_l2
  have hJ : MemLp Z.source.q 2 μ := Q.lipschitz.comp_memLp Q.map_zero Z.source_l2
  have hU : MemLp (fun z => Z.state.q z i) 2 μ := P.lipschitz.comp_memLp P.map_zero hQ
  have hB : MemLp (fun z => Z.source.q z i) 2 μ := P.lipschitz.comp_memLp P.map_zero hJ
  let S := productL2Slices (E := ℝ) (μ := τ) (ν := (volume : Measure Space))
  let U := S (hU.toLp _)
  let B := S (hB.toLp _)
  let A := S (hA.toLp _)
  have hMu : (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' Ioo 0 T) ≤ μ := by
    rw [show μ = (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' Ioc 0 T) from
      timeSlab_prod_eq_restrict T]
    exact Measure.restrict_mono (preimage_mono Ioo_subset_Ioc_self) le_rfl
  have ha := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((hA.locallyIntegrable (by norm_num)).mono_measure hMu)
  have hΨ := Z.state_sobolev.potential_isSlabWeakSpatialDerivative hQ (axis i)
  have hβ := Z.source_sobolev.potential_isSlabWeakSpatialDerivative hJ (axis i)
  have hBal : WeakBalanceOn (Ioo 0 T) (fun z => Z.state.q z i)
      (fun z => flux z • axis i) (fun z => Z.source.q z i) := by
    simpa only [Newtonian.inner_axis] using Z.potential_equation.potential_gradient i hΨ hβ ha
  have hAt : ∀ᵐ t ∂τ, (fun x => flux (t,x)) =ᵐ[volume] A t := memLp_timeSlice_rep hA
  have hFa : ∀ᵐ t ∂τ, (fun x => flux (t,x) • axis i) =ᵐ[volume]
      (spatialAxisInsert i).compLpL 2 τ A t := by
    filter_upwards [hAt,(spatialAxisInsert i).coeFn_compLpL A] with t hAt hF
    filter_upwards [hAt,spatialAxisInsert_ae i (A t)] with x hx hi
    change flux (t,x) • axis i = _
    rw [hF,hi,hx]
  have hUt : ∀ᵐ t ∂τ, (fun x => Z.state.q (t,x) i) =ᵐ[volume] U t := memLp_timeSlice_rep hU
  have hBt : ∀ᵐ t ∂τ, (fun x => Z.source.q (t,x) i) =ᵐ[volume] B t := memLp_timeSlice_rep hB
  exact ⟨U,B,A,hUt,hBt,hAt,hBal.besselGradient_mem_timeGraph hT U B _ hUt hFa hBt i⟩

end ChaplyginBlowup.Acoustic
