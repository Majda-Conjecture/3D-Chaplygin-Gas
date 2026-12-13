import ChaplyginBlowup.WeightedAcousticTraceFromVelocity
import ChaplyginBlowup.UnweightedMassVariational

/-! At order zero the density projection controls the acoustic and
solenoidal traces directly by the total energy trace. This uses the
positive density range and the mass divergence of the actual velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 8000000 in
private theorem norm_massSolenoidal_le_total {ρ : Space → ℝ} {a A : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hρ : Continuous ρ)
    (hRange : ∀ x, a ≤ ρ x ∧ ρ x ≤ A)
    (u : SpatialL2) (q : gradientSpace (volume : Measure Space))
    (hDiv : ∀ φ : ScalarTest, (∫ x, ⟪u x,gradient φ x⟫ ∂massMeasure ρ) = 0) :
    ‖u‖ ≤ (A/a)*‖u+(q : SpatialL2)‖ := by
  have hρLp : MemLp ρ ∞ (volume : Measure Space) :=
    memLp_top_of_bound hρ.aestronglyMeasurable A (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (ha.le.trans (hRange x).1)]
      exact (hRange x).2)
  let M := spatialCoefficientL2 (densityOperator_memLp hρLp)
  have hM : ‖M‖ ≤ A := spatialCoefficientL2_norm_le _ hA (Eventually.of_forall fun x => by
    rw [densityOperator,norm_smul,Real.norm_of_nonneg (ha.le.trans (hRange x).1)]
    exact (mul_le_of_le_one_right (ha.le.trans (hRange x).1) norm_id_le).trans (hRange x).2)
  have hSol : M u ∈ PiolaSolenoidal := by
    apply (mem_piolaSolenoidal_iff _).mpr
    intro φ
    have h := hDiv φ
    rw [massMeasure,integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [spatialCoefficientL2_ae (densityOperator_memLp hρLp) u] with x hx
    rw [hx,densityOperator,smul_apply,one_apply_eq_self,real_inner_smul_left,
      ENNReal.toReal_ofReal (ha.le.trans (hRange x).1),smul_eq_mul]
  have hOrth : ⟪M u,(q : SpatialL2)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal q.property hSol
  have hBound : a*‖u‖^2 ≤ (A*‖u‖)*‖u+(q : SpatialL2)‖ := calc
    _ ≤ ⟪M u,u⟫ := densityOperator_coercive hρLp
      (Eventually.of_forall fun x => (hRange x).1) u
    _ = ⟪M u,u+(q : SpatialL2)⟫ := by rw [inner_add_right,hOrth,add_zero]
    _ ≤ ‖M u‖*‖u+(q : SpatialL2)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (M.le_of_opNorm_le hM u) (norm_nonneg _)
  by_cases hu : u = 0
  · rw [hu,norm_zero]
    positivity
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hh : ‖u‖*a ≤ A*‖u+(q : SpatialL2)‖ := by
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = a*‖u‖^2 := by ring
      _ ≤ _ := hBound.trans_eq (by ring)
  calc
    ‖u‖ ≤ (A*‖u+(q : SpatialL2)‖)/a := (le_div_iff₀ ha).mpr hh
    _ = _ := by ring

set_option maxHeartbeats 13000000 in
theorem AcousticDriveSolution.exists_weightedHodge_baseTrace {T a A : ℝ} {hT : 0 < T}
    (ha : 0 < a) (hA : 0 ≤ A)
    {c ρ f : SpaceTime → ℝ} {v J u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J) (W : Trace T EnergySpace)
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ A)
    (hu : IsMassSolenoidal (T := T) ρ u)
    (hW : (jointEnergyTrace hT.le W : SpaceTime → AcousticFibre) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] fun z =>
        energyPairMap (Y.state.p z,u z+Y.state.q z)) :
    ∃ U : Trace T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = u (t,x)) ∧
      ‖U‖+‖Y.energyTrace‖ ≤ (1+2*((A/a)*‖acousticVectorL2‖))*‖W‖ := by
  obtain ⟨U,hU,_⟩ := Y.exists_coupledVelocity_traceBound W hW
  let D := ((A/a)*‖acousticVectorL2‖)*‖W‖
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hSlice : ∀ᵐ t ∂timeMeasure T, ‖traceExtension hT.le U t‖ ≤ D := by
    filter_upwards [hU,Y.state_sobolev.slices,hu,ae_timeInterior T,
      jointEnergyTrace_ae hT.le W,Measure.ae_ae_of_ae_prod hW] with t hUt hQ hDiv ht hWj hWt
    obtain ⟨q,hq,_⟩ := hQ
    let Uₜ := traceExtension hT.le U t
    let Wₜ := traceExtension hT.le W t
    have hDiv' (φ : ScalarTest) : (∫ x, ⟪Uₜ x,gradient φ x⟫ ∂massMeasure (fun x => ρ (t,x))) = 0 := by
      refine (integral_congr_ae ?_).trans (hDiv φ)
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hUt] with x hx
      rw [show Uₜ x = u (t,x) from hx]
    have hSum : Uₜ+(q : SpatialL2) = acousticVectorL2 Wₜ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add Uₜ (q : SpatialL2),acousticVectorL2_ae Wₜ,hUt,hq,hWj,hWt]
        with x hs hv huₓ hqₓ hj hw
      rw [show (Uₜ+(q : SpatialL2)) x = Uₜ x+(q : SpatialL2) x from hs,hv,
        show Uₜ x = u (t,x) from huₓ,← hqₓ]
      change u (t,x)+Y.state.q (t,x) = (Wₜ x).snd
      have hPair : Wₜ x = energyPairMap (Y.state.p (t,x),u (t,x)+Y.state.q (t,x)) :=
        hj.symm.trans hw
      exact (congrArg (fun y : AcousticFibre => y.snd) hPair).symm
    have hh := norm_massSolenoidal_le_total ha hA (hρ t ht) (hRange t ht) Uₜ q hDiv'
    rw [hSum] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      ((acousticVectorL2.le_opNorm Wₜ).trans (mul_le_mul_of_nonneg_left
        (W.norm_coe_le_norm _) (norm_nonneg _))) (div_nonneg hA ha.le)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm
  have hMax : (fun t => max ‖traceExtension hT.le U t‖ D) =ᵐ[
      (volume : Measure ℝ).restrict (Icc 0 T)] fun _ => D := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hSlice.mono fun _ h => max_eq_right h
  have hC : Continuous fun t => max ‖traceExtension hT.le U t‖ D :=
    ((U.continuous.comp continuous_projIcc).norm.max continuous_const)
  have hAll := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hMax
    hC.continuousOn continuousOn_const
  have hNorm : ‖U‖ ≤ D := (ContinuousMap.norm_le _ hD).mpr fun t => by
    have ht := hAll t.property
    change max ‖traceExtension hT.le U (t:ℝ)‖ D = D at ht
    rw [show traceExtension hT.le U (t:ℝ) = U t from by
      simp only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta]] at ht
    exact (le_max_left ‖U t‖ D).trans_eq ht
  have hE := (Y.energyTrace_eq_sub_coupledVelocity W U hW hU).2
  refine ⟨U,hU,?_⟩
  calc
    _ ≤ D+(‖W‖+D) := add_le_add hNorm (hE.trans (add_le_add le_rfl hNorm))
    _ = _ := by dsimp only [D]; ring

end ChaplyginBlowup.Acoustic
