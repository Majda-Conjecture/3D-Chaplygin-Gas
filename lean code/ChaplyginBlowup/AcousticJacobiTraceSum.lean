import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.AcousticTimeTestGraph

/-! The total physical velocity and pressure inherit a continuous L²
trace from the actual acoustic and displacement solutions. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

theorem traceToLp_injective_of_pos {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Injective (traceToLp (E := E) hT.le) := by
  intro u w h
  have hae : traceExtension hT.le u =ᵐ[timeMeasure T] traceExtension hT.le w := by
    have hu := traceToLp_ae hT.le u
    rw [h] at hu
    exact hu.symm.trans (traceToLp_ae hT.le w)
  have hcc : traceExtension hT.le u =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      traceExtension hT.le w := by
    rwa [← restrict_Ioc_eq_restrict_Icc]
  have he := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hcc
    (u.continuous.comp continuous_projIcc).continuousOn
    (w.continuous.comp continuous_projIcc).continuousOn
  ext t
  simpa only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta] using he t.property

end ChaplyginBlowup.TimeSobolev

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem acousticVectorInsert_norm_le : ‖acousticVectorInsert‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [acousticVectorInsert_ae u] with x hx
  rw [hx,one_mul]
  exact (WithLp.norm_toLp_snd 2 ℝ Space (u x)).le

theorem kineticTrace_norm_le_of_slice_bound {T : ℝ} (U : Variables ℝ) (E : Trace T EnergySpace)
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ t : Icc 0 T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t)
    (hBound : (⨆ t : Icc 0 T, U.kineticSliceNorm t) ≤ ENNReal.ofReal C) :
    ‖E‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).mpr
  intro t
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_norm,← kineticSliceNorm_eq_of_ae (hE t)]
  exact (le_iSup (fun s : Icc 0 T => U.kineticSliceNorm s) t).trans hBound

set_option maxHeartbeats 7400000 in
theorem exists_totalVelocity_kineticTrace {T : ℝ} (hT : 0 < T)
    (J : Trace T SpatialL2) (E : Trace T EnergySpace)
    (hE₀ : E (leftEndpoint hT.le) = 0)
    (p : SpaceTime → ℝ) (u q : SpaceTime → Space)
    (hE : ∀ t : Icc 0 T, (fun x => energyPairMap (p (t,x),q (t,x))) =ᵐ[volume] E t)
    (hJ : ∀ᵐ t ∂timeMeasure T,
      (traceExtension (E := SpatialL2) hT.le J t : Space → Space) =ᵐ[volume] fun x => u (t,x)) :
    ∃ A : Trace T EnergySpace, ‖A‖ ≤ ‖E‖+‖J‖ ∧
      acousticScalarL2 (A (leftEndpoint hT.le)) = 0 ∧
      ∀ᵐ t ∂timeMeasure T,
        (traceExtension (E := EnergySpace) hT.le A t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (p (t,x),u (t,x)+q (t,x)) := by
  let V : Trace T EnergySpace := ⟨fun t => acousticVectorInsert (J t),
    acousticVectorInsert.continuous.comp J.continuous⟩
  let A := E+V
  have hV : ‖V‖ ≤ ‖J‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    exact ((acousticVectorInsert.le_of_opNorm_le acousticVectorInsert_norm_le (J t)).trans_eq
      (one_mul _)).trans (J.norm_coe_le_norm _)
  refine ⟨A,(norm_add_le _ _).trans (add_le_add le_rfl hV),?_,?_⟩
  · rw [show A (leftEndpoint hT.le) = E (leftEndpoint hT.le)+V (leftEndpoint hT.le) from rfl,
      hE₀,zero_add]
    change acousticScalarL2 (acousticVectorInsert (J (leftEndpoint hT.le))) = 0
    simpa only [map_zero,zero_add] using acousticScalarL2_insert 0 (J (leftEndpoint hT.le))
  · filter_upwards [hJ,ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := T))] with t ht hm
    let s : Icc 0 T := ⟨t,Ioc_subset_Icc_self hm⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    have hJ' : (J s : Space → Space) =ᵐ[volume] fun x => u (t,x) := by
      simpa only [traceExtension,hs] using ht
    have hPair : (A s : Space → AcousticFibre) =ᵐ[volume] fun x => E s x+V s x :=
      Lp.coeFn_add (E s) (V s)
    filter_upwards [hE s,hJ',hPair,acousticVectorInsert_ae (J s)] with x h₁ h₂ h₃ h₄
    change traceExtension hT.le A t x = _
    rw [traceExtension,hs,h₃,← h₁,show V s x = energyPairMap (0,J s x) from h₄,h₂,← map_add]
    simp only [Prod.mk_add_mk,add_zero]
    exact congrArg (fun v : Space => energyPairMap (p (t,x),v)) (add_comm (q (t,x)) (u (t,x)))

end ChaplyginBlowup.Acoustic
