import ChaplyginBlowup.AcousticWeakTimePrimitive
import ChaplyginBlowup.AcousticVectorAdjoint

/-! A fixed spatial test of the weak vector equation has the prescribed
initial value and the actual time primitive of its flux. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Topology ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

theorem acousticVectorInner (u : EnergySpace) (w : SpatialL2) :
    ⟪u,acousticVectorInsert w⟫ = ⟪acousticVectorL2 u,w⟫ := by
  have hs : acousticScalarL2 (acousticVectorInsert w) = 0 := by
    simpa only [map_zero,zero_add] using acousticScalarL2_insert 0 w
  have hv : acousticVectorL2 (acousticVectorInsert w) = w := by
    simpa only [map_zero,zero_add] using acousticVectorL2_insert 0 w
  rw [acoustic_inner_split,hs,hv,inner_zero_right,zero_add]

set_option maxHeartbeats 4500000 in
theorem weakEvolution_vectorTest_sub_eq_integral {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre) (U : Trace T EnergySpace)
    (F : TimeL2 T EnergySpace)
    (hu : S.IsWeakEvolution ⊤ (U (leftEndpoint hT.le)) F (traceToLp hT.le U))
    {w : SpatialL2} {dw : Fin 3 → SpatialL2}
    (hw : ∀ i, IsSpatialWeakDerivative (axis i) w (dw i))
    (D : TimeL2 T ℝ) (hD : ∀ᵐ t ∂timeMeasure T,
      ⟪traceExtension hT.le U t,S.onSobolevTest ⊤ t
        (acousticVectorInsert w) (fun i => acousticVectorInsert (dw i))⟫ = D t)
    (t : Icc 0 T) :
    ⟪acousticVectorL2 (U t)-acousticVectorL2 (U (leftEndpoint hT.le)),w⟫ =
      ∫ s in 0..(t : ℝ), (D + ((innerSL ℝ (E := EnergySpace)).flip
        (acousticVectorInsert w)).compLpL 2 (timeMeasure T) F) s := by
  let q := acousticVectorInsert w
  let dq (i : Fin 3) := acousticVectorInsert (dw i)
  let y := traceToLp hT.le U
  let B := (innerSL ℝ (E := EnergySpace)).flip q
  let G := D + B.compLpL 2 (timeMeasure T) F
  let V : Trace T ℝ := ⟨fun s => ⟪U s,q⟫,U.continuous.inner continuous_const⟩
  have he (s : ℝ) : traceExtension hT.le V s = ⟪traceExtension hT.le U s,q⟫ := rfl
  have hG : ∀ᵐ s ∂timeMeasure T, G s = D s + ⟪F s,q⟫ := by
    filter_upwards [Lp.coeFn_add D (B.compLpL 2 (timeMeasure T) F),
      B.coeFn_compLpL (μ := timeMeasure T) F] with s h₁ h₂
    change G s = D s + (B.compLpL 2 (timeMeasure T) F) s at h₁
    exact h₁.trans (congrArg (D s + ·) h₂)
  have hLeg (i : Fin 3) : IsSpatialWeakDerivative (axis i) q (dq i) :=
    (hw i).compLpL (energyPairMap.comp (inr ℝ ℝ Space))
  have hVec (s : Icc 0 T) : V s = ⟪acousticVectorL2 (U s),w⟫ :=
    acousticVectorInner (U s) w
  rw [inner_sub_left,← hVec t,← hVec (leftEndpoint hT.le)]
  apply acoustic_pairing_sub_eq_integral hT V G _ t
  intro χ χ' hχ hχ' hχT
  have hχC : ContinuousOn χ (Icc 0 T) := fun s hs => (hχ s hs).continuousAt.continuousWithinAt
  obtain ⟨A,hA,hEq⟩ := hu.2 (fun s => χ s • q) (fun s => χ' s • q)
    (fun s i => χ s • dq i) (fun s hs => (hχ s hs).smul_const q)
    (hχ'.smul continuousOn_const) (by rw [hχT,zero_smul])
    (fun _ _ => Submodule.mem_top)
    (fun s _ i φ => by rw [real_inner_smul_left,real_inner_smul_left,hLeg i φ,mul_neg])
    (fun i => hχC.smul continuousOn_const)
  have h1 : ⟪y,continuousTimeL2 (hχ'.smul (continuousOn_const (c := q)))⟫ =
      ∫ s, χ' s * traceExtension hT.le V s ∂timeMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [traceToLp_ae hT.le U,
      continuousTimeL2_ae (hχ'.smul (continuousOn_const (c := q)))] with s h₁ h₂
    rw [show y s = traceExtension hT.le U s from h₁,h₂]
    change ⟪traceExtension hT.le U s,χ' s • q⟫ = χ' s*traceExtension hT.le V s
    rw [real_inner_smul_right,he]
  have h2 : ⟪y,A⟫ = ∫ s, χ s * D s ∂timeMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [traceToLp_ae hT.le U,hA,hD,ae_restrict_mem measurableSet_Ioc] with s h₁ h₂ h₃ hs
    rw [show y s = traceExtension hT.le U s from h₁,h₂,
      S.onSobolevTest_smul ⊤ (Ioc_subset_Icc_self hs) (χ s) q dq,real_inner_smul_right,h₃]
  have h3 : ⟪F,continuousTimeL2 (hχC.smul (continuousOn_const (c := q)))⟫ =
      ∫ s, χ s * ⟪F s,q⟫ ∂timeMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [continuousTimeL2_ae (hχC.smul (continuousOn_const (c := q)))] with s h
    rw [h]
    change ⟪F s,χ s • q⟫ = χ s*⟪F s,q⟫
    rw [real_inner_smul_right]
  have h4 : (∫ s, χ s * G s ∂timeMeasure T) =
      (∫ s, χ s * D s ∂timeMeasure T) + ∫ s, χ s * ⟪F s,q⟫ ∂timeMeasure T := by
    let μ := timeMeasure T
    let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
    have hm : MemLp χ ∞ μ := memLp_top_of_timeContinuousOn hχC
    have hI : Integrable (fun s => χ s * D s) μ :=
      ((Lp.memLp D).integrable (by norm_num)).smul_of_top_right hm
    have hBF : MemLp (fun s => ⟪F s,q⟫) 2 μ := (Lp.memLp F).inner_const (𝕜 := ℝ) q
    have hJ : Integrable (fun s => χ s * ⟪F s,q⟫) μ :=
      (hBF.integrable (by norm_num)).smul_of_top_right hm
    rw [← integral_add hI hJ]
    apply integral_congr_ae
    filter_upwards [hG] with s hs
    change χ s * G s = χ s * D s + χ s * ⟪F s,q⟫
    rw [hs,mul_add]
  change ⟪y,continuousTimeL2 (hχ'.smul continuousOn_const)⟫ + ⟪y,A⟫ +
    ⟪F,continuousTimeL2 (hχC.smul continuousOn_const)⟫ +
      ⟪U (leftEndpoint hT.le),χ 0 • q⟫ = 0 at hEq
  rw [h1,h2,h3,real_inner_smul_right] at hEq
  rw [h4]
  change _ + (_ + _) + χ 0 * ⟪U (leftEndpoint hT.le),q⟫ = 0
  linarith only [hEq]

end ChaplyginBlowup.Acoustic
