import ChaplyginBlowup.AcousticWeightedPressureReadout
import ChaplyginBlowup.AcousticBesselConservativeSlices
import ChaplyginBlowup.WeightedPhysicalSobolevTrace
import ChaplyginBlowup.AcousticMaterialResidualTimeBound

/-! The momentum input of the Bessel gain is the gradient of the
pressure of the same weighted acoustic solution. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 10000000 in
theorem AcousticPressureSpatialData.exists_materialPressure_timeJets
    {T κ : ℝ} {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {hA : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ hA S F)
    (J : Fin 3 → TimeL2 T ScalarL2)
    (hJ : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x) i) =ᵐ[volume] J i t) :
    let τ := timeMeasure T
    let L (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    ∃ U : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2,
      (∀ i, U i [] = complexifySpatialL2.compLpL 2 τ (J i)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) ∧
      ∀ i (l : List Space), ‖U i l‖ ≤ ‖L i‖*‖Y.gradient l‖ := by
  intro τ L
  let P (i : Fin 3) := (L i).compLpL 2 (volume : Measure Space)
  let W (l : List Space) := (slabSpatialSlices T).symm (Y.gradient l)
  let U (i : Fin 3) (l : List Space) := (P i).compLpL 2 τ (W l)
  have hW : HasTimeL2SpatialWeakDerivativesTo n W := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [W,LinearIsometryEquiv.apply_symm_apply] using Y.gradient_spatial l e hl
  have hW₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), W [] t x = S.q (t,x) := by
    simpa only [W,Y.potential_base] using Y.gradient_represents []
  refine ⟨U,?_,fun i => hW.map (P i) (fun _ _ _ h => h.compLpL (L i)),?_⟩
  · intro i
    apply Lp.ext
    filter_upwards [(P i).coeFn_compLpL (W []),complexifySpatialL2.coeFn_compLpL (J i),
      hW₀,hJ i] with t ht hs hw hj
    change U i [] t = P i (W [] t) at ht
    change (complexifySpatialL2.compLpL 2 τ (J i)) t = complexifySpatialL2 (J i t) at hs
    rw [ht,hs]
    apply Lp.ext
    filter_upwards [(L i).coeFn_compLpL (W [] t),
      Complex.ofRealCLM.coeFn_compLpL (J i t),hw,hj] with x hp hg hx hjx
    change P i (W [] t) x = ((W [] t x i : ℝ) : ℂ) at hp
    change complexifySpatialL2 (J i t) x = ((J i t x : ℝ) : ℂ) at hg
    rw [hp,hg,hx,hjx]
  · intro i l
    have hP : ‖(P i).compLpL 2 τ‖ ≤ ‖L i‖ :=
      ((P i).norm_compLpL_le (p := 2) (μ := τ)).trans ((L i).norm_compLpL_le)
    exact (((P i).compLpL 2 τ).le_of_opNorm_le hP (W l)).trans_eq
      (congrArg (‖L i‖ * ·) ((slabSpatialSlices T).symm.norm_map _))

set_option maxHeartbeats 9800000 in
theorem exists_actualMaterialMomentum_timeJets_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} {b n : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n) {ρ : ℝ → Space → ℝ}
      {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {hA : ∀ l : List Space, MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ hA S F),
    ∀ (J : Fin 3 → TimeL2 T ScalarL2),
    (∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x) i) =ᵐ[volume] J i t) →
    ∀ (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, Sobolev.boundedSobolevCoefficient 1 (v t j))
      (hvS : ∀ t j, ContDiff ℝ ∞ (v t j)) (i : Fin 3)
      (U : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2)
      (A : Fin 3 → ℝ → List Space → Sobolev.SpatialL2)
      (H : TimeL2 T Sobolev.SpatialL2),
    (∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j)) →
    let τ := timeMeasure T
    let C := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    (∀ᵐ t ∂τ, C (H t) = C ((complexifySpatialL2.compLpL 2 τ (J i)) t)-
      ∑ j, smulLeftCLM ℂ (Sobolev.partialCoeff (axis i) (v t j)) (C (U j [] t))) →
    ∀ (D : Fin 3 → List Space → ℝ),
      (∀ j t l x, ‖orderedDerivative l (Sobolev.partialCoeff (axis i) (v t j)) x‖ ≤ D j l) →
      (∀ j l, AEStronglyMeasurable
        (fun z : SpaceTime => orderedDerivative l (Sobolev.partialCoeff (axis i) (v z.1 j)) z.2)
        (τ.prod (volume : Measure Space))) →
    ∀ {A₀ A₁ U₀ U₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ j, ∀ᵐ t ∂τ,
        (∀ l : List Space, l.length ≤ n+1 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (n+1) (A j t) ∧
        (∀ k ≤ b, spatialWordMaximum (A j t) k ≤ A₀) ∧
        (∀ k ≤ n+1, spatialWordMaximum (A j t) k ≤ A₁)) →
      (∀ j, ‖timeSpatialWordControl (U j) b‖ ≤ U₀) →
      (∀ j, ‖timeSpatialWordControl (U j) n‖ ≤ U₁) →
    let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    ∃ V : List Space → TimeL2 T Sobolev.SpatialL2,
      V [] = H ∧ HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ I : List (Fin 3), I.length ≤ n →
        ‖V (I.map axis)‖ ≤ ‖L‖*‖Y.gradient (I.map axis)‖+
          (2:ℝ)^I.length*K*(A₁*U₀+A₀*U₁) := by
  obtain ⟨K,hK,hTame⟩ := Sobolev.exists_materialResidual_timeJets_bound
  refine ⟨K,hK,?_⟩
  intro T κ b n hb hbn ρ hρ hA S F Y J hJ v hv hvS i U A H hU τ C hH D hD mD
    A₀ A₁ U₀ U₁ hA₀ hA₁ hAB hU₀ hU₁ L
  obtain ⟨Z,hZ₀,hZ,hZn⟩ := Y.exists_materialPressure_timeJets J hJ
  have hEq : ∀ᵐ t ∂τ, C (H t) = C (Z i [] t)-
      ∑ j, smulLeftCLM ℂ (Sobolev.partialCoeff (axis i) (v t j)) (C (U j [] t)) := by
    rw [hZ₀ i]
    exact hH
  obtain ⟨V,hV₀,hV,hVn⟩ := hTame b n hb hbn v hv hvS (fun _ => i)
    A U (Z i) H hU (hZ i) hEq D hD mD hA₀ hA₁ hAB hU₀ hU₁
  refine ⟨V,hV₀,hV,?_⟩
  intro I hI
  exact (hVn I hI).trans (add_le_add_left (hZn i (I.map axis)) _)

end ChaplyginBlowup.Acoustic
