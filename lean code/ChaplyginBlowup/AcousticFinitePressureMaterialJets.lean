import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticPressureMaterialJets

/-! Pass the actual finite pressure derivatives to the coordinates in
the Bessel momentum remainder. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 10000000 in
theorem AcousticFinitePressureSpatialData.exists_materialPressure_timeJets
    {T κ : ℝ} {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {hA : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ hA S F)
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

end ChaplyginBlowup.Acoustic
