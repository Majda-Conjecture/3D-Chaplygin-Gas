import ChaplyginBlowup.CorrectedVelocityFixedSlabSobolev
import ChaplyginBlowup.PiolaFixedPhysicalSourcePullbackC1

/-! Express the corrected material bounds using the physical double sources,
the actual velocity readout, and the same closed-time G₁. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 6000000 in
theorem exists_fixed_materialSobolev_from_kinematic_readout
    {T κ d B Bmat a R : ℝ} {m n : ℕ} (hn : 4 ≤ n) (hm : m+2 ≤ n)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (hBmat : 0 ≤ Bmat)
    (v : SpaceTime → Space) (ρ γ : SpaceTime → ℝ)
    (hρ : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d)
    (hDensity : ∀ t ∈ Ioo 0 T, ∀ l : List Space, l.length ≤ m →
      MemLp (orderedDerivative l (densityOperator (fun x => ρ (t,x)))) ∞ (volume : Measure Space))
    (hDiff : ∀ t ∈ Ioo 0 T, ∀ l : List Space, l.length < m →
      let A := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
      ContDiff ℝ 1 A ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hCap : ∀ t ∈ Ioo 0 T, ∀ I : List (Fin 3), I ≠ [] → I.length ≤ m →
      ∀ᵐ x ∂volume, ‖orderedDerivative (I.map axis) (densityOperator (fun y => ρ (t,y))) x‖ ≤ B)
    (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (hQ : IsSliceSolenoidalProjection ρ Q)
    (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
    (hW : MemLp (fun y => ⟪v y,conjugatingLogGradient a R y.2⟫ •
      (1 : Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
    (hγ : MemLp (fun y => γ y/2) ∞ (slabMassMeasure T ρ))
    (K : CorrectedVelocityMatrix → List Space → SpaceTime → Space →L[ℝ] Space)
    (hK : ∀ k, FinitePiolaSpatialCoefficients T n (K k))
    (hKeq : ∀ k z, z ∈ (slabInterior T : Set SpaceTime) → K k [] z = k.field a R v γ z)
    (hKcap : ∀ k (I : List (Fin 3)), I.length ≤ m → ∀ᵐ z ∂labelSlabMeasure T, ‖K k (I.map axis) z‖ ≤ Bmat)
    (hT : 0 < T) (g₀ g₁ u : MassSlabL2 T ρ)
    (U₀ Uv : List Space → spaceFirstL2 T) (U₁ : List Space → Trace T SpatialL2)
    (hU₀ : HasSpatialWeakDerivativesTo m U₀) (hUv : HasSpatialWeakDerivativesTo m Uv)
    (hU₁ : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t))
    (hU₀rep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (U₀ []) t x = g₀ (t,x))
    (hUvrep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (Uv []) t x = u (t,x))
    (hU₁rep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      traceExtension hT.le (U₁ []) t x = g₁ (t,x))
    {Dv : ℝ} (hDv : labelTimeSobolevNorm Uv m ≤ Dv) :
    let μ := slabMassMeasure T ρ
    let A := operatorFieldOnL2 μ (hA.toLp _)
    let W := operatorFieldOnL2 μ (hW.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
    let D := operatorFieldOnL2 μ ((S.comp_memLp' hγ).toLp _)
    let Cp := (2:ℝ)^m*(1+(1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ))*(3:ℝ)^(m+1)
    let Cm := (2:ℝ)^m*(1+(2:ℝ)^m)*Bmat
    let E := 2*max ((2:ℝ)^m) (max Cp Cm)
    let L := Dv+labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)
    let z := u-Q g₁
    let H := (A-D-D) z
    let F := Q (g₀-A.adjoint (g₁-Q g₁)-(A-W) (z+Q g₁))+(H-Q H)
    ∃ N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2,
      (∀ f, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, N f t x = f (t,x)) ∧
      IsPhysicalSlabProjection ρ false (N g₁) (N (Q g₁)) ∧
      traceToLp hT.le (U₁ []) = N g₁ ∧
      HasSlabSobolevBounds m m (N z) (E^2*L) (E^2*L) ∧
      HasSlabSobolevBounds m m (N F) (E^8*L) (E^8*L) := by
  intro μ A W S D Cp Cm E L z H F
  obtain ⟨N,hN,hProjections,hBound⟩ := exists_fixed_correctedVelocity_materialSobolev
    hn hm hκ hd hB hBmat v ρ γ hρ hRange hDensity hDiff hCap Q hQ hA hW hγ K hK hKeq hKcap
  let I := slabSpatialSlices T
  let U₁L (l : List Space) := I (traceToLp hT.le (U₁ l))
  obtain ⟨hU₁L,_,hU₁Lnorm⟩ := timeSobolev_bound_of_continuousPhysicalSource hT.le m U₁ hU₁
  have hEq (g : MassSlabL2 T ρ) (f : TimeL2 T SpatialL2)
      (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, f t x = g (t,x)) : f = N g := by
    apply Lp.ext
    filter_upwards [hf,hN g] with t hf hn
    apply Lp.ext
    filter_upwards [hf,hn] with x hx hy
    exact hx.trans hy.symm
  have hOne : traceToLp hT.le (U₁ []) = N g₁ := by
    apply hEq
    filter_upwards [traceToLp_ae hT.le (U₁ []),hU₁rep] with t h₁ h₂
    rw [h₁]
    exact h₂
  have hPack (g : MassSlabL2 T ρ) (A : List Space → spaceFirstL2 T)
      (hDeriv : HasSpatialWeakDerivativesTo m A) (hSize : labelTimeSobolevNorm A m ≤ L)
      (hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, I.symm (A []) t x = g (t,x)) :
      HasSlabSobolevBounds m m (N g) L L := by
    have he := hEq g (I.symm (A [])) hRep
    have hSlice : A [] = I (N g) := by rw [← he,I.apply_symm_apply]
    exact ⟨A,hSlice,hDeriv,hSize,hSize⟩
  have hVnonneg : 0 ≤ Dv := (labelTimeSobolevNorm_nonneg _ _).trans hDv
  have hSnonneg : 0 ≤ (2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖) := by positivity
  have h₀nonneg := labelTimeSobolevNorm_nonneg U₀ m
  have hL : 0 ≤ L := (add_nonneg (add_nonneg hVnonneg h₀nonneg) hSnonneg)
  have h₀ : labelTimeSobolevNorm U₀ m ≤ L := by
    dsimp only [L]
    linarith only [hVnonneg,hSnonneg]
  have hV : labelTimeSobolevNorm Uv m ≤ L := hDv.trans (by
    dsimp only [L]
    linarith only [h₀nonneg,hSnonneg])
  have h₁ : labelTimeSobolevNorm U₁L m ≤ L := hU₁Lnorm.trans (by
    dsimp only [L]
    linarith only [hVnonneg,h₀nonneg])
  have hU₁Lrep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, I.symm (U₁L []) t x = g₁ (t,x) := by
    change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, I.symm (I (traceToLp hT.le (U₁ []))) t x = g₁ (t,x)
    rw [I.symm_apply_apply,hOne]
    exact hN g₁
  obtain ⟨hz,hF⟩ := hBound g₀ g₁ u hL
    (hPack g₀ U₀ hU₀ h₀ hU₀rep) (hPack g₁ U₁L hU₁L h₁ hU₁Lrep) (hPack u Uv hUv hV hUvrep)
  exact ⟨N,hN,hProjections g₁,hOne,hz,hF⟩

end ChaplyginBlowup.Acoustic
