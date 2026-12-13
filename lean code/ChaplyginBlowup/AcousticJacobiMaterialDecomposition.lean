import ChaplyginBlowup.AcousticJacobiBesselReadout
import ChaplyginBlowup.AcousticJacobiRegularTimeL2
import ChaplyginBlowup.AcousticVectorMaterialTest

/-! The actual weighted Jacobi forcing splits into its regular source
and the material derivative of a Bessel-smoothed acoustic source.
The pairing is taken with real tests in the original spatial volume. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap LineDeriv InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 39000000 in
theorem AcousticDriveSolution.exists_weightedJacobiMaterialDecomposition
    {T a R : ℝ} {hT : 0 < T} (hR : 0 < R)
    {c f : SpaceTime → ℝ} {v K : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f K)
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (hCs : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t ∈ Ioo 0 T, ∀ x, c (t,x) ≠ 0)
    {C₀ : ℝ} (hC₀ : ∀ t ∈ Icc 0 T, ∀ x, |c (t,x)| ≤ C₀)
    (hCc : ∀ t ∈ Icc 0 T, Continuous (fun x : Space => c (t,x)))
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c (t,x)-c (s,x)| ≤ L*dist t s)
    {ρ : SpaceTime → ℝ} {M C : ℝ} (hM : 0 ≤ M) (hCmass : 0 ≤ C)
    (hLower : slabVolume T ≤ ENNReal.ofReal M • slabMassMeasure T ρ)
    (hUpper : slabMassMeasure T ρ ≤ ENNReal.ofReal C • slabVolume T)
    (F G : MassSlabL2 T ρ)
    (hSource : (G : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun w =>
      F w+weightedPressureOperator a R c v w (Y.state.p w,Y.state.q w)) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let γ (w : SpaceTime) := spatialDivergence v w-materialDerivative v c w/c w
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (w : SpaceTime) :=
      jacobiBesselValueCoefficient a R v i j w • ContinuousLinearMap.id ℝ ℂ
    let Cj (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let dtC (t : ℝ) (i j : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (true,j)) (t,x) : ℝ) : ℂ)
    let dtg (t : ℝ) (i : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (false,0)) (t,x) : ℝ) : ℂ)
    let DC (t : ℝ) (i j : Fin 3) (x : Space) :=
      dtC t i j x+∑ k, partialCoeff (axis k) (Cj t i j) x*V t k x
    let Dg (t : ℝ) (i : Fin 3) (x : Space) :=
      dtg t i x+∑ k, partialCoeff (axis k) (g t i) x*V t k x
    let Bsource (w : SpaceTime) :=
      c w*(Y.source.p w+2*γ w*Y.state.p w)+timePartial c w*Y.state.p w-
        ⟪spatialGradient c w,vectorFlux (c w) (v w) (Y.state.q w) (Y.state.p w)⟫_ℝ
    MemLp c ∞ μ → MemLp (fun w => (c w)⁻¹) ∞ μ → MemLp v ∞ μ →
    MemLp γ ∞ μ → MemLp (timePartial c) ∞ μ → MemLp (spatialGradient c) ∞ μ →
    MemLp (fun w => scalarFlux (c w) (v w) (Y.state.q w) (Y.state.p w)) 2 μ →
    (∀ t j, boundedSobolevCoefficient 3 (V t j)) →
    (∀ I : List (Fin 3), I.length ≤ 3 → ∀ j,
      MemLp (fun w : SpaceTime => spatialCoefficientJet I (V w.1 j) w.2) ⊤ μ) →
    (∀ t i j, boundedSobolevCoefficient 1 (Cj t i j) ∧ boundedSobolevCoefficient 0 (dtC t i j) ∧
      boundedSobolevCoefficient 0 (DC t i j)) →
    (∀ t i, boundedSobolevCoefficient 1 (g t i) ∧ boundedSobolevCoefficient 0 (dtg t i) ∧
      boundedSobolevCoefficient 0 (Dg t i)) →
    (∀ i j, MemLp (Function.uncurry (fun t => Cj t i j)) ⊤ μ ∧
      MemLp (Function.uncurry (fun t => DC t i j)) ⊤ μ) →
    (∀ i, MemLp (Function.uncurry (fun t => g t i)) ⊤ μ ∧
      MemLp (Function.uncurry (fun t => Dg t i)) ⊤ μ) →
    ∀ {A₀ A₁ : ℝ}, 0 ≤ A₀ → 0 ≤ A₁ →
    (∀ i j w, w ∈ Icc 0 T ×ˢ (univ : Set Space) → ‖A i j w‖ ≤ A₀) →
    (∀ i j w, w ∈ Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A i j) w‖ ≤ A₁) →
    ∃ (G₀ G₁ : MassSlabL2 T ρ) (W₀ : Fin 3 → TimeL2 T L²c)
      (W : Fin 3 → H1 (E := L²c) T) (S₀ S : Fin 3 → SpaceTime → ℂ),
      (∀ i, trace hT (W i) (leftEndpoint hT.le) = 0) ∧
      (∀ i, ∀ᵐ t ∂τ, (fun x => S₀ i (t,x)) =ᵐ[volume] W₀ i t) ∧
      (∀ i, ∀ᵐ t ∂τ, (fun x => S i (t,x)) =ᵐ[volume] (W i : Graph T L²c).fst t) ∧
      (∀ i, ∀ᵐ w ∂slabVolume T, (S₀ i w).re = G₀ w i) ∧
      (∀ i, ∀ᵐ w ∂slabVolume T, (S i w).re = G₁ w i) ∧
      ‖G₀‖ ≤ Real.sqrt C*(∑ i,‖W₀ i‖) ∧
      ‖G₁‖ ≤ Real.sqrt C*(∑ i,‖(W i : Graph T L²c).fst‖) ∧
      (∀ φ : 𝓓(slabInterior T,Space),
        (∫ w, ⟪G₁ w,materialDerivative v (φ : SpaceTime → Space) w+
          spatialDivergence v w • φ w⟫ ∂slabVolume T) +
        (∫ w, ⟪(G-G₀ : MassSlabL2 T ρ) w,φ w⟫ ∂slabVolume T) = 0) ∧
      ∃ (Z P B : TimeL2 T ScalarL2) (Q J : Fin 3 → TimeL2 T ScalarL2)
        (Fₜ : Fin 3 → TimeL2 T L²c) (r : TimeL2 T L²c) (H : Fin 3 → TimeL2 T L²c),
        let M := complexifySpatialL2.compLpL 2 τ
        (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] Z t) ∧
        (∀ᵐ t ∂τ, (fun x => c (t,x)^3*Y.state.p (t,x)) =ᵐ[volume] P t) ∧
        (∀ i, ∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) i) =ᵐ[volume] Q i t) ∧
        (∀ᵐ t ∂τ, (fun x => Bsource (t,x)) =ᵐ[volume] B t) ∧
        (∀ i, ∀ᵐ t ∂τ, (fun x => Y.source.q (t,x) i) =ᵐ[volume] J i t) ∧
        (∀ i, ∀ᵐ t ∂τ, (fun x => (F (t,x) i : ℂ)) =ᵐ[volume] Fₜ i t) ∧
        (∀ᵐ t ∂τ, D (r t) = D (M B t)-
          ∑ i, smulLeftCLM ℂ (partialCoeff (axis i) (V t i)) (D (M Z t))) ∧
        (∀ i, ∀ᵐ t ∂τ, D (H i t) = D (M (J i) t)-
          ∑ j, smulLeftCLM ℂ (partialCoeff (axis i) (V t j)) (D (M (Q j) t))) ∧
        (∀ i, ∀ᵐ t ∂τ, D ((W i : Graph T L²c).fst t) =
          (∑ j, smulLeftCLM ℂ (Cj t i j) (∂_{axis j} (physicalBesselDist (D (M Z t)))))+
            smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (D (M (Q j) t))))) ∧
        ∀ i, ∀ᵐ t ∂τ,
          D (W₀ i t) = weightedJacobiRegularSource (V t) (Cj t) (DC t) (g t) (Dg t)
            (D (M Z t)) (D (r t)) (D (M P t)) (fun j => D (M (Q j) t))
            (fun j => D (Fₜ j t)) (fun j => D (H j t)) i := by
  intro τ μ γ V A Cj g dtC dtg DC Dg Bsource hcInf hcInv hvInf hγ hct hcx hFlux hV hVμ hC hg hCμ hgμ
    A₀ A₁ hA₀ hA₁ hA hAt
  have hV₁ (t : ℝ) (i : Fin 3) : boundedSobolevCoefficient 1 (V t i) :=
    fun l hl => hV t i l (hl.trans (by decide))
  have hCj₀ (t : ℝ) (i j : Fin 3) : boundedSobolevCoefficient 0 (Cj t i j) :=
    fun l hl => (hC t i j).1 l (hl.trans (by decide))
  have hg₀ (t : ℝ) (i : Fin 3) : boundedSobolevCoefficient 0 (g t i) :=
    fun l hl => (hg t i).1 l (hl.trans (by decide))
  have hGraphs := Y.exists_materialBesselGraphs hCs hc hC₀ hCc hL hV₁ hcInf hcInv hvInf hγ hct hcx hFlux
  rcases hGraphs with ⟨X,Q,Z,P,B,U,J,dZ,dQ,hInit,hZ,hP,hU,hB,hJ,hGraph,hBalance⟩
  have hCoordinatesF := exists_timeComplexCoordinates_of_massSlabL2 hM hLower F
  rcases hCoordinatesF with ⟨_,Fₜ,hFₜ,_⟩
  have hCoordinatesG := exists_timeComplexCoordinates_of_massSlabL2 hM hLower G
  rcases hCoordinatesG with ⟨hG,Gₜ,hGₜ,_⟩
  have hAbs : slabVolume T ≪ slabMassMeasure T ρ := Measure.absolutelyContinuous_of_le_smul hLower
  have hForce := weightedJacobiForce_toDist_of_physicalSlices a R c Y.state.p v Y.state.q G F
    Gₜ Fₜ P U hGₜ hFₜ hP hU (hAbs.ae_le hSource) (Eventually.of_forall hCj₀) (Eventually.of_forall hg₀)
  have hW (i : Fin 3) := exists_jacobiBesselValueGraph_readout hT hR hv i X Q
    (fun j => (hInit j).1) (fun j => (hInit j).2)
    (fun t => D (complexifySpatialL2 (Z t))) dZ (fun t j => D (complexifySpatialL2 (U j t))) dQ
    hA₀ hA₁ (hA i) (hAt i)
    (Eventually.of_forall fun t j => ⟨hCj₀ t i j,(hC t i j).2.1⟩)
    (Eventually.of_forall fun t => ⟨hg₀ t i,(hg t i).2.1⟩) hGraph
  choose W hW₀ hW' using hW
  let Kc := complexifySpatialL2.compLpL 2 τ
  have hKc (w : TimeL2 T ScalarL2) : ∀ᵐ t ∂τ, Kc w t = complexifySpatialL2 (w t) :=
    complexifySpatialL2.coeFn_compLpL w
  let n (i j : Fin 3) := lpNorm (fun w : SpaceTime => spatialCoefficientJet [i] (V w.1 j) w.2) ⊤ μ
  have hN (i j : Fin 3) := hVμ [i] (by simp) j
  have hRemainders := exists_acousticMaterialRemainders_timeL2 V hV₁ n
    (fun _ _ => lpNorm_nonneg) (Kc Z) (Kc B) (fun j => Kc (U j)) (fun j => Kc (J j))
    (fun i j => (hN i j).1) (fun i j => ae_le_lpNorm_exponent_top (hN i j))
  rcases hRemainders with ⟨B₀,H₀,hB₀,hH₀,_,_⟩
  have hRegular := exists_weightedJacobiRegularSource_timeL2 V hV hVμ Cj DC g Dg
    hCj₀ (fun t i j => (hC t i j).2.2) hg₀ (fun t i => (hg t i).2.2)
    (fun i j => (hCμ i j).1) (fun i j => (hCμ i j).2)
    (fun i => (hgμ i).1) (fun i => (hgμ i).2) (Kc Z) B₀ (Kc P) (fun j => Kc (U j)) Fₜ H₀
  rcases hRegular with ⟨G₀,hG₀,_⟩
  have hEq (i : Fin 3) : ∀ᵐ t ∂τ, D (Gₜ i t-G₀ i t) =
      D ((W i : Graph T L²c).snd t)+advectionDist (V t) (D ((W i : Graph T L²c).fst t)) := by
    filter_upwards [hW' i,hForce i,hBalance,hB₀,ae_all_iff.mpr hH₀,hG₀ i,
      hKc Z,hKc B,hKc P,ae_all_iff.mpr (fun j : Fin 3 => hKc (U j)),
      ae_all_iff.mpr (fun j : Fin 3 => hKc (J j))]
      with t hWt hF hBal hR hH hG₀t hZt hBt hPt hUt hJt
    rw [hZt,hBt] at hR
    simp only [hJt,hUt] at hH
    have hDC : DC t =
        (fun j k => dtC t j k+∑ l, partialCoeff (axis l) (Cj t j k)*V t l) := by
      funext j k x
      simp only [DC,Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
    have hDg : Dg t = (fun j => dtg t j+∑ l, partialCoeff (axis l) (g t j)*V t l) := by
      funext j x
      simp only [Dg,Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
    simp only [hZt,hPt,hUt,hR,hH,hDC,hDg] at hG₀t
    dsimp only at hBal
    exact weightedJacobiForce_slice_eq_materialGraph (v := V t) (C := Cj t) (dC := dtC t)
      (g := g t) (dg := dtg t)
      (fun j => (hV₁ t j [] (by decide)).1) (fun j k => (hV₁ t k [j] (by simp)).1)
      (fun j k => (hCj₀ t j k [] (by decide)).1)
      (fun j k => ((hC t j k).2.1 [] (by decide)).1)
      (fun j k l => ((hC t j k).1 [l] (by simp)).1)
      (fun j => (hg₀ t j [] (by decide)).1) (fun j => ((hg t j).2.1 [] (by decide)).1)
      (fun j k => ((hg t j).1 [k] (by simp)).1)
      (D (complexifySpatialL2 (Z t))) (dZ t)
      (D (complexifySpatialL2 (B t))-
        ∑ j, smulLeftCLM ℂ (partialCoeff (axis j) (V t j)) (D (complexifySpatialL2 (Z t))))
      (D (complexifySpatialL2 (P t))) (fun j => D (complexifySpatialL2 (U j t))) (dQ t)
      (fun j => D (Fₜ j t))
      (fun j => D (complexifySpatialL2 (J j t))-
        ∑ k, smulLeftCLM ℂ (partialCoeff (axis j) (V t k)) (D (complexifySpatialL2 (U k t))))
      hBal.2.1 hBal.1 hBal.2.2 i
      ((W i : Graph T L²c).fst t) ((W i : Graph T L²c).snd t) (Gₜ i t) (G₀ i t)
      hWt.1 hWt.2 hF hG₀t
  have hv' : ContDiffOn ℝ ∞ v (slabInterior T : Set SpaceTime) :=
    hv.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hVν (j : Fin 3) : MemLp (fun w : SpaceTime => V w.1 j w.2) ⊤ (slabVolume T) :=
    (slabVolume_eq_prod T).symm ▸ hVμ [] (by decide) j
  have hDvν (j : Fin 3) : MemLp (fun w : SpaceTime => partialCoeff (axis j) (V w.1 j) w.2)
      ⊤ (slabVolume T) := (slabVolume_eq_prod T).symm ▸ hN j j
  have hSources := exists_materialJacobiSources_of_timeGraphs hT hCmass hv' hUpper hAbs G hG W Gₜ G₀
    hV₁ hVν hDvν hGₜ hEq
  rcases hSources with ⟨S₀,S₁,Sreg,S,hSreg,hS,hS₀,hS₁,hS₀norm,hS₁norm,hTest⟩
  have hWval (i : Fin 3) : ∀ᵐ t ∂τ, D ((W i : Graph T L²c).fst t) =
      (∑ j, smulLeftCLM ℂ (Cj t i j) (∂_{axis j} (physicalBesselDist (D (Kc Z t)))))+
        smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (D (Kc (U j) t)))) := by
    filter_upwards [hW' i,hKc Z,ae_all_iff.mpr (fun j : Fin 3 => hKc (U j))]
      with t h hZt hUt
    simpa only [hZt,hUt] using h.1
  exact ⟨S₀,S₁,G₀,W,Sreg,S,hW₀,hSreg,hS,hS₀,hS₁,hS₀norm,hS₁norm,hTest,
    Z,P,B,U,J,Fₜ,B₀,H₀,hZ,hP,hU,hB,hJ,hFₜ,hB₀,hH₀,hWval,hG₀⟩

end ChaplyginBlowup.Acoustic
