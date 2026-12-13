import ChaplyginBlowup.AcousticFiniteBesselGraphs
import ChaplyginBlowup.FiniteJacobiBesselValueClosedPaths
import ChaplyginBlowup.FiniteJacobiSourceTimeL2
import ChaplyginBlowup.FiniteJacobiMaterialSourceSlice
import ChaplyginBlowup.FiniteJacobiMaterialVolumeC2

/-! The actual two-source material decomposition with finitely many
bounded background derivatives. The same weak acoustic solution gives
the physical lower terms, the Bessel graphs and their spatial sources. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution ContinuousLinearMap
open scoped ContDiff Distributions ENNReal BoundedContinuousFunction NNReal SchwartzMap LineDeriv InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 38000000 in
theorem AcousticDriveSolution.exists_finiteWeightedJacobiMaterialDecompositionC2
    {T a R : ℝ} {hT : 0 < T} (hR : 0 < R)
    {c f : SpaceTime → ℝ} {v K : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f K)
    (hv : ContDiffOn ℝ 2 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hCs : ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)))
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
    ∀ (hVsm : ∀ t j, ContDiff ℝ ∞ (V t j)) (Vb : Fin 3 → ℕ → ℝ)
      (hVb : ∀ t j i, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i (V t j) x‖ ≤ Vb j i),
    let hV (t : ℝ) := finiteBesselCoefficientWords (hVsm t) Vb (hVb t)
    (∀ I : List (Fin 3), I.length ≤ 3 → ∀ j,
      MemLp (fun w : SpaceTime => spatialCoefficientJet I (V w.1 j) w.2) ⊤ μ) →
    ∀ (hC : ∀ t i j, MemLp (Cj t i j) ⊤ volume) (hCt : ∀ t i j, MemLp (dtC t i j) ⊤ volume)
      (hCD : ∀ t i j, MemLp (DC t i j) ⊤ volume)
      (hg : ∀ t i, MemLp (g t i) ⊤ volume) (hgt : ∀ t i, MemLp (dtg t i) ⊤ volume)
      (hgD : ∀ t i, MemLp (Dg t i) ⊤ volume),
    (∀ t i j k, MemLp (partialCoeff (axis k) (Cj t i j)) ⊤ volume) →
    (∀ t i k, MemLp (partialCoeff (axis k) (g t i)) ⊤ volume) →
    (∀ t i j, ContDiff ℝ ∞ (Cj t i j)) → (∀ t i, ContDiff ℝ ∞ (g t i)) →
    ∀ (CB : Fin 3 → Fin 3 → ℕ → ℝ) (gB : Fin 3 → ℕ → ℝ),
    (∀ t i j k, k ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ k (Cj t i j) x‖ ≤ CB i j k) →
    (∀ t i k, k ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ k (g t i) x‖ ≤ gB i k) →
    (∀ i j, MemLp (Function.uncurry (fun t => Cj t i j)) ⊤ μ ∧
      MemLp (Function.uncurry (fun t => DC t i j)) ⊤ μ) →
    (∀ i, MemLp (Function.uncurry (fun t => g t i)) ⊤ μ ∧
      MemLp (Function.uncurry (fun t => Dg t i)) ⊤ μ) →
    ∀ (Cpath Dpath : Fin 3 → (Bool × Fin 3) → Icc (0:ℝ) T → Space →ᵇ (ℂ →L[ℝ] ℂ))
      (B : Fin 3 → (Bool × Fin 3) → SpaceTime → ℂ →L[ℝ] ℂ),
    (∀ i j, Continuous (Cpath i j)) → (∀ i j, Continuous (Dpath i j)) →
    (∀ i j t x, Cpath i j t x = A i j (t,x)) → (∀ i j t x, Dpath i j t x = B i j (t,x)) →
    (∀ i j (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => A i j (s,x))
      (B i j (t,x)) (Icc 0 T) (t:ℝ)) →
    (∀ i j, ContDiffOn ℝ 1 (jacobiBesselValueCoefficient a R v i j)
      (Ioo 0 T ×ˢ (univ : Set Space))) →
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
        (∀ᵐ t ∂τ, r t = M B t-∑ i, scalarCoefficientL2 (hV t i [i] (by simp)) (M Z t)) ∧
        (∀ i, ∀ᵐ t ∂τ, H i t = M (J i) t-∑ j, scalarCoefficientL2 (hV t j [i] (by simp)) (M (Q j) t)) ∧
        (∀ i, ∀ᵐ t ∂τ, (W i : Graph T L²c).fst t =
          (∑ j, scalarCoefficientL2 (hC t i j) (besselGradientL2 j (M Z t)))+
            scalarCoefficientL2 (hg t i) (besselDivergenceL2 (fun j => M (Q j) t))) ∧
        ∀ i, ∀ᵐ t ∂τ, W₀ i t = finiteJacobiRegularSourceL2 (hV t) (hC t) (hCD t) (hg t) (hgD t)
          (M Z t) (r t) (M P t) (fun j => M (Q j) t) (fun j => Fₜ j t) (fun j => H j t) i := by
  intro τ μ γ V A Cj g dtC dtg DC Dg Bsource hcInf hcInv hvInf hγ hct hcx hFlux
    hVsm Vb hVb hV hVμ hC hCt hCD hg hgt hgD hCx hgx hCsm hgsm CB gB hCB hgB hCμ hgμ
    Cpath Dpath Bpath hCpath hDpath hCpathRep hDpathRep hRate hRow
  obtain ⟨X,Q,Z,P,B,U,J,dZ,dQ,hInit,hZ,hP,hU,hB,hJ,hGraph,hBalance⟩ :=
    Y.exists_finiteMaterialBesselGraphs_contDiffOne hCs hc hC₀ hCc hL hVsm Vb hVb hcInf hcInv hvInf hγ hct hcx hFlux
  obtain ⟨_,Fₜ,hFₜ,_⟩ := exists_timeComplexCoordinates_of_massSlabL2 hM hLower F
  obtain ⟨hG,Gₜ,hGₜ,_⟩ := exists_timeComplexCoordinates_of_massSlabL2 hM hLower G
  have hAbs : slabVolume T ≪ slabMassMeasure T ρ := Measure.absolutelyContinuous_of_le_smul hLower
  have hEq' : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      G (t,x) = F (t,x)+weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x)) := by
    have h := hAbs.ae_le hSource
    rw [slabVolume_eq_prod] at h
    exact Measure.ae_ae_eq_curry_of_prod h
  have hForce (i : Fin 3) : ∀ᵐ t ∂τ, Gₜ i t = Fₜ i t-
      (∑ j, scalarCoefficientL2 (hC t i j) (complexifySpatialL2 (U j t)))-
      scalarCoefficientL2 (hg t i) (complexifySpatialL2 (P t)) := by
    filter_upwards [hGₜ i,hFₜ i,hP,ae_all_iff.mpr hU,hEq'] with t hGt hFt hPt hUt hEt
    let C (j : Fin 3) := scalarCoefficientL2 (hC t i j) (complexifySpatialL2 (U j t))
    let S := scalarCoefficientL2 (hg t i) (complexifySpatialL2 (P t))
    have hCoef (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), C j x =
        Cj t i j x*(Y.state.q (t,x) j : ℂ) := by
      filter_upwards [scalarCoefficientL2_ae (hC t i j) (complexifySpatialL2 (U j t)),
        complexifySpatialL2_of_rep (hUt j)] with x hC hU
      rw [show C j x = _ from hC,hU]
    have hSum : ∀ᵐ x ∂(volume : Measure Space), (∑ j, C j) x =
        ∑ j, Cj t i j x*(Y.state.q (t,x) j : ℂ) := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ C,ae_all_iff.mpr hCoef] with x hS hC
      rw [hS]
      exact Finset.sum_congr rfl (fun j _ => hC j)
    change Gₜ i t = Fₜ i t-(∑ j, C j)-S
    apply Lp.ext
    filter_upwards [hGt,hFt,complexifySpatialL2_of_rep hPt,hEt,hSum,
      Lp.coeFn_sub (Fₜ i t-(∑ j, C j)) S,Lp.coeFn_sub (Fₜ i t) (∑ j, C j),
      scalarCoefficientL2_ae (hg t i) (complexifySpatialL2 (P t))] with x hGx hFx hp hEq hM hs hs' hS
    change (Fₜ i t-(∑ j, C j)-S) x = (Fₜ i t-(∑ j, C j)) x-S x at hs
    change (Fₜ i t-(∑ j, C j)) x = Fₜ i t x-(∑ j, C j) x at hs'
    rw [← hGx,hEq,PiLp.add_apply,weightedPressureOperator_jacobi_component,hs,hs',← hFx,hM,
      show S x = _ from hS,hp]
    simp only [Cj,g,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul]
    abel
  have hW (i : Fin 3) := exists_finiteJacobiBesselValueGraph_readout_of_closedPaths hT (a := a) (R := R) (v := v)
    i X Q (fun j => (hInit j).1) (fun j => (hInit j).2)
    (Cpath i) (Dpath i) (hCpath i) (hDpath i) (Bpath i) (hCpathRep i) (hDpathRep i) (hRate i) (hRow i)
    (fun t j => hC t i j) (fun t j => hCt t i j) (fun t => hg t i) (fun t => hgt t i)
  choose W hW₀ hW' using hW
  let Kc := complexifySpatialL2.compLpL 2 τ
  have hKc (w : TimeL2 T ScalarL2) : ∀ᵐ t ∂τ, Kc w t = complexifySpatialL2 (w t) :=
    complexifySpatialL2.coeFn_compLpL w
  obtain ⟨r,H,hr,hH⟩ := exists_finiteAcousticMaterialRemainders_timeL2 V hV hVμ
      (Kc Z) (Kc B) (fun j => Kc (U j)) (fun j => Kc (J j))
  obtain ⟨W₀,hWregular⟩ := exists_finiteJacobiRegularSource_timeL2 V hV hVμ Cj DC g Dg hC hCD hg hgD
    (fun i j => (hCμ i j).1) (fun i j => (hCμ i j).2) (fun i => (hgμ i).1) (fun i => (hgμ i).2)
    (Kc Z) r (Kc P) (fun j => Kc (U j)) Fₜ H
  have hInject : Function.Injective (D : L²c →L[ℂ] 𝓢'(Space,ℂ)) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure Space)) (p := 2))
  have hBesselVal : ∀ᵐ t ∂τ, ∀ j : Fin 3,
      (X j : Graph T L²c).fst t = besselGradientL2 j (Kc Z t) ∧
      (Q j : Graph T L²c).fst t = besselGradientL2 j (Kc (U j) t) := by
    filter_upwards [ae_all_iff.mpr hGraph,hKc Z,ae_all_iff.mpr (fun j => hKc (U j))] with t hD hZt hUt
    intro j
    have hRead (w : L²c) : D (besselGradientL2 j w) =
        ∂_{axis j} (physicalBesselDist (D w)) := (physicalBesselGradientDist_of_L2 j w).symm
    refine ⟨hInject ?_,hInject ?_⟩
    · rw [hZt,hRead]
      exact (hD j).1
    · rw [hUt j,hRead]
      exact (hD j).2.2.1
  have hValue (i : Fin 3) : ∀ᵐ t ∂τ, (W i : Graph T L²c).fst t =
      (∑ j, scalarCoefficientL2 (hC t i j) (besselGradientL2 j (Kc Z t)))+
        scalarCoefficientL2 (hg t i) (besselDivergenceL2 (fun j => Kc (U j) t)) := by
    filter_upwards [hW' i,hBesselVal] with t hW hVal
    simpa only [fun j => (hVal j).1,fun j => (hVal j).2,besselDivergenceL2] using hW.1
  have hEq (i : Fin 3) : ∀ᵐ t ∂τ, D (Gₜ i t-W₀ i t) =
      D ((W i : Graph T L²c).snd t)+besselConservativeAdvection (hV t) ((W i : Graph T L²c).fst t) := by
    filter_upwards [hBesselVal,ae_all_iff.mpr hGraph,hW' i,hValue i,hWregular i,hForce i,
      hKc Z,hKc B,hKc P,ae_all_iff.mpr (fun j => hKc (U j)),ae_all_iff.mpr (fun j => hKc (J j)),
      hr,ae_all_iff.mpr hH,hBalance] with t hVal hGraph hW hValue hR hF hZt hBt hPt hUt hJt hr hH hBal
    dsimp only at hBal
    simp only [hZt,hBt,hUt] at hr
    simp only [hUt,hJt] at hH
    simp only [hZt,hPt,hUt] at hR hValue
    rw [hF,hR,hValue,hW.2]
    simp only [fun j => (hVal j).1,fun j => (hVal j).2,hZt,hUt] at ⊢
    have hY : D (∑ j, (Q j : Graph T L²c).snd t) =
        physicalBesselDist (∑ j, ∂_{axis j} (dQ t j)) := by
      simp only [map_sum,fun j => (hGraph j).2.2.2,physicalBesselDist_lineDeriv_comm]
    exact finiteJacobi_materialSourceSlice (hVsm t) Vb (hVb t)
      (complexifySpatialL2 (Z t)) (r t) (complexifySpatialL2 (P t)) (Fₜ i t)
      (fun j => complexifySpatialL2 (U j t)) (fun j => H j t) (dZ t) (dQ t) hBal.1
      (fun j => (X j : Graph T L²c).snd t) (∑ j, (Q j : Graph T L²c).snd t)
      (fun j => (hGraph j).2.1) hY (Cj t i) (dtC t i) (DC t i) (g t i) (dtg t i) (Dg t i)
      (hCsm t i) (hgsm t i) (CB i) (gB i) (hCB t i) (hgB t i)
      (fun j x => by simp only [DC,mul_comm]) (fun x => by simp only [Dg,mul_comm])
      (hC t i) (hCx t i) (hCt t i) (hCD t i) (hg t i) (hgx t i) (hgt t i) (hgD t i)
      (by rw [hr]; exact hBal.2.1) (fun i => by rw [hH i]; exact hBal.2.2 i)
  have hv' : ContDiffOn ℝ 2 v (slabInterior T : Set SpaceTime) :=
    hv.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hVν (j : Fin 3) : MemLp (fun w : SpaceTime => V w.1 j w.2) ⊤ (slabVolume T) :=
    (slabVolume_eq_prod T).symm ▸ hVμ [] (by decide) j
  have hDvν (j : Fin 3) : MemLp (fun w : SpaceTime => partialCoeff (axis j) (V w.1 j) w.2)
      ⊤ (slabVolume T) := (slabVolume_eq_prod T).symm ▸ hVμ [j] (by simp) j
  obtain ⟨G₀,G₁,S₀,S,hS₀,hS,hG₀,hG₁,hS₀norm,hS₁norm,hTest⟩ :=
    exists_finiteMaterialJacobiSources_of_timeGraphs_contDiffTwo hT hCmass hv' hUpper hAbs G hG W Gₜ W₀
      hV hVν hDvν hGₜ hEq
  exact ⟨G₀,G₁,W₀,W,S₀,S,hW₀,hS₀,hS,hG₀,hG₁,hS₀norm,hS₁norm,hTest,Z,P,B,U,J,Fₜ,r,H,
    hZ,hP,hU,hB,hJ,hFₜ,hr,hH,hValue,hWregular⟩

end ChaplyginBlowup.Acoustic
