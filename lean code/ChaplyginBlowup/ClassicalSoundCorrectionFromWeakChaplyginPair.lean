import ChaplyginBlowup.ClassicalSoundCorrectionFromWeakBalance
import ChaplyginBlowup.WeightedSoundPhysicalConservativeRows
import ChaplyginBlowup.SoundPhysicalCoefficientFamily

/-! Recover the classical linearized correction from the original weak
Chaplygin pair with its original exterior force and the same weighted trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 49000000 in
theorem exists_classicalSoundCorrection_of_weakChaplyginPair
    {T : ℝ} (hT : 0 < T) (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c p f : SpaceTime → ℝ) (v w Fext : SpaceTime → Space)
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) Fext p w)
    (hcA : ContDiffOn ℝ 1 c (slabInterior T))
    (hcPos : ∀ (z : SpaceTime), z.1 ∈ Ioo 0 T → c z ≠ 0)
    (hvA : ContDiffOn ℝ 2 v (slabInterior T))
    (hp : LocallyIntegrableOn p (slabInterior T) volume)
    (hFlux : LocallyIntegrableOn (fun z => vectorFlux (c z) (v z) (w z) (p z))
      (slabInterior T) volume)
    (hSource : LocallyIntegrableOn (fun z => (c z)⁻¹^2*f z+
      2*(spatialDivergence v z-materialDerivative v c z/c z)*p z) (slabInterior T) volume)
    (hV : MemLp v ⊤ (slabVolume T)) (hGrad : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hWLp : MemLp w 2 (slabVolume T)) (hFLp : MemLp Fext 2 (slabVolume T))
    (hP : MemLp (fun z => c z^3*p z) 2 (slabVolume T))
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => S l t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => S₁ l t))
    (hSt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (S l)) (S₁ l t) (Icc 0 T) t)
    (c₁ : Icc (0:ℝ) T → Space → ℝ) (v₁ : Icc (0:ℝ) T → Space → Space)
    (hc₁ : ∀ t, ContDiff ℝ ∞ (c₁ t)) (hv₁ : ∀ t, ContDiff ℝ ∞ (v₁ t))
    (hc₁W : ∀ m, HasContinuousBoundedSpatialDerivativesTo m c₁)
    (hv₁W : ∀ m, HasContinuousBoundedSpatialDerivativesTo m v₁)
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x)) :
    let I := Icc (0:ℝ) T
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let c₀ (t : I) (x : Space) := c (t,x)
    let v₀ (t : I) (x : Space) := v (t,x)
    let Uphys (z : SpaceTime) := energyPairMap (χ z*(c z^2*p z),χ z • w z)
    let Sphys (z : SpaceTime) := energyPairMap (χ z*f z,χ z • Fext z)
    (∀ t, ContDiff ℝ ∞ (c₀ t)) → (∀ t, ContDiff ℝ ∞ (v₀ t)) →
    (∀ m, HasContinuousBoundedSpatialDerivativesTo m c₀) →
    (∀ m, HasContinuousBoundedSpatialDerivativesTo m v₀) →
    (∀ l (t : I) x, HasDerivWithinAt
      (fun s => orderedDerivative l (c₀ (projIcc 0 T hT.le s)) x)
      (orderedDerivative l (c₁ t) x) I t) →
    (∀ l (t : I) x, HasDerivWithinAt
      (fun s => orderedDerivative l (v₀ (projIcc 0 T hT.le s)) x)
      (orderedDerivative l (v₁ t) x) I t) →
    AEStronglyMeasurable Uphys σ → AEStronglyMeasurable Sphys σ →
    (∀ᵐ t ∂timeMeasure T, (fun x => Uphys (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (U []) t : Space → AcousticFibre)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => Sphys (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ (t : I), Continuous (fun x : Space => Sphys (t,x))) →
    (∀ (t : I), (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => Sphys (t,x)) →
    ∃ (vCorr : SpaceTime → Space) (cCorr : SpaceTime → ℝ),
      ContDiff ℝ 2 vCorr ∧ ContDiff ℝ 2 cCorr ∧
      (∀ (t : I), ContDiff ℝ ∞ (fun x : Space => vCorr (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => cCorr (t,x))) ∧
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        χ (t,x) • energyPairMap (cCorr (t,x),vCorr (t,x))) ∧
      (∀ (t : I) x, soundLinearization v c vCorr cCorr (t,x) = (Fext (t,x),f (t,x))) ∧
      (acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 → ∀ x, cCorr (0,x) = 0) := by
  intro I σ χ c₀ v₀ Uphys Sphys hc₀ hv₀ hcW hvW hCt hVt hUm hSm hUrep hSrep hScont hS₀
  let g := conjugatingLogGradient a R
  let Z (z : SpaceTime) := energyPairMap (c z,v z)
  let C (z : SpaceTime) := soundPhysicalConservativeCoefficient g
    (fun x => c (z.1,x)) (fun x => v (z.1,x)) none z.2
  have hCf (m : ℕ) :=
    soundPhysicalConservativeCoefficient_spatial_path a hR c₀ v₀ hc₀ hv₀ hcW hvW none m
  have hCs (t : I) : ContDiff ℝ ∞ (fun x => C (t,x)) := (hCf 0).1 t
  have hCW (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => C (t,x)) := (hCf m).2
  have hZs (t : I) : ContDiff ℝ ∞ (fun x => Z (t,x)) :=
    energyPairMap.contDiff.comp ((hc₀ t).prodMk (hv₀ t))
  let A := energyPairMap.comp (inl ℝ ℝ Space)
  let B := energyPairMap.comp (inr ℝ ℝ Space)
  have hZform : (fun (t : I) x => A (c₀ t x)+B (v₀ t x)) = fun (t : I) x => Z (t,x) := by
    funext t x
    change energyPairMap (c₀ t x,0)+energyPairMap (0,v₀ t x) = energyPairMap (c₀ t x,v₀ t x)
    rw [← map_add]
    simp
  have hZW (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => Z (t,x)) := by
    rw [← hZform]
    exact ((hcW m).map A hc₀).add ((hvW m).map B hv₀) (fun t => A.contDiff.comp (hc₀ t))
      (fun t => B.contDiff.comp (hv₀ t))
  have hMeas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : SpaceTime → E)
      (h : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : I) x => z (t,x))) :
      AEStronglyMeasurable z σ := by
    obtain ⟨X,hX,hX₀⟩ := h [] le_rfl
    let z₀ (y : SpaceTime) := X (projIcc 0 T hT.le y.1) y.2
    have hz : Continuous z₀ := continuous_eval.comp
      ((hX.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
    apply hz.aestronglyMeasurable.congr
    have hI : ∀ᵐ y ∂σ, (y : SpaceTime).1 ∈ I :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc |>.mono fun _ h => Ioc_subset_Icc_self h)
    filter_upwards [hI] with y hy
    obtain ⟨t,x⟩ := y
    change X (projIcc 0 T hT.le t) x = _
    rw [projIcc_of_mem hT.le hy]
    exact hX₀ ⟨t,hy⟩ x
  have hEq := hPair.weightedFibre_weakBalance hcA hcPos hvA hp hFlux hSource hV hGrad hWLp hFLp hP
    (a := a) (R := R)
  obtain ⟨M,M₁,hMrep,_,hMt,hM,hM₁⟩ :=
    exists_soundPhysicalConservativeMultipliers hT a hR c₀ c₁ v₀ v₁ hc₀ hv₀ hc₁ hv₁ hcW hvW hc₁W hv₁W hCt hVt
  have hMC (t : I) (q : EnergySpace) : (M none [] t q : Space → AcousticFibre) =ᵐ[volume] fun x => C (t,x) (q x) :=
    hMrep none [] t q
  have hMA (j : Fin 3) (t : I) (q : EnergySpace) : (M (some j) [] t q : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis j) (Z (t,x)) (q x) := hMrep (some j) [] t q
  obtain ⟨q,hq,hqs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  let u₀ (t : I) (x : Space) := q [] t x
  let f₀ (t : I) (x : Space) := Sphys (t,x)
  obtain ⟨vCorr,cCorr,hvCorr,hcCorr,hSpatial,hSame,hEquation,hInit⟩ :=
    exists_classicalSoundCorrection_of_weightedConservativeWeakBalance hT a hR c v U S S₁
      hU hS hS₁ hSt Z Uphys Sphys C hZs hCs hZW hCW (hMeas Z (hZW 0)) hUm hSm
      (hMeas C (hCW 0)) hUrep hSrep hEq M M₁ hM hM₁ hMt hMC hMA u₀ f₀ (hqs []) (hq [])
      hS₀ (by intro t x; rfl) hScont hc hv hc₀ hv₀ (by intro t x; rfl)
  refine ⟨vCorr,cCorr,hvCorr,hcCorr,hSpatial,hSame,?_,hInit⟩
  intro t x
  let p₀ : SpaceTime := (t,x)
  let L := soundLinearization v c vCorr cCorr p₀
  have he : χ p₀ • energyPairMap (L.2,L.1) = χ p₀ • energyPairMap (f p₀,Fext p₀) := by
    have h := hEquation t x
    dsimp only [f₀,Sphys] at h
    rw [← map_smul] at h
    exact h
  have hcancel (q : AcousticFibre) : (χ p₀)⁻¹ • (χ p₀ • q) = q := by
    rw [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul]
  have hpair : energyPairMap (L.2,L.1) = energyPairMap (f p₀,Fext p₀) := by
    have h := congrArg (fun q : AcousticFibre => (χ p₀)⁻¹ • q) he
    simpa only [hcancel] using h
  exact Prod.ext (congrArg (fun u : AcousticFibre => u.snd) hpair) (congrArg (fun u : AcousticFibre => u.fst) hpair)

end ChaplyginBlowup.Acoustic
