import ChaplyginBlowup.AcousticFiniteWholeSlab
import ChaplyginBlowup.AcousticFiniteKineticTrace
import ChaplyginBlowup.AcousticFiniteOriginalNeumannTrace
import ChaplyginBlowup.AcousticOriginalPressureClosedSlab
import ChaplyginBlowup.AcousticMassBalanceL2
import ChaplyginBlowup.AcousticPhysicalFeedbackMembership
import ChaplyginBlowup.AcousticExistingDriveWeakEvolution

/-! Construct the inputs of the acoustic order estimate on the selected
original drive after recovery of the velocity. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 24500000 in
/-- Construct the current acoustic and pressure jets of the selected
original drive. The closed-slab finite solve is identified with that drive
by the physical weak equation and the zero-drive estimate. -/
private theorem AcousticDriveSolution.exists_original_orderStep_inputs_of_recovered_velocity_contDiffOne_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ 1 (Function.uncurry c) (slabInterior T))
    (hVc : ContDiffOn ℝ 1 (Function.uncurry v) (slabInterior T))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (hMin : 0 < cMin) (hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {fDrive f : SpaceTime → ℝ} {JDrive u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) fDrive JDrive)
    (hfDrive : MemLp fDrive 2 (labelSlabMeasure T)) (hJDrive : MemLp JDrive 2 (labelSlabMeasure T))
    (hZero : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c' (I ×ˢ (univ : Set Space)) →
    ContinuousOn γ (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ s : I, ContDiff ℝ ∞ (c s)) → (∀ s : I, ContDiff ℝ ∞ (v s)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (m+1) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c s x-1,v s x)) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (5 ≤ m ∨ ((∀ s, HasSpatialWeakDerivativesTo (m+3) (fun j => B j s)) ∧
      (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun j => Γ j s)))) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f u z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    let J (z : SpaceTime) := weightedPressureBase a R v' u F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)
    IsMassSource τ ρ J Y.source →
    ∃ (W : List Space → Trace T EnergySpace) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m (C:ℝ)⁻¹ ρ hρ A Y.source H),
      W [] = Y.energyTrace ∧ (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (D.raw []) t x = J (t,x)) ∧
      MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2) ∞ (labelSlabMeasure T) := by
  intro c' v' ρ γ I τ hContinuous hγ hcs hvs hγs B Γ U X hB hΓ hB₀ hΓ₀ hMode hU hU₀ hX hX₀ hMass J hPressure
  have hPos (t : ℝ) (x : Space) : 0 < c t x := hMin.trans_le (hLower t x)
  have hUpper (t : ℝ) (x : Space) : c t x ≤ C := (le_abs_self _).trans (hC t x)
  have hCpos : 0 < (C:ℝ) := (hPos 0 0).trans_le (hUpper 0 0)
  have hNonzero (z : SpaceTime) : c' z ≠ 0 := (hPos z.1 z.2).ne'
  obtain ⟨S,E,hPr,hLo,_,hE,⟨Z⟩⟩ := hMode.elim
    (fun h => exists_acousticFinite_wholeSlabSolution_of_recoveredVelocity
      basis (a := a) (c := c') (v := v') (γ := γ) (f := f) (u := u) (F := F) hT hR hMin hCpos h hContinuous
      hcs (fun s => hLower s) (fun s => hUpper s) hvs hγs B Γ hB hΓ hB₀ hΓ₀ U hU hU₀ X hX hX₀)
    (fun h => exists_acousticFinite_fixedWholeSlabSolution_of_recoveredVelocity
      basis (a := a) (c := c') (v := v') (γ := γ) (f := f) (u := u) (F := F) hT hR hMin hCpos hm hContinuous
      hcs (fun s => hLower s) (fun s => hUpper s) hvs hγs B Γ h.1 h.2 hB₀ hΓ₀ U hU hU₀ X hX hX₀)
  have hRead := @AcousticDriveSolution.exists_symmetricWeakEvolution_of_zero_drive_estimate_of_contDiffOne
    T hT c v hc hv hCc hVc hCm hVm cMin hMin hLower C V Kc Kv hC hV hKc hKv
    Lc Lv Ldc Ldv hLc hLv hLdc hLdv hSmall fDrive JDrive hfDrive hJDrive Y hZero
  obtain ⟨W₀,G,_,hWeak,hW₀rep,hG⟩ := hRead
  obtain ⟨hP,hL⟩ := physicalAcousticSlab_matches_coefficients c v hc hv hC hV hKc hKv
    hLc hLv hLdc hLdv S hPr hLo
  have hρ (t : ℝ) : MemLp (ρ t) ∞ (volume : Measure Space) := by
    apply memLp_top_of_bound ((hc t).continuous.measurable.inv.aestronglyMeasurable) cMin⁻¹
    exact Eventually.of_forall fun x => by
      change ‖(c t x)⁻¹‖ ≤ cMin⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos t x).le)]
      exact inv_anti₀ hMin (hLower t x)
  have hρPos : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (C:ℝ)⁻¹ ≤ ρ t x :=
    Eventually.of_forall fun t => Eventually.of_forall fun x => inv_anti₀ (hPos t x) (hUpper t x)
  have hB₂ (s : I) : HasSpatialWeakDerivativesTo 2 (fun l => B l s) :=
    fun l e hl => hB s l e (by omega)
  have hB₃ (s : I) : HasSpatialWeakDerivativesTo 3 (fun l => B l s) :=
    fun l e hl => hB s l e (by omega)
  have hPath := soundDensity_projection_continuousOn_of_background (c := c') (v := v') hMin
    hcs (fun s => hLower s) hvs B hB₂ hB₀ (fun t => (hρ t).1.aemeasurable) hSmall
  obtain ⟨hK,_⟩ := weightedSymmetricAcousticFeedback_memLp_of_contDiffOne
    (T := T) (a := a) (c := c') (v := v') hR
    hc hv hCc hVc hNonzero (fun z => hC z.1 z.2) (fun z => hV z.1 z.2) (fun z => hKv z.1 z.2)
  have hKc' := weightedSymmetricAcousticFeedback_continuousOn_of_finiteTrace (a := a) (c := c') (v := v') hR
    (fun s x => hNonzero (s,x)) hcs hvs B hB₃ hB₀ hK
  obtain ⟨hb,hd⟩ := Y.weightedMassSources_memLp_of_balance (a := a) (R := R) (f := f) (u := u)
    hγ hγs Γ (fun s l e hl => hΓ s l e (by omega)) hΓ₀ hMass
  have hSame₀ := Z.eq_trace_of_original_weightedDrive (f := f) (u := u) (F := F) hT
    (inv_pos.mpr hCpos) Y W₀ G hWeak hP hL (fun s x => hNonzero (s,x)) hW₀rep hG hρ hρPos
    (fun t => inv_pos.mpr (hPos t 0)) hSmall hPath hK hKc' hb hd hMass hPressure hE
  have hSame (s : I) : (Y.energyTrace s : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c s x)^2)⁻¹*(Z.spatialTrace [] s x).fst,(Z.spatialTrace [] s x).snd) := by
    simpa only [hSame₀] using hW₀rep s
  obtain ⟨W,hW₀,hW⟩ := Y.exists_kineticTraceJets_of_finite_slices m hMin hcs
    (fun s => hLower s) B hB hB₀ hvs Z.spatialTrace Z.spatialDerivatives hSame
  have hEvec := hE.mono fun _ ht => ht.mono fun _ hx => congrArg (fun q : AcousticFibre => q.snd) hx
  obtain ⟨A,H,D,hRaw,_⟩ := hMode.elim
    (fun h => Z.exists_original_pressureSpatialData_on_closedSlab basis hT hR h hMin hCpos Y
      hContinuous hcs hvs (fun s => hLower s) (fun s => hUpper s) B hB hB₀ hSame hEvec hρ hPressure)
    (fun h => Z.exists_original_fixedPressureSpatialData_on_closedSlab basis hT hR hm hMin hCpos Y
      hContinuous hcs hvs (fun s => hLower s) (fun s => hUpper s) B h.1 hB₀ hSame hEvec hρ hPressure)
  have hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2) ∞ (labelSlabMeasure T) := by
    simpa only [ρ,inv_inv,Function.uncurry] using densityOperator_memLp_on_slab (T := T) (C := (C:ℝ)) hCm
      (fun t _ x => hC t x)
  exact ⟨W,hρ,A,H,D,hW₀,hW,hRaw.mono fun _ ht => ht.symm,hInv⟩

set_option maxHeartbeats 24500000 in
/-- Construct the current acoustic and pressure jets of the selected
original drive. The closed-slab finite solve is identified with that drive
by the physical weak equation and the zero-drive estimate. -/
theorem AcousticDriveSolution.exists_original_orderStep_inputs_of_recovered_velocity_contDiffOne
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ 1 (Function.uncurry c) (slabInterior T))
    (hVc : ContDiffOn ℝ 1 (Function.uncurry v) (slabInterior T))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (hMin : 0 < cMin) (hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {fDrive f : SpaceTime → ℝ} {JDrive u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) fDrive JDrive)
    (hfDrive : MemLp fDrive 2 (labelSlabMeasure T)) (hJDrive : MemLp JDrive 2 (labelSlabMeasure T))
    (hZero : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c' (I ×ˢ (univ : Set Space)) →
    ContinuousOn γ (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ s : I, ContDiff ℝ ∞ (c s)) → (∀ s : I, ContDiff ℝ ∞ (v s)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (m+1) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c s x-1,v s x)) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f u z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    let J (z : SpaceTime) := weightedPressureBase a R v' u F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)
    IsMassSource τ ρ J Y.source →
    ∃ (W : List Space → Trace T EnergySpace) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m (C:ℝ)⁻¹ ρ hρ A Y.source H),
      W [] = Y.energyTrace ∧ (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (D.raw []) t x = J (t,x)) ∧
      MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2) ∞ (labelSlabMeasure T) := by
  intro c' v' ρ γ I τ hContinuous hγ hcs hvs hγs B Γ U X hB hΓ hB₀ hΓ₀ hU hU₀ hX hX₀ hMass J hPressure
  exact AcousticDriveSolution.exists_original_orderStep_inputs_of_recovered_velocity_contDiffOne_aux basis (a := a) (f := f) (u := u) (F := F) hT hR (by omega) c v hc hv hCc hVc hCm hVm hMin hLower
    hC hV hKc hKv hLc hLv hLdc hLdv hSmall Y hfDrive hJDrive hZero
    hContinuous hγ hcs hvs hγs B Γ U X hB hΓ hB₀ hΓ₀ (Or.inl hm) hU hU₀ hX hX₀ hMass hPressure

set_option maxHeartbeats 24500000 in
/-- Construct the current acoustic and pressure jets of the selected
original drive. The closed-slab finite solve is identified with that drive
by the physical weak equation and the zero-drive estimate. -/
theorem AcousticDriveSolution.exists_original_fixedOrderStep_inputs_of_recovered_velocity_contDiffOne
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ 1 (Function.uncurry c) (slabInterior T))
    (hVc : ContDiffOn ℝ 1 (Function.uncurry v) (slabInterior T))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (hMin : 0 < cMin) (hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {fDrive f : SpaceTime → ℝ} {JDrive u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) fDrive JDrive)
    (hfDrive : MemLp fDrive 2 (labelSlabMeasure T)) (hJDrive : MemLp JDrive 2 (labelSlabMeasure T))
    (hZero : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c' (I ×ˢ (univ : Set Space)) →
    ContinuousOn γ (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ s : I, ContDiff ℝ ∞ (c s)) → (∀ s : I, ContDiff ℝ ∞ (v s)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (m+3) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c s x-1,v s x)) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f u z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    let J (z : SpaceTime) := weightedPressureBase a R v' u F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)
    IsMassSource τ ρ J Y.source →
    ∃ (W : List Space → Trace T EnergySpace) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m (C:ℝ)⁻¹ ρ hρ A Y.source H),
      W [] = Y.energyTrace ∧ (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (D.raw []) t x = J (t,x)) ∧
      MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2) ∞ (labelSlabMeasure T) := by
  intro c' v' ρ γ I τ hContinuous hγ hcs hvs hγs B Γ U X hB hΓ hB₀ hΓ₀ hU hU₀ hX hX₀ hMass J hPressure
  exact AcousticDriveSolution.exists_original_orderStep_inputs_of_recovered_velocity_contDiffOne_aux basis (a := a) (f := f) (u := u) (F := F) hT hR hm c v hc hv hCc hVc hCm hVm hMin hLower
    hC hV hKc hKv hLc hLv hLdc hLdv hSmall Y hfDrive hJDrive hZero
    hContinuous hγ hcs hvs hγs B Γ U X (fun t l e hl => hB t l e (hl.trans_le (Nat.le_succ _)))
    (fun t l e hl => hΓ t l e (hl.trans_le (Nat.le_succ _))) hB₀ hΓ₀ (Or.inr ⟨hB,hΓ⟩)
    hU hU₀ hX hX₀ hMass hPressure

theorem AcousticDriveSolution.exists_original_orderStep_inputs_of_recovered_velocity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ ∞ (Function.uncurry c) (slabInterior T))
    (hVc : ContDiffOn ℝ ∞ (Function.uncurry v) (slabInterior T))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (hMin : 0 < cMin) (hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {fDrive f : SpaceTime → ℝ} {JDrive u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) fDrive JDrive)
    (hfDrive : MemLp fDrive 2 (labelSlabMeasure T)) (hJDrive : MemLp JDrive 2 (labelSlabMeasure T))
    (hZero : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c' (I ×ˢ (univ : Set Space)) →
    ContinuousOn γ (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ s : I, ContDiff ℝ ∞ (c s)) → (∀ s : I, ContDiff ℝ ∞ (v s)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (m+1) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c s x-1,v s x)) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f u z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    let J (z : SpaceTime) := weightedPressureBase a R v' u F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)
    IsMassSource τ ρ J Y.source →
    ∃ (W : List Space → Trace T EnergySpace) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m (C:ℝ)⁻¹ ρ hρ A Y.source H),
      W [] = Y.energyTrace ∧ (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (D.raw []) t x = J (t,x)) ∧
      MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2) ∞ (labelSlabMeasure T) :=
  AcousticDriveSolution.exists_original_orderStep_inputs_of_recovered_velocity_contDiffOne basis hT hR hm c v hc hv
    (hCc.of_le (by simp)) (hVc.of_le (by simp)) hCm hVm hMin hLower
    hC hV hKc hKv hLc hLv hLdc hLdv hSmall Y hfDrive hJDrive hZero

end ChaplyginBlowup.Acoustic
