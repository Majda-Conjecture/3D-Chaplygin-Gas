import ChaplyginBlowup.AcousticFiniteSameWeightedDrive
import ChaplyginBlowup.AcousticOriginalSlabCoefficients
import ChaplyginBlowup.AcousticExistingDriveWeakEvolution
import ChaplyginBlowup.AcousticPhysicalFeedbackMembership
import ChaplyginBlowup.AcousticFiniteFeedbackContinuousPath
import ChaplyginBlowup.AcousticWeightedScalarMembership
import ChaplyginBlowup.AcousticDensitySlabCoefficients
import ChaplyginBlowup.AcousticWeakBalanceCongr
import ChaplyginBlowup.AcousticNeumannDriveMembership

/-! Identify the finite acoustic trace for the original Neumann drive
using the physical coefficients and the original mass and pressure equations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 24000000 in
theorem FiniteAcousticSlabSolution.rep_original_neumann_energy
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ ∞ (Function.uncurry c) (slabInterior T))
    (hVc : ContDiffOn ℝ ∞ (Function.uncurry v) (slabInterior T))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMin : ∀ t x, c₀ ≤ c t x)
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
    {f : SpaceTime → ℝ} {F : SpaceTime → Space}
    (D' : JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space))
    (H u : MassSlabL2 T (fun z => (c z.1 z.2)⁻¹))
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v)
      (fun z => (c z.1 z.2)^2*(D' z).fst)
      (ordinaryJacobiPressureForcing (Function.uncurry v) (fun z => (c z.1 z.2)⁻¹) 0 H u))
    (hZero : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0)
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (U : FiniteAcousticSlabSolution S m a R (Function.uncurry c) (Function.uncurry v)
      E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (hPr : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c t y) (v t y))
    (hLo : ∀ (t : Icc (0:ℝ) T) (q : EnergySpace), (S.lower t q : Space → AcousticFibre) =ᵐ[volume]
      fun y => acousticLower (divergence (v t) y) (gradient (c t) y) (fderiv ℝ (v t) y) (q y))
    (hcSlice : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (c t))
    (hvSlice : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (v t))
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c t x-1,v t x)) :
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    let ρ (z : SpaceTime) := (c' z)⁻¹
    let γ := relativeMassResidual ρ v'
    let D := weightedScalarBase a R c' f u
    MemLp γ ∞ (slabVolume T) →
    AEStronglyMeasurable (fun z => c' z^2*D z) ((timeMeasure T).prod (volume : Measure Space)) →
    WeakBalanceOn (Ioo 0 T) Y.state.p (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => D z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    IsMassSource (timeMeasure T) (fun t x => ρ (t,x)) (fun z =>
      weightedPressureBase a R v' u F γ z+weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) Y.source →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), E [] t x = energyPairMap
      (c' (t,x)^2*D (t,x),weightedPressureBase a R v' u F γ (t,x))) →
    ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c t x)^2)⁻¹*(U.spatialTrace [] t x).fst,(U.spatialTrace [] t x).snd) := by
  intro c' v' ρ γ D hγ hDm hMass hPressure hE
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let γ' (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
  have hPos (t : ℝ) (x : Space) : 0 < c t x := hc₀.trans_le (hMin t x)
  have hUpper (t : ℝ) (x : Space) : c t x ≤ C := (le_abs_self _).trans (hC t x)
  have hCpos : 0 < (C:ℝ) := (hPos 0 0).trans_le (hUpper 0 0)
  have hC₀ (z : SpaceTime) : c' z ≠ 0 := (hPos z.1 z.2).ne'
  have hEq : γ =ᵐ[slabVolume T] γ' := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) (slabInterior T).isOpen.measurableSet]
      with z hz
    exact relativeMassResidual_inv_sound
      ((hCc.contDiffAt ((slabInterior T).isOpen.mem_nhds hz)).differentiableAt (by simp)) (hC₀ z)
  have hEq' : γ =ᵐ[μ] γ' := by simpa only [μ,τ,← slabVolume_eq_prod T] using hEq
  have hMass' := hMass.congr_slab
    (b' := fun z => D z+weightedScalarOperator a R c' γ' v' z (Y.state.p z,Y.state.q z))
    EventuallyEq.rfl EventuallyEq.rfl (hEq'.mono fun z hz => by simp only [weightedScalarOperator_apply,hz])
  have hPressure' := hPressure.congr_raw
    (K := fun z => weightedPressureBase a R v' u F γ' z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z))
    (hEq'.mono fun z hz => by simp only [weightedPressureBase,hz])
  have hE' : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), E [] t x = energyPairMap
      (c' (t,x)^2*D (t,x),weightedPressureBase a R v' u F γ' (t,x)) := by
    filter_upwards [hE,Measure.ae_ae_of_ae_prod hEq'] with t ht hg
    filter_upwards [ht,hg] with x hx hγx
    rw [hx]
    simp only [weightedPressureBase,hγx]
  let A := (productL2Slices (E := AcousticFibre) (μ := τ) (ν := (volume : Measure Space))).symm (E [])
  let fst := WithLp.fstL 2 ℝ ℝ Space
  have hA : MemLp (fun z => (A z).fst) 2 μ := fst.lipschitz.comp_memLp fst.map_zero (Lp.memLp A)
  have hDAE : (fun z => (A z).fst) =ᵐ[μ] fun z => c' z^2*D z := by
    apply ae_eq_of_timeSlices hA.1 hDm
    filter_upwards [hE,joint_representative_ae (E [])] with t ht hA'
    filter_upwards [ht,hA'] with x hx hAx
    change E [] t x = A (t,x) at hAx
    rw [← hAx,hx]
    rfl
  have hD : MemLp (fun z => c' z^2*D z) 2 (slabVolume T) := by
    rw [slabVolume_eq_prod]
    exact (memLp_congr_ae hDAE).mp hA
  have hc₂ : MemLp (fun z => c' z^2) ∞ (slabVolume T) := by
    apply memLp_top_of_bound (hCm.pow_const 2).aestronglyMeasurable ((C:ℝ)^2)
    exact Eventually.of_forall fun z => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC z.1 z.2) 2
  have hInv : MemLp (fun z => (c' z^2)⁻¹) ∞ (slabVolume T) := by
    apply memLp_top_of_bound (hCm.pow_const 2).inv.aestronglyMeasurable ((c₀^2)⁻¹)
    exact Eventually.of_forall fun z => by
      change ‖(c' z^2)⁻¹‖ ≤ (c₀^2)⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      exact inv_anti₀ (sq_pos_of_pos hc₀) (pow_le_pow_left₀ hc₀.le (hMin z.1 z.2) 2)
  have hρ (t : ℝ) : MemLp (fun x => (c t x)⁻¹) ∞ (volume : Measure Space) := by
    apply memLp_top_of_bound ((hc t).continuous.measurable.inv.aestronglyMeasurable) c₀⁻¹
    exact Eventually.of_forall fun x => by
      change ‖(c t x)⁻¹‖ ≤ c₀⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos t x).le)]
      exact inv_anti₀ hc₀ (hMin t x)
  have hDensityPos : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (C:ℝ)⁻¹ ≤ (c t x)⁻¹ :=
    Eventually.of_forall fun t => Eventually.of_forall fun x => inv_anti₀ (hPos t x) (hUpper t x)
  have hB₂ (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 2 (fun l => B l t) :=
    fun l e hl => hB t l e (hl.trans_le (by omega))
  have hB₃ (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 3 (fun l => B l t) :=
    fun l e hl => hB t l e (hl.trans_le (by omega))
  have hPath := soundDensity_projection_continuousOn_of_background (c := c') (v := v') hc₀
    hcSlice (fun t => hMin t) hvSlice B hB₂ hB₀ (fun t => (hρ t).1.aemeasurable) hSmall
  obtain ⟨hK,hKJoint⟩ := weightedSymmetricAcousticFeedback_memLp (a := a) (c := c') (v := v') hR hc hv hCc hVc
    hC₀ (fun z => hC z.1 z.2) (fun z => hV z.1 z.2) (fun z => hKv z.1 z.2)
  have hKc' := weightedSymmetricAcousticFeedback_continuousOn_of_finiteTrace (a := a) (c := c') (v := v') hR
    (fun t x => hC₀ (t,x)) hcSlice hvSlice B hB₃ hB₀ hK
  obtain ⟨hb,hd⟩ := Y.weighted_scalar_rhs_memLp (a := a) (R := R) (f := f) (u := u)
    (Eventually.of_forall hC₀) hc₂ hInv ((memLp_congr_ae hEq).mp hγ) hKJoint hD
  have hDv : MemLp (velocityJacobian v') ∞ (slabVolume T) := by
    have hO := (slabInterior T).isOpen
    apply memLp_top_of_bound ((velocityJacobian_contDiffOn hO hVc).continuousOn.aestronglyMeasurable
      hO.measurableSet) (Kv:ℝ)
    exact Eventually.of_forall fun z => hKv z.1 z.2
  have hMassPos : ∀ᵐ z ∂slabVolume T, (C:ℝ)⁻¹ ≤ ρ z :=
    Eventually.of_forall fun z => inv_anti₀ (hPos z.1 z.2) (hUpper z.1 z.2)
  have hDrives := neumannAcousticDrive_memLp (inv_pos.mpr hCpos) hMassPos hc₂ hDv hγ D' H u
  let f₀ (z : SpaceTime) := (c z.1 z.2)^2*(D' z).fst
  let J₀ := ordinaryJacobiPressureForcing v' ρ 0 H u
  have hRead := @AcousticDriveSolution.exists_symmetricWeakEvolution_of_zero_drive_estimate
    T hT c v hc hv hCc hVc hCm hVm c₀ hc₀ hMin C V Kc Kv hC hV hKc hKv
    Lc Lv Ldc Ldv hLc hLv hLdc hLdv hSmall f₀ J₀ hDrives.1 hDrives.2 Y hZero
  obtain ⟨W,G,_,hWeak,hW,hG⟩ := hRead
  obtain ⟨hP,hL⟩ := physicalAcousticSlab_matches_coefficients c v hc hv hC hV hKc hKv
    hLc hLv hLdc hLdv S hPr hLo
  have he := U.eq_trace_of_original_weightedDrive (f := f) (u := u) (F := F) hT
    (inv_pos.mpr hCpos) Y W G hWeak hP hL (fun t x => hC₀ (t,x)) hW hG hρ hDensityPos
    (fun t => inv_pos.mpr (hPos t 0)) hSmall hPath hK hKc' hb hd hMass' hPressure' hE'
  intro t
  rw [he]
  exact hW t

end ChaplyginBlowup.Acoustic
