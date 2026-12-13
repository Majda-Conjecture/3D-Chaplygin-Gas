import ChaplyginBlowup.PhysicalWeightErrorSharp
import ChaplyginBlowup.AcousticWeakMomentumWeight
import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.JacobiOrdinarySolution
import Mathlib.Tactic.Module

/-! The zero-order weighted inverse solves both original weak equations.
The scalar coordinate here is minus the density perturbation, so that
a sound-speed source (f_c) corresponds to the scalar source (c^{-2}f_c). -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace ContDiff InnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem conjugatedJacobi_drift_force (a R : ℝ) (c p : SpaceTime → ℝ)
    (v u q F : SpaceTime → Space) (z : SpaceTime) :
    let g := conjugatingLogGradient a R z.2
    let b := ⟪v z,g⟫_ℝ
    let G₀ := conjugatingWeight a R z.2 • F z+
      (physicalWeightError a R c v z (energyPairMap (p z,u z+q z))).snd-
      velocitySkew v z (q z)
    G₀-b • u z = conjugatingWeight a R z.2 • F z+weightedPressureOperator a R c v z (p z,q z) := by
  intro g b G₀
  dsimp only [G₀]
  rw [physicalWeightError_apply,weightedPressureOperator_apply]
  unfold conjugatingPressureSource
  simp only [energyPairMap,ContinuousLinearEquiv.coe_coe,WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst,WithLp.toLp_snd,Prod.fst,Prod.snd,smul_add,b,g]
  abel

theorem conjugatedJacobi_pressureForcing (a R : ℝ) (c p : SpaceTime → ℝ)
    (v u q F : SpaceTime → Space) (x : SpaceTime) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let F' (z : SpaceTime) :=
      conjugatingWeight a R z.2 • F z+
        (physicalWeightError a R c v z (energyPairMap (p z,u z+q z))).snd -
        velocitySkew v z (q z)
    ordinaryJacobiPressureForcing v ρ 0 F' u x =
      weightedPressureBase a R v u F γ x+weightedPressureOperator a R c v x (p x,q x) := by
  intro ρ γ F'
  unfold ordinaryJacobiPressureForcing
  have hZero : ((0 : SpaceTime → ℝ) x) • (1 : Space →L[ℝ] Space) = 0 := by
    ext1 y
    change ((0 : SpaceTime → ℝ) x) • y = (0 : Space)
    simp only [Pi.zero_apply,zero_smul]
  rw [hZero,add_zero]
  dsimp only [F']
  rw [physicalWeightError_apply,weightedPressureOperator_apply]
  unfold weightedPressureBase conjugatingPressureSource
  simp only [energyPairMap,ContinuousLinearEquiv.coe_coe,WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst,WithLp.toLp_snd,Prod.fst,Prod.snd,sub_apply,add_apply,smul_apply,
    id_apply,one_apply_eq_self,smul_add,add_smul]
  dsimp only [γ]
  module

theorem conjugatedAcoustic_scalarForcing (a R : ℝ) (c p γ f : SpaceTime → ℝ)
    (v u q : SpaceTime → Space) (x : SpaceTime) :
    (c x)⁻¹^2*conjugatingWeight a R x.2*f x+
      (physicalWeightError a R c v x (energyPairMap (p x,u x+q x))).fst+2*γ x*p x =
      weightedScalarBase a R c f u x+weightedScalarOperator a R c γ v x (p x,q x) := by
  rw [physicalWeightError_apply,weightedScalarOperator_apply]
  unfold weightedScalarBase conjugatingScalarSource
  simp only [energyPairMap,ContinuousLinearEquiv.coe_coe,WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst,WithLp.toLp_snd,Prod.fst,Prod.snd,inner_add_right]
  ring

private theorem weightDrift_memLp {T a R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (v : SpaceTime → Space) (hv : AEStronglyMeasurable v (slabVolume T))
    (hV : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ K) :
    MemLp (fun z => ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ) ⊤ (slabVolume T) := by
  have hg : Continuous (fun z : SpaceTime => conjugatingLogGradient a R z.2) :=
    (conjugatingLogGradient_contDiff a hR).continuous.comp continuous_snd
  apply memLp_top_of_bound (hv.inner (𝕜 := ℝ) hg.aestronglyMeasurable) (K*(|a|/(2*R)))
  filter_upwards [hV] with z hz
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hz
    (conjugatingWeight_log_gradient_bounds a hR z.2).1 (norm_nonneg _) hK)

set_option maxHeartbeats 12000000 in
theorem exists_weightedChaplyginEnergyInverse_of_contDiffTwo_of_max_with_equations {T a R K I : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ K)
    (G : SlabEnergy T →L[ℝ] Trace T EnergySpace)
    (hG : ‖G‖ ≤ I) (hSmall : I*((K*|a|/2)*Real.sqrt T/R) ≤ 1/2)
    (hSolve : ∀ f : SlabEnergy T,
      acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (G f)
      IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
        (fun z => (U z).fst) (fun z => (U z).snd)) :
    ∃ (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖L‖ ≤ 2*I ∧
      ‖E‖ ≤ (K*|a|/2)*Real.sqrt T/R ∧
      (∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E U (t,x) = physicalWeightError a R c v (t,x) ((traceExtension hT.le U t : EnergySpace) x)) ∧
      (∀ f, L f = G (f+E (L f)) ∧ ∀ U, U = G (f+E U) → U = L f) ∧
      ∀ f : SlabEnergy T,
      ‖f+E (L f)‖ ≤ 2*‖f‖ ∧
      L f = G (f+E (L f)) ∧
      acousticScalarL2 (L f (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (L f)
      ((E (L f) : SlabEnergy T) : SpaceTime → AcousticFibre)
        =ᵐ[(timeMeasure T).prod volume] (fun z => physicalWeightError a R c v z (U z)) ∧
      let χ := conjugatingWeight a R
      IsWeakChaplyginPair T c v
        (fun z => (χ z.2)⁻¹*(f z).fst) (fun z => (χ z.2)⁻¹ • (f z).snd)
        (fun z => (χ z.2)⁻¹*(U z).fst) (fun z => (χ z.2)⁻¹ • (U z).snd) := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  have hμ : slabVolume T = μ := slabVolume_eq_prod T
  obtain ⟨E,hEN,hE⟩ := exists_physicalWeightError_traceMap_of_max hT.le hR hK c v hM hBd
  obtain ⟨L,hL,hFixed⟩ := exists_weightedNeumannInverse G E hI hG hEN hSmall
  refine ⟨E,L,hL,hEN,hE,hFixed,?_⟩
  intro f
  have hEbound : 0 ≤ (K*|a|/2)*Real.sqrt T/R := (norm_nonneg E).trans hEN
  have hEffective : ‖f+E (L f)‖ ≤ 2*‖f‖ := by
    have hErr : ‖E (L f)‖ ≤ ‖f‖ := by
      calc
        _ ≤ ((K*|a|/2)*Real.sqrt T/R)*‖L f‖ := E.le_of_opNorm_le hEN _
        _ ≤ ((K*|a|/2)*Real.sqrt T/R)*((2*I)*‖f‖) :=
          mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hL f) hEbound
        _ = (2*(I*((K*|a|/2)*Real.sqrt T/R)))*‖f‖ := by ring
        _ ≤ ‖f‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show 2*(I*((K*|a|/2)*Real.sqrt T/R)) ≤ 1 by linarith only [hSmall]) (norm_nonneg f)
    exact (norm_add_le _ _).trans (by linarith only [hErr])
  let U := jointEnergyTrace hT.le (L f)
  let χ := conjugatingWeight a R
  let η (z : SpaceTime) := (χ z.2)⁻¹
  let g := conjugatingLogGradient a R
  let b (z : SpaceTime) := ⟪v z,g z.2⟫_ℝ
  let p (z : SpaceTime) := (U z).fst
  let w (z : SpaceTime) := (U z).snd
  let r (z : SpaceTime) := η z*(f z).fst
  let F (z : SpaceTime) := η z • (f z).snd
  let A := physicalWeightError a R c v
  let q := E (L f)
  have hz : L f = G (f+q) := (hFixed f).1
  have hEq : (q : SpaceTime → AcousticFibre) =ᵐ[μ] fun z => A z (U z) := by
    have hEval : Continuous (fun e : (AcousticFibre →L[ℝ] AcousticFibre) × AcousticFibre => e.1 e.2) :=
      continuous_fst.clm_apply continuous_snd
    apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable q)
      (hEval.comp_aestronglyMeasurable (hM.prodMk (Lp.aestronglyMeasurable U)))
    filter_upwards [hE (L f),jointEnergyTrace_ae hT.le (L f)] with t hqt hUt
    filter_upwards [hqt,hUt] with x hqx hUx
    exact hqx.trans (congrArg (A (t,x)) hUx.symm)
  have hqSum : (fun z => (f+q : SlabEnergy T) z) =ᵐ[μ]
      fun z => f z+A z (U z) := by
    filter_upwards [Lp.coeFn_add f q,hEq] with z hz hqz
    change (f+q) z = f z+q z at hz
    exact hz.trans (congrArg (fun a => f z+a) hqz)
  have hScalar : (fun z => ((f+q) z).fst) =ᵐ[μ]
      fun z => χ z.2*r z+b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ := by
    filter_upwards [hqSum] with z h
    have hχ : χ z.2 ≠ 0 := (conjugatingWeight_pos a R z.2).ne'
    rw [h,show A z (U z) = energyPairMap
      (b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ,b z • w z-(c z^3*p z) • g z.2) from
      physicalWeightError_apply a R c v z (U z)]
    change (f z).fst+(b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ) =
      χ z.2*(η z*(f z).fst)+b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ
    rw [show χ z.2*(η z*(f z).fst) = (f z).fst by
      rw [← mul_assoc,show χ z.2*η z = 1 from mul_inv_cancel₀ hχ,one_mul]]
    ring
  have hVector : (fun z => ((f+q) z).snd) =ᵐ[μ]
      fun z => χ z.2 • F z+b z • w z-(c z^3*p z) • g z.2 := by
    filter_upwards [hqSum] with z h
    have hχ : χ z.2 ≠ 0 := (conjugatingWeight_pos a R z.2).ne'
    rw [h,show A z (U z) = energyPairMap
      (b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ,b z • w z-(c z^3*p z) • g z.2) from
      physicalWeightError_apply a R c v z (U z)]
    change (f z).snd+(b z • w z-(c z^3*p z) • g z.2) =
      χ z.2 • (η z • (f z).snd)+b z • w z-(c z^3*p z) • g z.2
    rw [smul_smul,show χ z.2*η z = 1 from mul_inv_cancel₀ hχ,one_smul]
    abel
  obtain ⟨h₀,hPair⟩ := hSolve (f+q)
  rw [← hz] at h₀ hPair
  have hPair' := hPair.congr_slab hScalar hVector EventuallyEq.rfl EventuallyEq.rfl
  have hP : MemLp p 2 (slabVolume T) := by
    rw [hμ]
    exact (WithLp.fstL 2 ℝ ℝ Space).lipschitz.comp_memLp
      (WithLp.fstL 2 ℝ ℝ Space).map_zero (Lp.memLp U)
  have hW : MemLp w 2 (slabVolume T) := by
    rw [hμ]
    exact (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp
      (WithLp.sndL 2 ℝ ℝ Space).map_zero (Lp.memLp U)
  have hη : MemLp η ⊤ (slabVolume T) := by
    have hCη : Continuous η := by
      have h : η = fun z => conjugatingWeight (-a) R z.2 :=
        funext fun z => (conjugatingWeight_neg_eq_inv a R z.2).symm
      rw [h]
      exact (conjugatingWeight_contDiff (-a) R).continuous.comp continuous_snd
    apply memLp_top_of_bound hCη.aestronglyMeasurable 1
    filter_upwards with z
    rw [show η z = conjugatingWeight (-a) R z.2 from (conjugatingWeight_neg_eq_inv a R z.2).symm,
      Real.norm_of_nonneg (conjugatingWeight_pos (-a) R z.2).le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by linarith only [ha])
  have hF : MemLp F 2 (slabVolume T) := by
    have hf : MemLp (f : SpaceTime → AcousticFibre) 2 (slabVolume T) := by
      rw [hμ]
      exact Lp.memLp f
    have hf₂ := (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp
      (WithLp.sndL 2 ℝ ℝ Space).map_zero hf
    exact hf₂.smul (p := ⊤) (r := 2) hη
  have hb := weightDrift_memLp (T := T) (a := a) hR hK v hV.1 (by
    rw [hμ]
    filter_upwards [hBd] with z hz
    exact (le_add_of_nonneg_right ((abs_nonneg _).trans (le_max_right _ _))).trans hz)
  refine ⟨hEffective,hz,h₀,hEq,?_⟩
  refine ⟨?_,?_⟩
  · let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    have hMass := hPair'.1
    have hSource : (fun z => (χ z.2*r z+b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ)+2*γ z*p z) =
        fun z => χ z.2*(r z+2*γ z*(η z*p z))+b z*p z-(c z)⁻¹*⟪g z.2,w z⟫_ℝ := by
      funext z
      have hηχ : χ z.2*η z = 1 := mul_inv_cancel₀ (conjugatingWeight_pos a R z.2).ne'
      linear_combination -(2*γ z*p z)*hηχ
    change WeakBalanceOn (Ioo 0 T) p _ _ at hMass
    rw [hSource] at hMass
    exact weak_massBalance_unconjugate a hR hMass
  · have hm := weak_momentum_unconjugate_of_contDiffTwo ha hR hv hV hDv hC hW hP hF hb hPair'.2
    simpa only [conjugatingWeight_neg_eq_inv,η] using hm

set_option maxHeartbeats 4000000 in
theorem exists_weightedChaplyginEnergyInverse_of_contDiffTwo_of_max {T a R K I : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ K)
    (G : SlabEnergy T →L[ℝ] Trace T EnergySpace)
    (hG : ‖G‖ ≤ I) (hSmall : I*((K*|a|/2)*Real.sqrt T/R) ≤ 1/2)
    (hSolve : ∀ f : SlabEnergy T,
      acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (G f)
      IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
        (fun z => (U z).fst) (fun z => (U z).snd)) :
    ∃ (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖L‖ ≤ 2*I ∧
      ‖E‖ ≤ (K*|a|/2)*Real.sqrt T/R ∧
      ∀ f : SlabEnergy T,
      ‖f+E (L f)‖ ≤ 2*‖f‖ ∧
      L f = G (f+E (L f)) ∧
      acousticScalarL2 (L f (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (L f)
      ((E (L f) : SlabEnergy T) : SpaceTime → AcousticFibre)
        =ᵐ[(timeMeasure T).prod volume] (fun z => physicalWeightError a R c v z (U z)) ∧
      let χ := conjugatingWeight a R
      IsWeakChaplyginPair T c v
        (fun z => (χ z.2)⁻¹*(f z).fst) (fun z => (χ z.2)⁻¹ • (f z).snd)
        (fun z => (χ z.2)⁻¹*(U z).fst) (fun z => (χ z.2)⁻¹ • (U z).snd) := by
  obtain ⟨E,L,hL,hEN,_,_,hRead⟩ := exists_weightedChaplyginEnergyInverse_of_contDiffTwo_of_max_with_equations
    hT ha hR hK hI c v hv hV hDv hC hM hBd G hG hSmall hSolve
  exact ⟨E,L,hL,hEN,hRead⟩

theorem exists_weightedChaplyginEnergyInverse_of_contDiffTwo {T a R K I : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ K) :
    type_of% (exists_weightedChaplyginEnergyInverse_of_contDiffTwo_of_max hT ha hR hK hI c v hv hV hDv hC hM (physicalWeightBound_of_sum hBd)) :=
  exists_weightedChaplyginEnergyInverse_of_contDiffTwo_of_max hT ha hR hK hI c v hv hV hDv hC hM (physicalWeightBound_of_sum hBd)

theorem exists_weightedChaplyginEnergyInverse {T a R K I : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ K)
    (G : SlabEnergy T →L[ℝ] Trace T EnergySpace)
    (hG : ‖G‖ ≤ I) (hSmall : I*((K*|a|/2)*Real.sqrt T/R) ≤ 1/2)
    (hSolve : ∀ f : SlabEnergy T,
      acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (G f)
      IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
        (fun z => (U z).fst) (fun z => (U z).snd)) :
    ∃ (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖L‖ ≤ 2*I ∧
      ‖E‖ ≤ (K*|a|/2)*Real.sqrt T/R ∧
      ∀ f : SlabEnergy T,
      ‖f+E (L f)‖ ≤ 2*‖f‖ ∧
      L f = G (f+E (L f)) ∧
      acousticScalarL2 (L f (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (L f)
      ((E (L f) : SlabEnergy T) : SpaceTime → AcousticFibre)
        =ᵐ[(timeMeasure T).prod volume] (fun z => physicalWeightError a R c v z (U z)) ∧
      let χ := conjugatingWeight a R
      IsWeakChaplyginPair T c v
        (fun z => (χ z.2)⁻¹*(f z).fst) (fun z => (χ z.2)⁻¹ • (f z).snd)
        (fun z => (χ z.2)⁻¹*(U z).fst) (fun z => (χ z.2)⁻¹ • (U z).snd) :=
  exists_weightedChaplyginEnergyInverse_of_contDiffTwo hT ha hR hK hI c v (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hV hDv hC hM hBd G hG hSmall hSolve

end ChaplyginBlowup.Acoustic
