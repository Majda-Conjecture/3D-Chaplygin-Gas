import ChaplyginBlowup.CoupledPhysicalEquations
import ChaplyginBlowup.JacobiEulerianLinearTrace
import ChaplyginBlowup.CoupledOperatorFormula

/-! The linear coupled operator returns the original unweighted weak
solution and zero scalar initial trace. The force used in the trace is
the same fixed force that is tested in the momentum equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 4600000 in
theorem AcousticDriveSolution.state_eq_jointEnergyTrace {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v g : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f g) :
    Z.state.kineticPair =ᵐ[(timeMeasure T).prod volume] jointEnergyTrace hT.le Z.energyTrace := by
  apply eq_jointEnergyTrace_of_slices hT.le Z.state_l2.1
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := 0) (b := T))] with t ht
  let z : Icc 0 T := ⟨t,Ioc_subset_Icc_self ht⟩
  have hz : projIcc 0 T hT.le t = z := projIcc_of_mem _ z.property
  rw [traceExtension,hz]
  exact (Z.trace_rep z).mono (fun _ hx => hx)

set_option maxHeartbeats 16000000 in
theorem exists_chaplyginEnergyInverse_of_coupledOperators_of_fixedForce_with_equations {T a b : ℝ} (hT : 0 < T) (ha : 0 < a)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hWeak : ∀ (f : SpaceTime → ℝ) (F G : MassSlabL2 T (fun z => (c z)⁻¹))
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) 0 G)
      (Y : AcousticDriveSolution T hT c v f
        (ordinaryJacobiPressureForcing v (fun z => (c z)⁻¹) 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[slabMassMeasure T (fun z => (c z)⁻¹)]
        (fun z => F z-velocitySkew v z (Y.state.q z)) →
      IsWeakChaplyginPair T c v (fun z => (c z^2)⁻¹*f z) F Y.state.p
        (fun z => J.velocity z+Y.state.q z)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let ν := slabMassMeasure T ρ
    let L := SlabEnergy T
    let V := MassSlabL2 T ρ
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g)
      (W : V →L[ℝ] Trace T SpatialL2) (U : V →L[ℝ] V),
    (∀ g, U g = (J g).velocity) →
    (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x)) →
    ∀ (F : L →L[ℝ] V) (B : V →L[ℝ] L) (P : L →L[ℝ] V),
    (∀ f : L, (F f : SpaceTime → Space) =ᵐ[ν] fun z => (f z).snd) →
    (∀ u : V, (B u : SpaceTime → AcousticFibre) =ᵐ[μ] fun z => energyPairMap (0,-A z (u z))) →
    (∀ ζ : L, (P ζ : SpaceTime → Space) =ᵐ[ν] fun z => -velocitySkew v z ((ζ z).snd)) →
    ∀ (S : L →L[ℝ] Trace T EnergySpace),
    (∀ g : L, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    let D := S.comp (B.comp U)
    let K := P.comp (jointEnergyTrace hT.le)
    let JV := (acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp W
    ‖K.comp D‖ ≤ 1/2 →
    ∃ (Q : L →L[ℝ] V) (G : L →L[ℝ] Trace T EnergySpace),
      ‖G‖ ≤ ‖S‖+(‖JV‖+‖S‖*‖B.comp U‖)*(2*(‖F‖+‖K‖*‖S‖)) ∧
      (∀ f : L, ‖Q f‖ ≤ 2*‖F f+K (S f)‖) ∧
      (∀ f : L, Q f = F f+K (S (f+B (U (Q f)))) ∧ G f = JV (Q f)+S (f+B (U (Q f)))) ∧
      ∀ f : L, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[ν] (fun z => F f z-velocitySkew v z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[μ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) := by
  intro ρ A μ ν L V J W U hU hW F B P hFr hBr hPr S hS D K JV hSmall
  obtain ⟨Q,G,_,hG,hFixed⟩ := exists_coupledEnergyOperator F JV (B.comp U) K S hSmall
  have hForce (f : L) : ‖Q f‖ ≤ 2*‖F f+K (S f)‖ := by
    let R := K.comp D
    let g := F f+K (S f)
    have he : Q f = g+R (Q f) := by
      calc
        _ = F f+K (S (f+B (U (Q f)))) := (hFixed f).1
        _ = _ := by
          simp only [g,R,D,comp_apply,map_add]
          abel
    have h : ‖Q f‖ ≤ ‖g‖+(1/2:ℝ)*‖Q f‖ := calc
      _ = ‖g+R (Q f)‖ := congrArg norm he
      _ ≤ ‖g‖+‖R (Q f)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (R.le_of_opNorm_le hSmall _)
    change ‖Q f‖ ≤ 2*‖g‖
    linarith only [h]
  refine ⟨Q,G,hG,hForce,hFixed,?_⟩
  intro f
  let Z := J (Q f)
  let y := U (Q f)
  let g := f+B y
  obtain ⟨Y,hY⟩ := hS g
  have hTrace : G f = JV (Q f)+Y.energyTrace := by
    rw [hY]
    exact (hFixed f).2
  have hρBd : ∀ᵐ z ∂slabVolume T, a ≤ ρ z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))]
      with z hz
    exact (hρ z.1 hz.1 z.2).1
  have hμ : slabVolume T = μ := slabVolume_eq_prod T
  have hAc : μ ≪ ν := by
    rw [← hμ]
    exact Measure.absolutelyContinuous_of_le_smul (slabVolume_le_massMeasure ha hρBd)
  have hCa : ∀ᵐ z ∂μ, c z ≠ 0 := by
    rw [← hμ]
    exact hρBd.mono (fun z hz => (inv_pos.mp (ha.trans_le hz)).ne')
  have hFirst : (fun z => c z^2*(g z).fst) =ᵐ[μ] fun z => c z^2*(f z).fst := by
    filter_upwards [Lp.coeFn_add f (B y),hBr y] with z h₀ h₁
    change (f+B y) z = f z+(B y) z at h₀
    change c z^2*((f+B y) z).fst = _
    rw [h₀,h₁]
    change c z^2*((f z).fst+0) = _
    rw [add_zero]
  have hSecond : (fun z => (g z).snd) =ᵐ[μ]
      ordinaryJacobiPressureForcing v ρ 0 (F f) Z.velocity := by
    filter_upwards [Lp.coeFn_add f (B y),hBr y,hAc.ae_le (hFr f)] with z h₀ h₁ h₂
    have hVelocity : y z = Z.velocity z := congrArg (fun a : V => a z) (hU (Q f))
    change (f+B y) z = f z+(B y) z at h₀
    change ((f+B y) z).snd = _
    rw [h₀,h₁]
    change (f z).snd + (-A z (y z)) = _
    rw [← h₂,hVelocity,← sub_eq_add_neg]
    have hZero : ((0 : SpaceTime → ℝ) z) • (1 : Space →L[ℝ] Space) = 0 := by
      ext1 x
      change ((0 : SpaceTime → ℝ) z) • x = (0 : Space)
      simp only [Pi.zero_apply,zero_smul]
    rw [ordinaryJacobiPressureForcing,hZero,add_zero]
    dsimp only [A]
    rw [sub_sub]
  let Y' := Y.congr_rhs hFirst hSecond
  let E := jointEnergyTrace hT.le Y.energyTrace
  have hYjoint := Y.state_eq_jointEnergyTrace
  have hMassAc : ν ≪ μ := by
    rw [← hμ]
    exact withDensity_absolutelyContinuous _ _
  have hQ : (Q f : SpaceTime → Space) =ᵐ[ν]
      fun z => F f z-velocitySkew v z (Y'.state.q z) := by
    have he : Q f = F f+P E := by
      have hForce : Q f = F f+P (jointEnergyTrace hT.le (S g)) := (hFixed f).1
      exact hForce.trans (congrArg (fun s => F f+P (jointEnergyTrace hT.le s)) hY.symm)
    filter_upwards [Lp.coeFn_add (F f) (P E),hPr E,hMassAc.ae_le hYjoint] with z h₀ h₁ h₂
    change (F f+P E) z = F f z+P E z at h₀
    have hState : (E z).snd = Y'.state.q z := by
      have h := congrArg (fun w : AcousticFibre => w.snd) h₂
      exact h.symm
    calc
      _ = (F f+P E) z := congrArg (fun q : V => q z) he
      _ = _ := by rw [h₀,h₁,hState,sub_eq_add_neg]
  have hPair := hWeak _ (F f) (Q f) Z Y' hQ
  have hZero : acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 := by
    rw [hTrace]
    change acousticScalarL2 (acousticVectorInsert (W (Q f) (leftEndpoint hT.le))+
      Y.energyTrace (leftEndpoint hT.le)) = _
    rw [Y.zero_trace,add_zero]
    simpa only [map_zero,zero_add] using
      acousticScalarL2_insert 0 (W (Q f) (leftEndpoint hT.le))
  let zJ := jointEnergyTrace hT.le (JV (Q f))
  have hy : MemLp (y : SpaceTime → Space) 2 μ := by
    have hcmp := slabVolume_le_massMeasure ha hρBd
    rw [hμ] at hcmp
    exact ((Lp.memLp y).smul_measure ENNReal.ofReal_ne_top).mono_measure hcmp
  let I := energyPairMap.comp (inr ℝ ℝ Space)
  have hJ : (fun z => I (y z)) =ᵐ[μ] zJ := by
    apply eq_jointEnergyTrace_of_slices hT.le (U := JV (Q f))
      (I.continuous.comp_aestronglyMeasurable hy.1)
    filter_upwards [hW (Q f)] with t ht
    filter_upwards [ht,acousticVectorInsert_ae (traceExtension hT.le (W (Q f)) t)] with x h₀ h₁
    change energyPairMap (0,y (t,x)) = acousticVectorInsert (traceExtension hT.le (W (Q f)) t) x
    rw [h₁,h₀]
  let Ztot := jointEnergyTrace hT.le (G f)
  have hZtot : Ztot = zJ+E := by
    dsimp only [Ztot,zJ,E]
    rw [hTrace,map_add]
  have hRep : (Ztot : SpaceTime → AcousticFibre) =ᵐ[μ]
      fun z => energyPairMap (Y'.state.p z,Z.velocity z+Y'.state.q z) := by
    rw [hZtot]
    filter_upwards [Lp.coeFn_add zJ E,hJ,hYjoint] with z h₀ h₁ h₂
    change (zJ+E) z = zJ z+E z at h₀
    change (zJ+E) z = _
    rw [h₀,← h₁,← h₂]
    change energyPairMap (0,y z)+energyPairMap (Y.state.p z,Y.state.q z) =
      energyPairMap (Y.state.p z,Z.velocity z+Y.state.q z)
    rw [← map_add]
    apply congrArg energyPairMap
    have hVel : y z = Z.velocity z := congrArg (fun a : V => a z) (hU (Q f))
    simp only [hVel,Prod.mk_add_mk,zero_add]
  refine ⟨hZero,hPair.congr_slab ?_ (hAc.ae_le (hFr f)) ?_ ?_,Y',hQ,hRep⟩
  · filter_upwards [hCa] with z hz
    change (c z^2)⁻¹*(c z^2*(f z).fst) = (f z).fst
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz),one_mul]
  · filter_upwards [hRep] with z hz
    have h := congrArg (fun w : AcousticFibre => w.fst) hz
    exact h.symm
  · filter_upwards [hRep] with z hz
    have h := congrArg (fun w : AcousticFibre => w.snd) hz
    exact h.symm

set_option maxHeartbeats 16000000 in
theorem exists_chaplyginEnergyInverse_of_coupledOperators_of_fixedForce {T a b : ℝ} (hT : 0 < T) (ha : 0 < a)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hWeak : ∀ (f : SpaceTime → ℝ) (F G : MassSlabL2 T (fun z => (c z)⁻¹))
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) 0 G)
      (Y : AcousticDriveSolution T hT c v f
        (ordinaryJacobiPressureForcing v (fun z => (c z)⁻¹) 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[slabMassMeasure T (fun z => (c z)⁻¹)]
        (fun z => F z-velocitySkew v z (Y.state.q z)) →
      IsWeakChaplyginPair T c v (fun z => (c z^2)⁻¹*f z) F Y.state.p
        (fun z => J.velocity z+Y.state.q z)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let ν := slabMassMeasure T ρ
    let L := SlabEnergy T
    let V := MassSlabL2 T ρ
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g)
      (W : V →L[ℝ] Trace T SpatialL2) (U : V →L[ℝ] V),
    (∀ g, U g = (J g).velocity) →
    (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x)) →
    ∀ (F : L →L[ℝ] V) (B : V →L[ℝ] L) (P : L →L[ℝ] V),
    (∀ f : L, (F f : SpaceTime → Space) =ᵐ[ν] fun z => (f z).snd) →
    (∀ u : V, (B u : SpaceTime → AcousticFibre) =ᵐ[μ] fun z => energyPairMap (0,-A z (u z))) →
    (∀ ζ : L, (P ζ : SpaceTime → Space) =ᵐ[ν] fun z => -velocitySkew v z ((ζ z).snd)) →
    ∀ (S : L →L[ℝ] Trace T EnergySpace),
    (∀ g : L, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    let D := S.comp (B.comp U)
    let K := P.comp (jointEnergyTrace hT.le)
    let JV := (acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp W
    ‖K.comp D‖ ≤ 1/2 →
    ∃ (Q : L →L[ℝ] V) (G : L →L[ℝ] Trace T EnergySpace),
      ‖G‖ ≤ ‖S‖+(‖JV‖+‖S‖*‖B.comp U‖)*(2*(‖F‖+‖K‖*‖S‖)) ∧
      (∀ f : L, ‖Q f‖ ≤ 2*‖F f+K (S f)‖) ∧
      ∀ f : L, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[ν] (fun z => F f z-velocitySkew v z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[μ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) := by
  intro ρ A μ ν L V J W U hU hW F B P hFr hBr hPr S hS D K JV hSmall
  obtain ⟨Q,G,hG,hForce,_,hReadout⟩ :=
    exists_chaplyginEnergyInverse_of_coupledOperators_of_fixedForce_with_equations hT ha hρ hWeak J W U hU hW F B P hFr hBr hPr S hS hSmall
  exact ⟨Q,G,hG,hForce,hReadout⟩

theorem exists_chaplyginEnergyInverse_of_coupledOperators {T a b : ℝ} (hT : 0 < T) (ha : 0 < a)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hSmallDensity : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hCs : ContDiffOn ℝ ∞ c (slabInterior T)) (hVs : ContDiffOn ℝ ∞ v (slabInterior T))
    (hC : MemLp (fun z => (c z)^3) ⊤ (slabVolume T)) (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let ν := slabMassMeasure T ρ
    let L := SlabEnergy T
    let V := MassSlabL2 T ρ
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g)
      (W : V →L[ℝ] Trace T SpatialL2) (U : V →L[ℝ] V),
    (∀ g, U g = (J g).velocity) →
    (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x)) →
    ∀ (F : L →L[ℝ] V) (B : V →L[ℝ] L) (P : L →L[ℝ] V),
    (∀ f : L, (F f : SpaceTime → Space) =ᵐ[ν] fun z => (f z).snd) →
    (∀ u : V, (B u : SpaceTime → AcousticFibre) =ᵐ[μ] fun z => energyPairMap (0,-A z (u z))) →
    (∀ ζ : L, (P ζ : SpaceTime → Space) =ᵐ[ν] fun z => -velocitySkew v z ((ζ z).snd)) →
    ∀ (S : L →L[ℝ] Trace T EnergySpace),
    (∀ g : L, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    let D := S.comp (B.comp U)
    let K := P.comp (jointEnergyTrace hT.le)
    let JV := (acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp W
    ‖K.comp D‖ ≤ 1/2 →
    ∃ (Q : L →L[ℝ] V) (G : L →L[ℝ] Trace T EnergySpace),
      ‖G‖ ≤ ‖S‖+(‖JV‖+‖S‖*‖B.comp U‖)*(2*(‖F‖+‖K‖*‖S‖)) ∧
      (∀ f : L, ‖Q f‖ ≤ 2*‖F f+K (S f)‖) ∧
      ∀ f : L, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[ν] (fun z => F f z-velocitySkew v z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[μ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) :=
  exists_chaplyginEnergyInverse_of_coupledOperators_of_fixedForce hT ha hρ
    (fun _ => weakChaplyginPair_of_fixedForce hT ha hρ hc hSmallDensity hCs hVs hC hV hM)

/-- The ordinary-source and acoustic operators give the actual weak coupled
inverse on a finite-time-regular background. -/
theorem exists_chaplyginEnergyInverse_of_coupledOperators_of_contDiffTwo {T a b : ℝ} (hT : 0 < T) (ha : 0 < a)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hSmallDensity : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hCs : ContDiffOn ℝ 2 c (slabInterior T)) (hVs : ContDiffOn ℝ 2 v (slabInterior T))
    (hC : MemLp (fun z => (c z)^3) ⊤ (slabVolume T)) (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hΓ : MemLp (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let ν := slabMassMeasure T ρ
    let L := SlabEnergy T
    let V := MassSlabL2 T ρ
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g)
      (W : V →L[ℝ] Trace T SpatialL2) (U : V →L[ℝ] V),
    (∀ g, U g = (J g).velocity) →
    (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x)) →
    ∀ (F : L →L[ℝ] V) (B : V →L[ℝ] L) (P : L →L[ℝ] V),
    (∀ f : L, (F f : SpaceTime → Space) =ᵐ[ν] fun z => (f z).snd) →
    (∀ u : V, (B u : SpaceTime → AcousticFibre) =ᵐ[μ] fun z => energyPairMap (0,-A z (u z))) →
    (∀ ζ : L, (P ζ : SpaceTime → Space) =ᵐ[ν] fun z => -velocitySkew v z ((ζ z).snd)) →
    ∀ (S : L →L[ℝ] Trace T EnergySpace),
    (∀ g : L, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    let D := S.comp (B.comp U)
    let K := P.comp (jointEnergyTrace hT.le)
    let JV := (acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp W
    ‖K.comp D‖ ≤ 1/2 →
    ∃ (Q : L →L[ℝ] V) (G : L →L[ℝ] Trace T EnergySpace),
      ‖G‖ ≤ ‖S‖+(‖JV‖+‖S‖*‖B.comp U‖)*(2*(‖F‖+‖K‖*‖S‖)) ∧
      (∀ f : L, ‖Q f‖ ≤ 2*‖F f+K (S f)‖) ∧
      ∀ f : L, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[ν] (fun z => F f z-velocitySkew v z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[μ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) :=
  exists_chaplyginEnergyInverse_of_coupledOperators_of_fixedForce hT ha hρ
    (fun _ => weakChaplyginPair_of_fixedForce_of_contDiffTwo hT ha hρ hc hSmallDensity hCs hVs hC hV hM hΓ)

end ChaplyginBlowup.Acoustic
