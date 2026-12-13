import ChaplyginBlowup.CoupledPhysicalEnergyOriginReflection
import ChaplyginBlowup.CoupledPhysicalEstimates
import ChaplyginBlowup.CoupledSourceOperators
import ChaplyginBlowup.JacobiVelocityMap

/-! Assemble the ordinary Jacobi and acoustic response on the physical
slab. Small radial feedback gives a linear inverse with zero scalar trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 19000000 in
private theorem exists_coupledEnergyInverse_of_radial_cost_of_fixedForce
    {T a b C κ ell M K J₀ S₀ : ℝ} (hT : 0 < T) (ha : 0 < a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hEll : 0 ≤ ell) (hEllT : ell ≤ C*T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ₀ : 0 ≤ J₀) (hS₀ : 0 ≤ S₀)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hWeak : ∀ (f : SpaceTime → ℝ) (F G : MassSlabL2 T (fun z => (c z)⁻¹))
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) 0 G)
      (Y : AcousticDriveSolution T hT c v f
        (ordinaryJacobiPressureForcing v (fun z => (c z)⁻¹) 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[slabMassMeasure T (fun z => (c z)⁻¹)]
        (fun z => F z-velocitySkew v z (Y.state.q z)) →
      IsWeakChaplyginPair T c v (fun z => (c z^2)⁻¹*f z) F Y.state.p
        (fun z => J.velocity z+Y.state.q z))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    {β : ℝ → ℝ} (hβ : ∀ r ∈ Ioi 0, 0 ≤ β r) (hMono : AntitoneOn β (Ioi 0))
    (hβm : AEStronglyMeasurable β (volume.restrict (Ioi 0))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let Ω := velocitySkew v
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let V := MassSlabL2 T ρ
    let F := SlabEnergy T
    MemLp A ⊤ σ → MemLp Ω ⊤ σ →
    (∀ᵐ z ∂σ, ‖A z‖ ≤ M) → (∀ᵐ z ∂σ, ‖Ω z‖ ≤ K) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ β ‖z.2‖ ∧ ‖velocityJacobian v z‖ ≤ β ‖z.2‖) →
    (∀ᵐ z ∂σ, 0 < ‖z.2‖ → ‖Ω z‖ ≤ β ‖z.2‖) →
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g),
    (∀ g h, (J (g-h)).velocity = (J g).velocity-(J h).velocity) →
    (∀ g, ∃ ξ dξ : TimeL2 T SpatialL2,
      Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J g).velocity) ∧
      ‖dξ‖ ≤ (ell/κ)*‖g‖ ∧ ‖ξ‖ ≤ ell*‖dξ‖) →
    (∀ g, ∃ U : Trace T SpatialL2, ‖U‖ ≤ J₀*‖g‖ ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = (J g).velocity (t,x)) →
    ∀ (S : F →L[ℝ] Trace T EnergySpace), ‖S‖ ≤ S₀ →
    (∀ g : F, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    ∀ Csound Cmix Pmix : ℝ≥0∞,
    (∀ g : SpaceTime → Space, MemLp g 2 σ → ∀ Z : AcousticDriveSolution T hT c v 0 g,
      localEnergy τ Z.state.size ≤ Csound*sourceNorm τ g) →
    (∀ (f : F) (J : SpaceTime → Space), MemLp J 2 σ →
      ∀ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst) (fun z => (f z).snd+J z),
      (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
        Cmix*((1+Pmix)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ+Pmix*sourceNorm τ J)) →
    let r := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm β 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm β 4 r
    let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
    let C₁ := Csound*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    n ≤ 1 → (w*C₁*ENNReal.ofReal (C/κ)*(1+ENNReal.ofReal C))*n^2 ≤ (2:ℝ≥0∞)⁻¹ →
    let U₀ := (1+M*ell)*(ell/κ)
    let B₀ := M*Real.sqrt (a⁻¹)
    let P₀ := Real.sqrt b*K*Real.sqrt T
    let I₀ := S₀+(J₀+S₀*(B₀*U₀))*(2*(Real.sqrt b+P₀*S₀))
    let C₀ := Cmix*(1+Pmix)
    let A₀ := Pmix*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    let K₀ := 2*(1+w*C₀)
    let Jcap := ENNReal.ofReal (C/κ)
    let R := (ENNReal.ofReal T)^(1/2:ℝ)
    ∃ (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
      ‖Q‖ ≤ 2*(Real.sqrt b+P₀*S₀) ∧
      (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun z => (f z).snd) ∧
      (∀ (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2))
        (slabMassMeasure T ρ) (slabMassMeasure T ρ)),
        (∀ᵐ z ∂σ, A (z.1,-z.2) = A z) →
        (∀ᵐ z ∂σ, Ω (z.1,-z.2) = Ω z) →
        (∀ g, (J (soundMassSlabReflection hR g)).velocity = soundMassSlabReflection hR (J g).velocity) →
        (∀ f, soundTraceReflection T (S f) = S (soundSlabReflection T f)) →
        ∀ f, soundMassSlabReflection hR (Q f) = Q (soundSlabReflection T f) ∧
          soundTraceReflection T (G f) = G (soundSlabReflection T f)) ∧
      ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F₀ f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ]
            (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
          let D := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
          ‖Q f‖ₑ ≤ K₀*D ∧
          ∃ ξ dξ : TimeL2 T SpatialL2,
            Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J (Q f)).velocity) ∧
            ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*D ∧
            (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
              (C₀*(1+A₀*Jcap*(1+ENNReal.ofReal C)*K₀))*R*D := by
  intro ρ A Ω τ σ V F hA hΩ hAb hΩb hMbd hEnv hSkew J hSub hKine hTrace
    S hS₀' hSolve Csound Cmix Pmix hSound hMix r n w C₁ hn hBd U₀ B₀ P₀ I₀ C₀ A₀ K₀ Jcap R
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  have hRange : ∀ᵐ z ∂slabVolume T, a ≤ ρ z ∧ ρ z ≤ b := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (MeasurableSet.univ : MeasurableSet (univ : Set Space)))] with z hz
    exact hρ z.1 hz.1 z.2
  have hVol := slabVolume_le_massMeasure ha (hRange.mono fun _ hz => hz.1)
  have hMass := slabMassMeasure_le_smul_volume (hRange.mono fun _ hz => hz.2)
  rw [hσ] at hVol hMass
  have hAc : σ ≪ slabMassMeasure T ρ := Measure.absolutelyContinuous_of_le_smul hVol
  have hAc' : slabMassMeasure T ρ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
  have hDvMass := memLp_top_of_bound (hDv.1.mono_ac hAc') M (hAc'.ae_le hMbd)
  obtain ⟨U,hU,hUN⟩ := exists_jacobiVelocity_linear_response hEll hκ hM
    hDvMass (hAc'.ae_le hMbd) (fun g => (J g).velocity) hSub hKine
  obtain ⟨W,hWN,hW⟩ := exists_jacobiEulerianLinearTrace hT hAc hJ₀
    (fun g => (J g).velocity) hSub hTrace
  obtain ⟨E,B,P,hEN,hBN,hPN,hE,hB,hP⟩ :=
    exists_coupledSourceOperators (inv_nonneg.mpr ha.le) hb hM hK ρ A Ω
      hMass hVol hA hΩ hAb hΩb
  have hAmeas : AEStronglyMeasurable A (slabVolume T) := by rw [hσ]; exact hA.1
  have hContr := coupledPhysicalFeedback_norm_le_half hT ha hC hκ hEll hEllT hc
    hβ hMono hβm hRange hAmeas hDv.1 hA hΩ hEnv hSkew U B P S
    (fun g => by rw [hU g]; exact hKine g) hB hP hSolve Csound hSound hn hBd
  have hWU (g : V) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x) := by rw [hU g]; exact hW g
  obtain ⟨Q,G,hGN,hQbound,hFixed,hG⟩ := exists_chaplyginEnergyInverse_of_coupledOperators_of_fixedForce_with_equations hT ha
    hρ hWeak J W U hU hWU E B P hE hB hP S hSolve hContr
  have hJU : ‖(ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) T) acousticVectorInsert).comp W‖ ≤ J₀ :=
    (opNorm_comp_le _ W).trans
    ((mul_le_mul_of_nonneg_right (acousticVectorTrace_norm_le T) (norm_nonneg _)).trans
      ((one_mul _).le.trans hWN))
  have hBU : ‖B.comp U‖ ≤ B₀*U₀ :=
    (opNorm_comp_le B U).trans (mul_le_mul hBN hUN (norm_nonneg _) (by dsimp [B₀]; positivity))
  have hPP : ‖P.comp (jointEnergyTrace hT.le)‖ ≤ P₀ :=
    (opNorm_comp_le _ _).trans (mul_le_mul hPN (jointEnergyTrace_norm_le hT.le)
      (norm_nonneg _) (by positivity))
  have hPop : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hQop : ‖Q‖ ≤ 2*(Real.sqrt b+P₀*S₀) := by
    apply Q.opNorm_le_bound (by positivity)
    intro f
    have hPf := (P.comp (jointEnergyTrace hT.le)).le_of_opNorm_le hPP (S f)
    have hSf := S.le_of_opNorm_le hS₀' f
    calc
      _ ≤ 2*‖E f+(P.comp (jointEnergyTrace hT.le)) (S f)‖ := hQbound f
      _ ≤ 2*(Real.sqrt b*‖f‖+P₀*(S₀*‖f‖)) := by
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        exact (norm_add_le _ _).trans (add_le_add (E.le_of_opNorm_le hEN f)
          (hPf.trans (mul_le_mul_of_nonneg_left hSf hPop)))
      _ = _ := by ring
  refine ⟨E,Q,G,hGN.trans ?_,hQop,hE,?_,?_⟩
  · exact add_le_add hS₀' (mul_le_mul
      (add_le_add hJU (mul_le_mul hS₀' hBU (norm_nonneg _) hS₀))
      (mul_le_mul_of_nonneg_left (add_le_add hEN
        (mul_le_mul hPP hS₀' (norm_nonneg S) (by dsimp [P₀]; positivity))) (by norm_num))
      (by positivity) (by dsimp [B₀,U₀]; positivity))
  · intro hR hAR hΩR hJR hSR
    have hUR (g : V) : soundMassSlabReflection hR (U g) = U (soundMassSlabReflection hR g) := by
      rw [hU g,hU (soundMassSlabReflection hR g),hJR]
    exact coupledPhysicalEnergy_commutes_of_fixedPoint hT A Ω E B P U W S Q G
      hContr hFixed hE hB hP hWU hR hAc hAR hΩR hUR hSR
  · intro f
    obtain ⟨hZ,hWeak,Y,hQ,hFields⟩ := hG f
    refine ⟨hZ,hWeak,Y,hQ,hFields,?_⟩
    let D := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
    have hfD : ‖f‖ₑ ≤ D := by
      simpa only [D,one_mul] using mul_le_mul'
        (le_max_left (1:ℝ≥0∞) (ENNReal.ofReal (Real.sqrt b))) (le_refl ‖f‖ₑ)
    have hED : ‖E f‖ₑ ≤ D := by
      have h := ENNReal.ofReal_le_ofReal (E.le_of_opNorm_le hEN f)
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_norm,ofReal_norm] at h
      exact h.trans (mul_le_mul' (le_max_right _ _) le_rfl)
    obtain ⟨Y₀,hY₀⟩ := hSolve f
    let Z₀ := Y₀.congr_rhs (J' := fun z => (f z).snd+(0 : SpaceTime → Space) z)
      EventuallyEq.rfl (Eventually.of_forall fun _ => (add_zero _).symm)
    have hB₀ := hMix f 0 MemLp.zero Z₀
    have hBase : localEnergy τ Y₀.state.size ≤ C₀*R*D := by
      have hSrc : sourceNorm τ (0 : SpaceTime → Space) = 0 := by
        simp [sourceNorm,shellL2]
      have h : localEnergy τ Y₀.state.size ≤ C₀*R*‖f‖ₑ := by
        have he := (le_add_left le_rfl).trans hB₀
        simpa only [Z₀,AcousticDriveSolution.congr_rhs,hSrc,mul_zero,add_zero,C₀,R,mul_assoc] using he
      exact h.trans (mul_le_mul' le_rfl hfD)
    have hP₀ : ‖P (jointEnergyTrace hT.le (S f))‖ₑ ≤
        w*eLpNorm β 2 r*localEnergy τ Y₀.state.size := by
      simpa only [w,r,hY₀] using Y₀.feedback_norm_of_jointTrace (hRange.mono fun _ hz => hz.2)
        hΩ hβ hMono hSkew P hP
    have hQ' : ‖Q f‖ₑ ≤ 2*(‖E f‖ₑ+w*eLpNorm β 2 r*localEnergy τ Y₀.state.size) := by
      let P' := P (jointEnergyTrace hT.le (S f))
      have h := ENNReal.ofReal_le_ofReal ((hQbound f).trans
        (mul_le_mul_of_nonneg_left (norm_add_le (E f) P') (by norm_num)))
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (norm_nonneg (E f)) (norm_nonneg P'),ofReal_norm] at h
      exact h.trans (mul_le_mul' le_rfl (add_le_add le_rfl hP₀))
    obtain ⟨ξ,dξ,⟨K⟩,hd,hξ⟩ := hKine (Q f)
    have hYa := AcousticDriveSolution.mixedCost_of_jacobiKinematics ha hc hβ hMono
      (hRange.mono fun _ hz => hz.1) hA hDv.1 hEnv f (E f) (J (Q f)).velocity (hE f)
      K Y Cmix Pmix (hMix f)
    let X := (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size
    let D₁ := eLpNorm β 2 r*‖dξ‖ₑ+eLpNorm (fun t => β t^2) 2 r*‖ξ‖ₑ
    have hX : X ≤ C₀*(R*D+A₀*D₁) := by
      have hC : Cmix ≤ C₀ := by
        dsimp only [C₀]
        simpa only [mul_one] using mul_le_mul' (le_refl Cmix)
          (le_add_of_nonneg_right (zero_le : (0:ℝ≥0∞) ≤ Pmix) : 1 ≤ 1+Pmix)
      calc
        X ≤ Cmix*((1+Pmix)*R*‖f‖ₑ+A₀*D₁) := hYa
        _ ≤ Cmix*((1+Pmix)*R*D+A₀*D₁) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hfD) le_rfl)
        _ = C₀*(R*D)+Cmix*(A₀*D₁) := by
          simpa only [C₀,mul_assoc] using mul_add Cmix ((1+Pmix)*R*D) (A₀*D₁)
        _ ≤ C₀*(R*D)+C₀*(A₀*D₁) := add_le_add le_rfl (mul_le_mul' hC le_rfl)
        _ = C₀*(R*D+A₀*D₁) := (mul_add _ _ _).symm
    obtain ⟨hForce,hDeriv,hAcoustic⟩ := coupled_energy_bound_of_radial_cost hT hC hκ hEllT hβm
      (E f) (Q f) dξ ξ hd hξ (A := A₀) hn hED hBase hQ' hX
    exact ⟨hForce,ξ,dξ,⟨K⟩,hDeriv,hAcoustic⟩

set_option maxHeartbeats 19000000 in
theorem exists_coupledEnergyInverse_of_radial_cost
    {T a b C κ ell M K J₀ S₀ : ℝ} (hT : 0 < T) (ha : 0 < a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hEll : 0 ≤ ell) (hEllT : ell ≤ C*T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ₀ : 0 ≤ J₀) (hS₀ : 0 ≤ S₀)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hCs : ContDiffOn ℝ ∞ c (slabInterior T)) (hVs : ContDiffOn ℝ ∞ v (slabInterior T))
    (hC₃ : MemLp (fun z => (c z)^3) ⊤ (slabVolume T)) (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    {β : ℝ → ℝ} (hβ : ∀ r ∈ Ioi 0, 0 ≤ β r) (hMono : AntitoneOn β (Ioi 0))
    (hβm : AEStronglyMeasurable β (volume.restrict (Ioi 0))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let Ω := velocitySkew v
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let V := MassSlabL2 T ρ
    let F := SlabEnergy T
    MemLp A ⊤ σ → MemLp Ω ⊤ σ →
    (∀ᵐ z ∂σ, ‖A z‖ ≤ M) → (∀ᵐ z ∂σ, ‖Ω z‖ ≤ K) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ β ‖z.2‖ ∧ ‖velocityJacobian v z‖ ≤ β ‖z.2‖) →
    (∀ᵐ z ∂σ, 0 < ‖z.2‖ → ‖Ω z‖ ≤ β ‖z.2‖) →
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g),
    (∀ g h, (J (g-h)).velocity = (J g).velocity-(J h).velocity) →
    (∀ g, ∃ ξ dξ : TimeL2 T SpatialL2,
      Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J g).velocity) ∧
      ‖dξ‖ ≤ (ell/κ)*‖g‖ ∧ ‖ξ‖ ≤ ell*‖dξ‖) →
    (∀ g, ∃ U : Trace T SpatialL2, ‖U‖ ≤ J₀*‖g‖ ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = (J g).velocity (t,x)) →
    ∀ (S : F →L[ℝ] Trace T EnergySpace), ‖S‖ ≤ S₀ →
    (∀ g : F, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    ∀ Csound Cmix Pmix : ℝ≥0∞,
    (∀ g : SpaceTime → Space, MemLp g 2 σ → ∀ Z : AcousticDriveSolution T hT c v 0 g,
      localEnergy τ Z.state.size ≤ Csound*sourceNorm τ g) →
    (∀ (f : F) (J : SpaceTime → Space), MemLp J 2 σ →
      ∀ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst) (fun z => (f z).snd+J z),
      (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
        Cmix*((1+Pmix)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ+Pmix*sourceNorm τ J)) →
    let r := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm β 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm β 4 r
    let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
    let C₁ := Csound*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    n ≤ 1 → (w*C₁*ENNReal.ofReal (C/κ)*(1+ENNReal.ofReal C))*n^2 ≤ (2:ℝ≥0∞)⁻¹ →
    let U₀ := (1+M*ell)*(ell/κ)
    let B₀ := M*Real.sqrt (a⁻¹)
    let P₀ := Real.sqrt b*K*Real.sqrt T
    let I₀ := S₀+(J₀+S₀*(B₀*U₀))*(2*(Real.sqrt b+P₀*S₀))
    let C₀ := Cmix*(1+Pmix)
    let A₀ := Pmix*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    let K₀ := 2*(1+w*C₀)
    let Jcap := ENNReal.ofReal (C/κ)
    let R := (ENNReal.ofReal T)^(1/2:ℝ)
    ∃ (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
      (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun z => (f z).snd) ∧
      ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F₀ f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ]
            (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
          let D := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
          ‖Q f‖ₑ ≤ K₀*D ∧
          ∃ ξ dξ : TimeL2 T SpatialL2,
            Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J (Q f)).velocity) ∧
            ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*D ∧
            (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
              (C₀*(1+A₀*Jcap*(1+ENNReal.ofReal C)*K₀))*R*D := by
  intro ρ A Ω τ σ V F hA hΩ hAb hΩb hMbd hEnv hSkew J hSub hKine hTrace
    S hS₀' hSolve Csound Cmix Pmix hSound hMix r n w C₁ hn hBd U₀ B₀ P₀ I₀ C₀ A₀ K₀ Jcap R
  obtain ⟨F₀,Q,G,hG,_,hF₀,_,hRead⟩ := exists_coupledEnergyInverse_of_radial_cost_of_fixedForce
    hT ha hb hC hκ hEll hEllT hM hK hJ₀ hS₀ hc hρ
    (fun _ => weakChaplyginPair_of_fixedForce hT ha hρ hc hSmall hCs hVs hC₃ hV hDv)
    hDv hβ hMono hβm hA hΩ hAb hΩb hMbd hEnv hSkew J hSub hKine hTrace
    S hS₀' hSolve Csound Cmix Pmix hSound hMix hn hBd
  exact ⟨F₀,Q,G,hG,hF₀,hRead⟩

set_option maxHeartbeats 19000000 in
/-- The actual off-shell coupled inverse with finite joint regularity,
including the operator norm of its ordinary forcing map. -/
theorem exists_coupledEnergyInverse_of_radial_cost_of_contDiffTwo_with_reflection
    {T a b C κ ell M K J₀ S₀ : ℝ} (hT : 0 < T) (ha : 0 < a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hEll : 0 ≤ ell) (hEllT : ell ≤ C*T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ₀ : 0 ≤ J₀) (hS₀ : 0 ≤ S₀)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hCs : ContDiffOn ℝ 2 c (slabInterior T)) (hVs : ContDiffOn ℝ 2 v (slabInterior T))
    (hC₃ : MemLp (fun z => (c z)^3) ⊤ (slabVolume T)) (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hΓ : MemLp (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T))
    {β : ℝ → ℝ} (hβ : ∀ r ∈ Ioi 0, 0 ≤ β r) (hMono : AntitoneOn β (Ioi 0))
    (hβm : AEStronglyMeasurable β (volume.restrict (Ioi 0))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let Ω := velocitySkew v
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let V := MassSlabL2 T ρ
    let F := SlabEnergy T
    MemLp A ⊤ σ → MemLp Ω ⊤ σ →
    (∀ᵐ z ∂σ, ‖A z‖ ≤ M) → (∀ᵐ z ∂σ, ‖Ω z‖ ≤ K) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ β ‖z.2‖ ∧ ‖velocityJacobian v z‖ ≤ β ‖z.2‖) →
    (∀ᵐ z ∂σ, 0 < ‖z.2‖ → ‖Ω z‖ ≤ β ‖z.2‖) →
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g),
    (∀ g h, (J (g-h)).velocity = (J g).velocity-(J h).velocity) →
    (∀ g, ∃ ξ dξ : TimeL2 T SpatialL2,
      Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J g).velocity) ∧
      ‖dξ‖ ≤ (ell/κ)*‖g‖ ∧ ‖ξ‖ ≤ ell*‖dξ‖) →
    (∀ g, ∃ U : Trace T SpatialL2, ‖U‖ ≤ J₀*‖g‖ ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = (J g).velocity (t,x)) →
    ∀ (S : F →L[ℝ] Trace T EnergySpace), ‖S‖ ≤ S₀ →
    (∀ g : F, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    ∀ Csound Cmix Pmix : ℝ≥0∞,
    (∀ g : SpaceTime → Space, MemLp g 2 σ → ∀ Z : AcousticDriveSolution T hT c v 0 g,
      localEnergy τ Z.state.size ≤ Csound*sourceNorm τ g) →
    (∀ (f : F) (J : SpaceTime → Space), MemLp J 2 σ →
      ∀ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst) (fun z => (f z).snd+J z),
      (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
        Cmix*((1+Pmix)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ+Pmix*sourceNorm τ J)) →
    let r := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm β 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm β 4 r
    let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
    let C₁ := Csound*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    n ≤ 1 → (w*C₁*ENNReal.ofReal (C/κ)*(1+ENNReal.ofReal C))*n^2 ≤ (2:ℝ≥0∞)⁻¹ →
    let U₀ := (1+M*ell)*(ell/κ)
    let B₀ := M*Real.sqrt (a⁻¹)
    let P₀ := Real.sqrt b*K*Real.sqrt T
    let I₀ := S₀+(J₀+S₀*(B₀*U₀))*(2*(Real.sqrt b+P₀*S₀))
    let C₀ := Cmix*(1+Pmix)
    let A₀ := Pmix*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    let K₀ := 2*(1+w*C₀)
    let Jcap := ENNReal.ofReal (C/κ)
    let R := (ENNReal.ofReal T)^(1/2:ℝ)
    ∃ (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
      ‖Q‖ ≤ 2*(Real.sqrt b+P₀*S₀) ∧
      (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun z => (f z).snd) ∧
      (∀ (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2))
        (slabMassMeasure T ρ) (slabMassMeasure T ρ)),
        (∀ᵐ z ∂σ, A (z.1,-z.2) = A z) →
        (∀ᵐ z ∂σ, Ω (z.1,-z.2) = Ω z) →
        (∀ g, (J (soundMassSlabReflection hR g)).velocity = soundMassSlabReflection hR (J g).velocity) →
        (∀ f, soundTraceReflection T (S f) = S (soundSlabReflection T f)) →
        ∀ f, soundMassSlabReflection hR (Q f) = Q (soundSlabReflection T f) ∧
          soundTraceReflection T (G f) = G (soundSlabReflection T f)) ∧
      ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F₀ f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ]
            (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
          let D := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
          ‖Q f‖ₑ ≤ K₀*D ∧
          ∃ ξ dξ : TimeL2 T SpatialL2,
            Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J (Q f)).velocity) ∧
            ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*D ∧
            (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
              (C₀*(1+A₀*Jcap*(1+ENNReal.ofReal C)*K₀))*R*D :=
  exists_coupledEnergyInverse_of_radial_cost_of_fixedForce hT ha hb hC hκ hEll hEllT hM hK hJ₀ hS₀ hc hρ
    (fun _ => weakChaplyginPair_of_fixedForce_of_contDiffTwo hT ha hρ hc hSmall hCs hVs hC₃ hV hDv hΓ)
    hDv hβ hMono hβm

set_option maxHeartbeats 8000000 in
/-- The actual off-shell coupled inverse with finite joint regularity,
including the operator norm of its ordinary forcing map. -/
theorem exists_coupledEnergyInverse_of_radial_cost_of_contDiffTwo
    {T a b C κ ell M K J₀ S₀ : ℝ} (hT : 0 < T) (ha : 0 < a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hEll : 0 ≤ ell) (hEllT : ell ≤ C*T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ₀ : 0 ≤ J₀) (hS₀ : 0 ≤ S₀)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    (hρ : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ b)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hCs : ContDiffOn ℝ 2 c (slabInterior T)) (hVs : ContDiffOn ℝ 2 v (slabInterior T))
    (hC₃ : MemLp (fun z => (c z)^3) ⊤ (slabVolume T)) (hV : MemLp v ⊤ (slabVolume T))
    (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hΓ : MemLp (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T))
    {β : ℝ → ℝ} (hβ : ∀ r ∈ Ioi 0, 0 ≤ β r) (hMono : AntitoneOn β (Ioi 0))
    (hβm : AEStronglyMeasurable β (volume.restrict (Ioi 0))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    let Ω := velocitySkew v
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let V := MassSlabL2 T ρ
    let F := SlabEnergy T
    MemLp A ⊤ σ → MemLp Ω ⊤ σ →
    (∀ᵐ z ∂σ, ‖A z‖ ≤ M) → (∀ᵐ z ∂σ, ‖Ω z‖ ≤ K) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ β ‖z.2‖ ∧ ‖velocityJacobian v z‖ ≤ β ‖z.2‖) →
    (∀ᵐ z ∂σ, 0 < ‖z.2‖ → ‖Ω z‖ ≤ β ‖z.2‖) →
    ∀ (J : (g : V) → OrdinaryJacobiSolution X v ρ 0 g),
    (∀ g h, (J (g-h)).velocity = (J g).velocity-(J h).velocity) →
    (∀ g, ∃ ξ dξ : TimeL2 T SpatialL2,
      Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J g).velocity) ∧
      ‖dξ‖ ≤ (ell/κ)*‖g‖ ∧ ‖ξ‖ ≤ ell*‖dξ‖) →
    (∀ g, ∃ U : Trace T SpatialL2, ‖U‖ ≤ J₀*‖g‖ ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = (J g).velocity (t,x)) →
    ∀ (S : F →L[ℝ] Trace T EnergySpace), ‖S‖ ≤ S₀ →
    (∀ g : F, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    ∀ Csound Cmix Pmix : ℝ≥0∞,
    (∀ g : SpaceTime → Space, MemLp g 2 σ → ∀ Z : AcousticDriveSolution T hT c v 0 g,
      localEnergy τ Z.state.size ≤ Csound*sourceNorm τ g) →
    (∀ (f : F) (J : SpaceTime → Space), MemLp J 2 σ →
      ∀ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst) (fun z => (f z).snd+J z),
      (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
        Cmix*((1+Pmix)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ+Pmix*sourceNorm τ J)) →
    let r := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm β 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm β 4 r
    let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
    let C₁ := Csound*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    n ≤ 1 → (w*C₁*ENNReal.ofReal (C/κ)*(1+ENNReal.ofReal C))*n^2 ≤ (2:ℝ≥0∞)⁻¹ →
    let U₀ := (1+M*ell)*(ell/κ)
    let B₀ := M*Real.sqrt (a⁻¹)
    let P₀ := Real.sqrt b*K*Real.sqrt T
    let I₀ := S₀+(J₀+S₀*(B₀*U₀))*(2*(Real.sqrt b+P₀*S₀))
    let C₀ := Cmix*(1+Pmix)
    let A₀ := Pmix*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    let K₀ := 2*(1+w*C₀)
    let Jcap := ENNReal.ofReal (C/κ)
    let R := (ENNReal.ofReal T)^(1/2:ℝ)
    ∃ (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
      ‖Q‖ ≤ 2*(Real.sqrt b+P₀*S₀) ∧
      (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun z => (f z).snd) ∧
      ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
        let E := jointEnergyTrace hT.le (G f)
        IsWeakChaplyginPair T c v (fun z => (f z).fst) (fun z => (f z).snd)
          (fun z => (E z).fst) (fun z => (E z).snd) ∧
        ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
            (ordinaryJacobiPressureForcing v ρ 0 (F₀ f) (J (Q f)).velocity),
          (Q f : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ]
            (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
          (E : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
          let D := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
          ‖Q f‖ₑ ≤ K₀*D ∧
          ∃ ξ dξ : TimeL2 T SpatialL2,
            Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (J (Q f)).velocity) ∧
            ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*D ∧
            (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
              (C₀*(1+A₀*Jcap*(1+ENNReal.ofReal C)*K₀))*R*D := by
  intro ρ A Ω τ σ V F hA hΩ hAb hΩb hMbd hEnv hSkew J hSub hKine hTrace
    S hS₀' hSolve Csound Cmix Pmix hSound hMix r n w C₁ hn hBd U₀ B₀ P₀ I₀ C₀ A₀ K₀ Jcap R
  obtain ⟨F₀,Q,G,hG,hQ,hF₀,_,hRead⟩ :=
    exists_coupledEnergyInverse_of_radial_cost_of_contDiffTwo_with_reflection hT ha hb hC hκ hEll hEllT hM hK hJ₀ hS₀ hc hρ
      hSmall hCs hVs hC₃ hV hDv hΓ hβ hMono hβm
      hA hΩ hAb hΩb hMbd hEnv hSkew J hSub hKine hTrace S hS₀' hSolve
      Csound Cmix Pmix hSound hMix hn hBd
  exact ⟨F₀,Q,G,hG,hQ,hF₀,hRead⟩

end ChaplyginBlowup.Acoustic
