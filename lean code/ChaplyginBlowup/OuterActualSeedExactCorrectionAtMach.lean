import ChaplyginBlowup.ExactSeedInitialFourierBudget
import ChaplyginBlowup.OuterSelectedSeedInputsAtMach
import ChaplyginBlowup.ManuscriptNewtonExactChaplyginCorrection
import ChaplyginBlowup.SeedInitialDataAfterNewtonCorrection
import ChaplyginBlowup.OuterFiniteGraphPhysicalState
import ChaplyginBlowup.OuterSeedFirstTarget
import ChaplyginBlowup.OuterSeedFourierReadout

/-! Apply the physical Newton solver to the selected seed and its two
inputs on the same weighted graph. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

/-- At integral order the Fourier budget controls the initial norm of the same outer layer. -/
theorem ExactSeedInitialFourierBudget.layer_initialSize_le
    {m n : ℕ} {μ z cap : ℝ} (L : ExactOuterLayer μ z n)
    (h : ExactSeedInitialFourierBudget (m:ℝ) cap L.flow) :
    L.initialSize m ≤ cap := by
  obtain ⟨vB,cB,v,_,sound,bound⟩ := h
  obtain ⟨_,V,_,_,hv⟩ := v 0
  have soundData := sound
  obtain ⟨_,C,_,_,hc⟩ := soundData
  exact (L.initialSize_le_of_initial_fourier ((norm_nonneg V).trans hv)
    ((norm_nonneg C).trans hc) v sound).trans bound

private theorem seed_correction_error_le_initial_scale {μ η R freq err : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hη : 0 < η) (hR : 1 ≤ R)
    (hf : 1 ≤ freq) (herr : 0 ≤ err) (pay : R*err ≤ μ^2*freq⁻¹) :
    err ≤ μ^(1/(1+η):ℝ) := by
  have hExp : (1:ℝ)/(1+η) ≤ 2 := by
    have hη' : 0 < 1+η := by positivity
    apply (div_le_iff₀ hη').2
    linarith only [hη]
  calc
    err ≤ R*err := le_mul_of_one_le_left herr hR
    _ ≤ μ^2*freq⁻¹ := pay
    _ ≤ μ^2 := mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hf)
    _ ≤ μ^(1/(1+η):ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hμ hμ₁ (by exact_mod_cast hExp)

private theorem exists_manuscript_seed_layer_of_flow {μ X T : ℝ}
    (hX : 1 ≤ X) (hTime : T = (6*X^(-(498:ℝ)))/μ)
    (f : Flow) (sol : SolvesOn f T)
    (odd : ∀ (t : Icc (0:ℝ) T) x, f.v t (-x) = -f.v t x)
    {aw R : ℝ} (haw : 0 < aw) (hR : 0 < R)
    (decay : ∃ M : ℝ, ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight aw R x*(‖f.v t x‖+‖(f.ρ t x)⁻¹-1‖) ≤ M)
    (regularity : ∀ (l : List (Fin 3)),
      MemLp (orderedDerivative (l.map axis) (f.v 0)) 2 (volume : Measure Space) ∧
      MemLp (orderedDerivative (l.map axis) (fun x => (f.ρ 0 x)⁻¹-1)) 2 volume) :
    ∃ L : ExactOuterLayer μ (X^(1/4:ℝ)) 0, L.flow = f ∧ L.IsManuscriptSeed := by
  let z : ℝ := X^(1/4:ℝ)
  have hX0 := zero_lt_one.trans_le hX
  have frame : outerFrameScale z 0 = X := by
    change (X^(1/4:ℝ))^(4:ℕ) = X
    rw [← Real.rpow_natCast,← Real.rpow_mul hX0.le]
    norm_num
  have horizon : (0:ℝ)+6*outerSlowWidth z 0/μ = T := by
    rw [zero_add,hTime]
    change 6*((outerFrameScale z 0)^498)⁻¹/μ = _
    rw [frame,Real.rpow_neg hX0.le,Real.rpow_ofNat]
  let B := fderiv ℝ (seedBaseField X) 0
  have hCross : EulerPacketCrossProduct.cross (axis 0) (axis 1) = axis 2 := by
    ext i
    fin_cases i <;> norm_num [EulerPacketCrossProduct.cross,cross_apply,axis,PiLp.single_apply,Pi.single_apply,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
    all_goals rfl
  have hCoupling : EulerPacketMovingFrame.frameMatrix B (axis 0) (axis 1) 0 1 = 1 := by
    rw [show B = baseMatrix X from (seedBaseField_center X).1]
    change ⟪axis 0,baseMatrix X (axis 1)⟫ = 1
    rw [real_inner_comm,Newtonian.inner_axis]
    norm_num [Seed.base_apply,axis,PiLp.single_apply,PiLp.smul_apply]
  have hTilt : EulerPacketMovingFrame.frameMatrix B (axis 0) (axis 1) 2 1 = (X^2)⁻¹ := by
    rw [show B = baseMatrix X from (seedBaseField_center X).1]
    change ⟪EulerPacketCrossProduct.cross (axis 0) (axis 1),baseMatrix X (axis 1)⟫ = _
    rw [hCross,real_inner_comm,Newtonian.inner_axis]
    norm_num [Seed.base_apply,axis,PiLp.single_apply,PiLp.smul_apply]
    all_goals rfl
  obtain ⟨M,hM⟩ := decay
  let L : ExactOuterLayer μ z 0 := {
    flow := f
    target := 0
    parentGradient := B
    normal := axis 0
    amplitudeDirection := axis 1
    normalUnit := by simp [axis,PiLp.norm_single]
    amplitudeUnit := by simp [axis,PiLp.norm_single]
    perpendicular := by rw [Newtonian.inner_axis]; norm_num [axis,PiLp.single_apply]
    couplingRange := by rw [hCoupling]; norm_num
    tiltRange := by rw [hCoupling,hTilt,frame,div_one,inv_mul_cancel₀ (pow_ne_zero 2 hX0.ne')]; norm_num
    solves := horizon.symm ▸ sol
    odd := by
      intro t ht x
      rw [horizon] at ht
      exact odd ⟨t,ht.1,ht.2.le⟩ x
    weighted := by
      refine ⟨aw,R,M,haw,hR,?_⟩
      intro t ht x
      rw [horizon] at ht
      exact hM ⟨t,ht.1,ht.2.le⟩ x
    initialRegularity := regularity }
  refine ⟨L,rfl,⟨rfl,?_,rfl,rfl⟩⟩
  change B = fderiv ℝ (seedBaseField (outerFrameScale z 0)) 0
  rw [frame]

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 4000000 in
/-- The prepared entry and the correction used to construct the same
physical seed. The trace is that of their sum on the original graph. -/
structure ExactSeedNewtonGraph (T freq R G : ℝ) (N b : ℕ)
    (U : SpaceTime → SoundState) (f : Flow) where
  dLow : ℝ
  Bphys : ℝ
  γ : ℝ
  ε : ℝ
  C : ℝ
  bLin : ℕ
  trialExponentPos : 0 < γ
  entry : SelectedSeedNewtonEntry T freq R G dLow Bphys γ ε C N bLin b
  correction : ScaledSoundCorrectionSpace entry.time_pos.le
    (zero_lt_one.trans_le entry.frequency_lower) b
  approximate_eq : entry.approximate = U
  correction_le :
    let p := zero_lt_one.trans_le entry.frequency_lower
    let E := ScaledSoundCorrectionSpace entry.time_pos.le p b
    let P (m : ℕ) : ScaledSoundCorrectionSpace entry.time_pos.le p (b+m) →L[ℝ] E :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) entry.time_pos.le p 2 (Nat.le_add_right b m)
    carlemanOrderNorm ((3/2:ℝ)*G) freq P correction ≤ ENNReal.ofReal (Real.exp (-γ*G))
  correction_constraint :
    scaledSoundCorrectionConstraint entry.time_pos.le
      (zero_lt_one.trans_le entry.frequency_lower) b correction = 0
  closedTrace :
    let p := zero_lt_one.trans_le entry.frequency_lower
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) entry.time_pos.le p 2 b
    ∀ t, (W (entry.base+correction) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • flowSoundField f (t,x)

/-- The exact solution, its finite approximation and the error estimates
refer to the same selected Mach number and frequency. -/
def HasExactSeedCorrectionAtMachWithBounds (curvature radialBudget : Option ℝ)
    (Rm L Cq Dinit Kstate Ccenter s η : ℝ) (N qProfile q b : ℕ) (μ : ℝ) (retainGraph : Bool := false) (flowCap : Option ℝ := none)
    (baseCap : Option ℝ := none) : Prop :=
    let X : ℝ := μ^(-1/(Rm*L))
    let freq : ℝ := X^L
    let τ : ℝ := 6*X^(-(498:ℝ))
    let T : ℝ := τ/μ
    let R : ℝ := μ⁻¹*X^(9034:ℕ)
    let G : ℝ := 1+(1+Rm)*Real.log freq
    let err : ℝ := Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)
    ∃ (U : SpaceTime → SoundState) (f : Flow)
      (Y : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
      0 < T ∧ IsPreparedSeedPhaseSum X τ μ freq N b U ∧
      SolvesOn f T ∧ R*err ≤ μ^(2:ℕ)*freq⁻¹ ∧
      ContDiffOn ℝ ∞ U (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
        (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ∧
      (∀ x, f.ρ 0 x = ((U (0,x)).snd)⁻¹) ∧
      (∀ (t : Icc (0:ℝ) T) x, f.ρ t (-x) = f.ρ t x ∧ f.v t (-x) = -f.v t x) ∧
      (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = soundFibreEquiv ((f.v t x,(f.ρ t x)⁻¹)-U (t,x))) ∧
      (∀ (i : Fin 2) t x, HasDerivAt (fun r => ζ i.castSucc r x) (ζ i.succ t x) t) ∧
      (∀ i (t : Icc (0:ℝ) T), (Y i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight (5/4) R x • ζ i t x) ∧
      (∀ i k t, HasSpatialWeakDerivativesTo k (fun l => Y i l t)) ∧
      (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight (5/4) R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ err) ∧
      (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (Y i) q‖ ≤ err) ∧
      ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) f ∧
      SeedMachStateBound T μ Kstate f ∧
      SeedMachCenterBound X τ μ freq Ccenter N b qProfile U f (baseCap := baseCap) ∧
      let exactLayer := ∃ L₀ : ExactOuterLayer μ (X^(1/4:ℝ)) 0, L₀.flow = f ∧ L₀.IsManuscriptSeed
      let layer := match flowCap with
        | some Cflow => exactLayer ∧ ∃ g : ExactSeedNewtonGraph T freq R G N b U f,
            0 ≤ g.dLow ∧ g.dLow*g.Bphys ≤ Cflow
        | none => if retainGraph then exactLayer ∧ Nonempty (ExactSeedNewtonGraph T freq R G N b U f)
            else exactLayer
      match curvature with
      | none => layer
      | some Ch => SeedMachEnthalpyHessianBound T μ X Ch f ∧
          match radialBudget with
          | none => layer
          | some δ => SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) f ∧ layer

abbrev HasExactSeedCorrectionAtMachWithCurvature (curvature : Option ℝ)
    (Rm L Cq Dinit Kstate Ccenter s η : ℝ) (N qProfile q b : ℕ) (μ : ℝ) : Prop :=
  HasExactSeedCorrectionAtMachWithBounds curvature none Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ

/-- The exact seed statement used by the original callers. -/
abbrev HasExactSeedCorrectionAtMach
    (Rm L Cq Dinit Kstate Ccenter s η : ℝ) (N qProfile q b : ℕ) (μ : ℝ) : Prop :=
  HasExactSeedCorrectionAtMachWithCurvature none Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
/-- Fix both the Newton flow exponent and the old gradient budget before
the Mach cutoff for the same exact seed and finite approximation. -/
theorem exists_exact_seed_correction_at_manuscript_mach_with_uniform_flow_and_center_budgets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter Ch Cflow Gbase : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 1 ≤ Gbase ∧ 1506 < Rm*L ∧
    ((qProfile*2+3:ℕ):ℝ) < L ∧ SeedFirstRayFrequencyMargin qProfile L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      SeedFirstRayCenterPayment N qProfile (μ^(-1/(Rm*L))) L Ccenter ∧
      HasExactSeedCorrectionAtMachWithBounds (some Ch) (some δ) Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ (flowCap := some Cflow) (baseCap := some Gbase) := by
  intro Rm
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  have dLow1 : 1 ≤ dLow := by
    dsimp only [dLow]
    exact_mod_cast (by omega : 1 ≤ max d₀ (max k₀ 1)+1)
  obtain ⟨Bphys,γ,Bphys0,γpos,select⟩ := exists_selected_seed_inputs_at_manuscript_mach_with_uniform_center_budget hs hη hδ
    bLin b hLin (by omega)
  let Cflow := dLow*Bphys
  have Cflow0 : 0 ≤ Cflow := mul_nonneg (zero_le_one.trans dLow1) Bphys0
  let solver := exists_manuscriptExactChaplyginCorrection_with_trial_bound_of_finite_profile basis
    (d := 1/2) (D := 2) (ν := 1/2) (Cinv := 1) (κ₀ := 1/2) (Qmax := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    q bLin b hLin hb hq dLow dLow1 (Bbase := 2) (Bphys := Bphys) (γ := γ) (by norm_num) γpos.le
  obtain ⟨ε,C,Cq,εpos,Cpos,Cqpos,solve⟩ := solver
  obtain ⟨Derror,DerrorPos,transfer⟩ := initial_data_after_newton_correction q hsq.le
  obtain ⟨N,qProfile,L,Dinit,Kstate,Ccenter,Ch,Gbase,two,hL,dpos,KstatePos,CcenterPos,hCh,Gbase1,lifetime,freqMargin,rayMargin,selected⟩ := select εpos Cpos.le Cqpos.le
  let Dtotal := Dinit+3*(Derror/angularFourierFactor)
  have totalPos : 0 < Dtotal := add_pos_of_pos_of_nonneg dpos
    (mul_nonneg (by norm_num) (div_nonneg DerrorPos.le angularFourierFactor_pos.le))
  have above : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have below : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (mem_of_superset (Iio_mem_nhds zero_lt_one) Iio_subset_Iic_self)
  have rayPaid := eventually_seedFirstRayCenterPayment (N := N)
    ((by norm_num : (0:ℝ) < 1506).trans lifetime) rayMargin CcenterPos.le
  refine ⟨N,qProfile,L,Cq,Dtotal,Kstate,Ccenter,Ch,Cflow,Gbase,two,hL,Cqpos,totalPos,KstatePos,CcenterPos,hCh,Cflow0,Gbase1,
    lifetime,freqMargin,rayMargin,?_⟩
  refine (rayPaid.and ((selected.and (above.and below)).mono ?_))
  intro μ facts
  unfold HasExactSeedCorrectionAtMachWithBounds
  intro X freq τ T R G err
  have data := facts.1
  have hμ := facts.2.1
  have hμ₁ := facts.2.2
  obtain ⟨entry,hx,TR,g1,lf,paid,errorPay,origin,stateTransfer,Finit,centerTransfer⟩ := data
  let U := entry.approximate
  let hT := entry.time_pos
  have aw0 : (0:ℝ) ≤ 5/4 := by norm_num
  have awUpper : (5:ℝ)/4 ≤ 3/2 := by norm_num
  let onGraph := @solve T (5/4) R G freq hT entry.frequency_lower g1 lf aw0 awUpper
    entry.radius_lower TR N paid entry.base
    (fun t x => soundFibreEquiv (U (t,x))-soundRest)
    entry.continuous_slice entry.represents entry.reflection
  have budget := entry.budget
  unfold SeedNewtonSourceBound at budget
  have computed := onGraph budget entry.trial
  let z := computed.choose
  let solution := computed.choose_spec
  let u := solution.choose
  let jets := solution.choose_spec
  let Y := jets.choose
  let correction := jets.choose_spec
  let ζ := correction.choose
  have properties := correction.choose_spec
  have closed := properties.2.2.2.2.2.2.2
  have smooth := closed.1
  have difference (t : Icc (0:ℝ) T) (x : Space) :
      ζ 0 t x = u t x-(soundFibreEquiv (U (t,x))-soundRest) := closed.2.2.1 t x
  let f : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
    fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
  have fInit (x : Space) : f.ρ 0 x = ((U (0,x)).snd)⁻¹ := by
    refine (properties.2.1 x).trans ?_
    change ((U (0,x)).snd-1+1)⁻¹ = _
    rw [sub_add_cancel]
  have fSmooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)) := by
    have v := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn smooth
    have c := ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn smooth).add
      (contDiffOn_const (c := (1:ℝ)))
    apply (v.prodMk c).congr
    intro z _
    exact Prod.ext rfl (inv_inv _)
  have same (t : Icc (0:ℝ) T) (x : Space) :
      ζ 0 t x = soundFibreEquiv ((f.v t x,(f.ρ t x)⁻¹)-U (t,x)) := by
    rw [difference t x,map_sub]
    change u t x-(soundFibreEquiv (U (t,x))-soundRest) =
      soundFibreEquiv ((u (projIcc 0 T hT.le (t:ℝ)) x).snd,((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹⁻¹)-
        soundFibreEquiv (U (t,x))
    rw [projIcc_of_mem hT.le t.property,inv_inv]
    have physical : soundFibreEquiv ((u t x).snd,(u t x).fst+1) = u t x+soundRest := by
      apply (WithLp.equiv 2 (ℝ × Space)).injective
      change ((u t x).fst+1,(u t x).snd) = ((u t x).fst+1,(u t x).snd+0)
      rw [add_zero]
    rw [physical]
    abel
  obtain ⟨vB,cB,vInit,soundInit,densityInit,initialBudget⟩ := Finit
  have errorSize : ‖spatialSobolevTraceSize (Y 0) q‖ ≤ err/angularFourierFactor :=
    (le_div_iff₀ angularFourierFactor_pos).mpr (by
      rw [mul_comm]
      exact closed.2.2.2.2.2.1 0)
  have initial := transfer (aw := 5/4) hT.le aw0 awUpper entry.radius_lower U f
    (Y 0) (ζ 0) vB cB (err/angularFourierFactor) vInit densityInit fInit
    (same (leftEndpoint hT.le)) (closed.2.2.2.2.1 0) (closed.2.2.2.1 0) errorSize
  have exactSound : HasNormAtMost s (fun x : Space => (f.ρ 0 x)⁻¹-1) cB := by
    simpa only [fInit,inv_inv] using soundInit
  have errorSmall := seed_correction_error_le_initial_scale hμ hμ₁ hη
    entry.radius_lower entry.frequency_lower (Real.exp_nonneg _) errorPay
  have exactBudget : 3*(vB+Derror*(err/angularFourierFactor))+cB ≤ Dtotal*μ^(1/(1+η):ℝ) := by
    have hProduct := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right errorSmall angularFourierFactor_pos.le) DerrorPos.le
    calc
      _ = (3*vB+cB)+3*(Derror*(err/angularFourierFactor)) := by ring
      _ ≤ Dinit*μ^(1/(1+η):ℝ)+3*(Derror*(μ^(1/(1+η):ℝ)/angularFourierFactor)) :=
        add_le_add initialBudget (mul_le_mul_of_nonneg_left hProduct (by norm_num))
      _ = _ := by dsimp only [Dtotal]; ring
  let pointwise := closed.2.2.2.2.2.2.1
  have hu (t : Icc (0:ℝ) T) : Continuous (u t) := by
    have hu := smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    change Continuous (u (projIcc 0 T hT.le (t:ℝ))) at hu
    rwa [projIcc_of_mem hT.le t.property] at hu
  let u₀ (t : Icc (0:ℝ) T) (x : Space) := soundFibreEquiv (U (t,x))-soundRest
  have weightedDiff (t : Icc (0:ℝ) T) : (Y 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • (u t x-u₀ t x) := by
    filter_upwards [closed.2.2.2.1 0 t] with x hx
    exact hx.trans (congrArg _ (difference t x))
  let hf := zero_lt_one.trans_le entry.frequency_lower
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (initialGaugeBounds_of_finiteProfile hf N _ _ budget).1
  have state := corrected_slab_fields_of_finite_carleman_base hT hf aw0 awUpper entry.radius_lower b
    entry.base finite u₀ u (Y 0) hu entry.represents weightedDiff (closed.2.2.2.2.1 0)
  let seed : ClosedSeedNewtonSolution U T (5/4) R err q := by
    refine {
      flow := f
      solves := properties.1
      closedSmooth := fSmooth
      initialDensity := fInit
      reflection := properties.2.2.1
      subsonic := ?range
      jet := ζ
      weightedJet := Y
      physicalError := same
      timeDerivative := closed.2.1
      representative := closed.2.2.2.1
      weakDerivatives := closed.2.2.2.2.1
      weightedL2 := closed.2.2.2.2.2.1
      weightedPointwise := pointwise
      spatialDecay := state.1
      spatialSobolev := state.2 }
    case range =>
      intro t x
      change (1:ℝ)/2 ≤ ((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹⁻¹ ∧
        ((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹⁻¹ ≤ 2 ∧
        ‖(u (projIcc 0 T hT.le (t:ℝ)) x).snd‖ ≤ (1/2:ℝ)*((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹⁻¹
      rw [projIcc_of_mem hT.le t.property,inv_inv]
      exact properties.2.2.2.1 t x
  have q1 : 1 ≤ q := by
    have qp : (0:ℝ) < (q:ℝ) := (by norm_num : (0:ℝ) < 5/2).trans (hs.trans hsq)
    exact Nat.succ_le_of_lt (by exact_mod_cast qp)
  have q2 : 2 ≤ q := by
    have h : (2:ℝ) ≤ (q:ℝ) := (by norm_num : (2:ℝ) ≤ 5/2).trans (hs.trans hsq).le
    exact_mod_cast h
  have physical := centerTransfer q q1 seed
  have layer := exists_manuscript_seed_layer_of_flow (one_le_two.trans ((by norm_num : (2:ℝ) ≤ 16).trans hx))
    rfl f properties.1 (fun t x => (properties.2.2.1 t x).2)
    (by norm_num : (0:ℝ) < 5/4) (zero_lt_one.trans_le entry.radius_lower)
    state.1 (state.2 (leftEndpoint hT.le))
  have stateBound := stateTransfer f (fun t x => by
    rw [← same t x]
    have hWeight : 1 ≤ conjugatingWeight (5/4) R x :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact (le_mul_of_one_le_left (norm_nonneg (ζ 0 t x)) hWeight).trans
      (pointwise 0 [] (Nat.zero_le q) t x))
  have exactGraph : ∃ g : ExactSeedNewtonGraph T freq R G N b U f,
      0 ≤ g.dLow ∧ g.dLow*g.Bphys ≤ Cflow := by
    refine ⟨{
      dLow := dLow
      Bphys := Bphys
      γ := γ
      ε := ε
      C := C
      bLin := bLin
      trialExponentPos := γpos
      entry := entry
      correction := z
      approximate_eq := rfl
      correction_le := closed.2.2.2.2.2.2.2
      correction_constraint := properties.2.2.2.2.2.1
      closedTrace := ?_ },zero_le_one.trans dLow1,le_rfl⟩
    intro p W t
    filter_upwards [properties.2.2.2.2.2.2.1 t] with x hx
    rw [hx]
    apply congrArg (fun y : AcousticFibre => conjugatingWeight (5/4) R x • y)
    apply WithLp.ofLp_injective 2
    change (u t x).ofLp =
      ((((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹⁻¹)-1,
        (u (projIcc 0 T hT.le (t:ℝ)) x).snd)
    rw [projIcc_of_mem hT.le t.property,inv_inv,add_sub_cancel_right]
    rfl
  refine ⟨U,f,Y,ζ,hT,origin,properties.1,errorPay,entry.smooth,fSmooth,fInit,properties.2.2.1,same,
    closed.2.1,closed.2.2.2.1,closed.2.2.2.2.1,pointwise,closed.2.2.2.2.2.1,
    ⟨_,cB,initial.1,initial.2,exactSound,exactBudget⟩,stateBound,physical.1,⟨physical.2.1 q2,physical.2.2,layer,exactGraph⟩⟩

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 15000000 in
/-- Keep the same uniform flow graph and the original center remainder. -/
theorem exists_exact_seed_correction_at_manuscript_mach_with_uniform_flow_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter Ch Cflow : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 1506 < Rm*L ∧
    ((qProfile*2+3:ℕ):ℝ) < L ∧ SeedFirstRayFrequencyMargin qProfile L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      SeedFirstRayCenterPayment N qProfile (μ^(-1/(Rm*L))) L Ccenter ∧
      HasExactSeedCorrectionAtMachWithBounds (some Ch) (some δ) Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ (flowCap := some Cflow) := by
  intro Rm
  have inputs := exists_exact_seed_correction_at_manuscript_mach_with_uniform_flow_and_center_budgets
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases inputs with ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,Cflow,Gbase,hN,hL,hCq,hInit,hState,
    hCenter,hH,hFlow,_,hTime,hFreq,rayMargin,seed⟩
  refine ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,Cflow,hN,hL,hCq,hInit,hState,hCenter,hH,hFlow,
    hTime,hFreq,rayMargin,seed.mono ?_⟩
  intro μ h
  have actual := h.2
  rcases actual with ⟨U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hInit,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hState,hCenter,hHessian,hRadial,hLayer,hGraph⟩
  exact ⟨h.1,U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hInit,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hState,hCenter.without_base_bound,hHessian,hRadial,hLayer,hGraph⟩

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 15000000 in
/-- The original first-ray entry retains the same graph from the uniform-flow construction. -/
theorem exists_exact_seed_correction_at_manuscript_mach_with_first_ray_margin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter Ch : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1506 < Rm*L ∧
    ((qProfile*2+3:ℕ):ℝ) < L ∧ SeedFirstRayFrequencyMargin qProfile L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      SeedFirstRayCenterPayment N qProfile (μ^(-1/(Rm*L))) L Ccenter ∧
      HasExactSeedCorrectionAtMachWithBounds (some Ch) (some δ) Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ (retainGraph := true) := by
  intro Rm
  have inputs := exists_exact_seed_correction_at_manuscript_mach_with_uniform_flow_budget
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases inputs with ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,Cflow,hN,hL,hCq,hInit,hState,
    hCenter,hH,_,hTime,hFreq,rayMargin,seed⟩
  refine ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,hN,hL,hCq,hInit,hState,hCenter,hH,hTime,hFreq,
    rayMargin,seed.mono ?_⟩
  intro μ h
  have actual := h.2
  rcases actual with ⟨U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hInit,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hState,hCenter,hHessian,hRadial,hLayer,g,_,_⟩
  exact ⟨h.1,U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hInit,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hState,hCenter,hHessian,hRadial,hLayer,⟨g⟩⟩

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 15000000 in
/-- The original exact radial envelope entry follows from the same selected seed. -/
theorem exists_exact_seed_correction_at_manuscript_mach_with_spatial_radial_envelope
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter Ch : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1506 < Rm*L ∧
    ((qProfile*2+3:ℕ):ℝ) < L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasExactSeedCorrectionAtMachWithBounds (some Ch) (some δ) Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ := by
  intro Rm
  have inputs := exists_exact_seed_correction_at_manuscript_mach_with_first_ray_margin
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases inputs with ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,hN,hL,hCq,hInit,hState,hCenter,hH,hTime,hFreq,_,seed⟩
  refine ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,hN,hL,hCq,hInit,hState,hCenter,hH,hTime,hFreq,
    seed.mono ?_⟩
  intro μ h
  have actual := h.2
  rcases actual with ⟨U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hInit,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hState,hCenter,hHessian,hRadial,hLayer,_⟩
  exact ⟨U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hInit,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hState,hCenter,hHessian,hRadial,hLayer⟩

/-- Keep the existing exact seed entry for the two enthalpy estimates. -/
theorem exists_exact_seed_correction_at_manuscript_mach_with_enthalpy_hessian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter Ch : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1506 < Rm*L ∧
    ((qProfile*2+3:ℕ):ℝ) < L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasExactSeedCorrectionAtMachWithCurvature (some Ch) Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ := by
  intro Rm
  obtain ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,hN,hL,hCq,hInit,hState,hCenter,hH,hTime,hFreq,seed⟩ :=
    exists_exact_seed_correction_at_manuscript_mach_with_spatial_radial_envelope
      basis hs hη (δ := 1) zero_lt_one q bLin b hsq hLin hb hq
  refine ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,hN,hL,hCq,hInit,hState,hCenter,hH,hTime,hFreq,seed.mono ?_⟩
  intro μ h
  obtain ⟨U,f,Y,ζ,hT,hPhase,hSolve,hPay,hUSmooth,hfSmooth,hDensity,hParity,hError,hDeriv,
    hRep,hWeak,hPointwise,hNorm,hFourier,hState,hCenter,hCurv,_,hLayer⟩ := h
  exact ⟨U,f,Y,ζ,hT,hPhase,hSolve,hPay,hUSmooth,hfSmooth,hDensity,hParity,hError,hDeriv,
    hRep,hWeak,hPointwise,hNorm,hFourier,hState,hCenter,hCurv,hLayer⟩

/-- Keep the existing frequency-margin entry for consumers of the same
seed estimates that only need the original outputs. -/
theorem exists_exact_seed_correction_at_manuscript_mach_with_frequency_margin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 1506 < Rm*L ∧
    ((qProfile*2+3:ℕ):ℝ) < L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasExactSeedCorrectionAtMach Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ := by
  intro Rm
  obtain ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,hN,hL,hCq,hInit,hState,hCenter,_,hTime,hFreq,seed⟩ :=
    exists_exact_seed_correction_at_manuscript_mach_with_enthalpy_hessian
      basis hs hη q bLin b hsq hLin hb hq
  refine ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,hN,hL,hCq,hInit,hState,hCenter,hTime,hFreq,seed.mono ?_⟩
  intro μ selected
  obtain ⟨U,f,Y,ζ,hT,hPhase,hSolve,hPay,hUSmooth,hfSmooth,hDensity,hParity,hError,hDeriv,
    hRep,hWeak,hPointwise,hNorm,hFourier,hState,hCenter,_,hLayer⟩ := selected
  exact ⟨U,f,Y,ζ,hT,hPhase,hSolve,hPay,hUSmooth,hfSmooth,hDensity,hParity,hError,hDeriv,
    hRep,hWeak,hPointwise,hNorm,hFourier,hState,hCenter,hLayer⟩

/-- Retain the original exact seed interface for the integer outer layer and
other callers that only need the constructed solution and its estimates. -/
theorem exists_exact_seed_correction_at_manuscript_mach
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter : ℝ),
    2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 1506 < Rm*L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasExactSeedCorrectionAtMach Rm L Cq Dinit Kstate Ccenter s η N qProfile q b μ := by
  intro Rm
  obtain ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,hN,hL,hCq,hInit,hState,hCenter,hTime,_,seed⟩ :=
    exists_exact_seed_correction_at_manuscript_mach_with_frequency_margin
      basis hs hη q bLin b hsq hLin hb hq
  exact ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,hN,hL,hCq,hInit,hState,hCenter,hTime,seed⟩

end ChaplyginBlowup.Seed
