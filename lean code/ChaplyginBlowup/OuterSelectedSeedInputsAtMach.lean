import ChaplyginBlowup.OuterSeedTrialNeighborhoodAtMach
import ChaplyginBlowup.OuterReflectedSeedAtMach
import ChaplyginBlowup.SeedSelectedForNewtonTrial
import ChaplyginBlowup.SeedFiniteStateSumsAtTrialFrequency
import ChaplyginBlowup.OuterSelectedSeedBaseState
import ChaplyginBlowup.SeedCenterC1OnCorrectedHistory
import ChaplyginBlowup.OuterSeedExactHessianFromSelectedProfile
import ChaplyginBlowup.OuterSeedExactRadialFromSelectedProfile
import ChaplyginBlowup.OuterSeedFirstRayFrequency
import ChaplyginBlowup.SeedPreparedCenterRaySlowTime

/-! Select the actual finite history and the trial frequency before forming
the two Newton inputs on a single weighted graph. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

/-- The uncorrected velocity and sound traces and the original physical
initial density use the same Fourier budget. -/
def SeedInitialFourierBudget (s cap : ℝ) (U : SpaceTime → SoundState) : Prop :=
  ∃ vBudget cBudget : ℝ,
    (∀ i : Fin 3, HasNormAtMost s (fun x : Space => (U (0,x)).fst i) vBudget) ∧
    HasNormAtMost s (fun x : Space => (U (0,x)).snd-1) cBudget ∧
    HasNormAtMost s (fun x : Space => ((U (0,x)).snd)⁻¹-1) cBudget ∧
    3*vBudget+cBudget ≤ cap

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 8500000 in
/-- The original weighted graph and both inputs consumed by the same
Newton solver at a fixed physical time and frequency. -/
structure SelectedSeedNewtonEntry
    (T freq R G dLow Bphys γ ε C : ℝ) (N bLin b : ℕ) where
  graph_order : 2 ≤ b
  time_pos : 0 < T
  frequency_lower : 1 ≤ freq
  radius_lower : 1 ≤ R
  approximate : SpaceTime → SoundState
  base : ScaledSoundCorrectionSpace time_pos.le (zero_lt_one.trans_le frequency_lower) b
  smooth : ContDiffOn ℝ ∞ approximate (Icc (0:ℝ) T ×ˢ (univ : Set Space))
  continuous_slice : ∀ t : Icc (0:ℝ) T, Continuous fun x => soundFibreEquiv (approximate (t,x))-soundRest
  represents :
    let p := zero_lt_one.trans_le frequency_lower
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) time_pos.le p 2 b
    ∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • (soundFibreEquiv (approximate (t,x))-soundRest)
  reflection :
    let p := zero_lt_one.trans_le frequency_lower
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) time_pos.le p 2 b
    W base = soundTraceReflection T (W base)
  budget :
    SeedNewtonSourceBound time_pos.le (zero_lt_one.trans_le frequency_lower)
      (by norm_num : (0:ℝ) ≤ 5/4) (zero_lt_one.trans_le radius_lower) b N graph_order G base
  trial :
    ManuscriptNewtonTrialNeighborhood time_pos.le (zero_lt_one.trans_le frequency_lower)
      (1/2) 2 (1/2) 1 (1/2) 1 ε C dLow Bphys G (5/4) R γ bLin b base

/-- The physical approximate field keeps the finite family, phase and parent
used to construct it. -/
def IsPreparedSeedPhaseSum (X τ μ freq : ℝ) (N b : ℕ) (U : SpaceTime → SoundState) : Prop :=
  ∃ (speed A Q At Qt B Rn P r M Mt : ℝ) (q : ℕ) (w : Flow) (φ : SpaceTime → ℝ)
    (m a : SpaceTime → Space) (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K ∧
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) ∧
    U = fun z => (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)+
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)

/-- The uniform low-order state bounds required to start the outer iteration. -/
def SeedMachStateBound (T μ Kstate : ℝ) (flow : Flow) : Prop :=
  ∀ (t : Icc (0:ℝ) T) x,
    ‖flow.v t x‖ ≤ Kstate*μ ∧ ‖(flow.ρ t x)⁻¹-1‖ ≤ Kstate*μ^2

/-- A physical correction within the selected error budget preserves both Mach scales. -/
def SeedMachStateTransfer (T μ Kstate err : ℝ) (U : SpaceTime → SoundState) : Prop :=
  ∀ flow : Flow,
    (∀ (t : Icc (0:ℝ) T) x,
      ‖soundFibreEquiv ((flow.v t x,(flow.ρ t x)⁻¹)-U (t,x))‖ ≤ err) →
    SeedMachStateBound T μ Kstate flow

/-- The closed slow-time center remainder relative to the parent and first
packet of the same finite approximation. -/
def SeedMachCenterRemainderBound (X τ μ freq E : ℝ) (N b q : ℕ)
    (U : SpaceTime → SoundState) (flow : Flow) (baseCap : Option ℝ := none) : Prop :=
  ∃ (speed A Q At Qt B Rn P r M Mt : ℝ) (w : Flow) (φ : SpaceTime → ℝ)
    (m a : SpaceTime → Space) (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K ∧
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) ∧
    U = (fun z => (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)+
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)) ∧
    let rem (s : ℝ) := let t := s/μ
      μ⁻¹ • fderiv ℝ (flow.v t) 0 - (μ⁻¹ • fderiv ℝ (w.v t) 0 +
        (μ⁻¹*(angularWidth X)⁻¹) • (innerSL ℝ (m (t,0))).smulRight (a (t,0)))
    let bound := ∀ s ∈ Icc 0 τ, ‖rem s‖ ≤ E ∧ ‖derivWithin rem (Icc 0 τ) s‖ ≤ E
    ContDiffOn ℝ 1 rem (Icc 0 τ) ∧
      match baseCap with
      | none => bound
      | some G => bound ∧ SeedBaseCenterGradientBound τ μ G w

/-- The center bound supplied by the finite approximation and its exact correction. -/
def SeedMachCenterBound (X τ μ freq C : ℝ) (N b q : ℕ)
    (U : SpaceTime → SoundState) (flow : Flow) (baseCap : Option ℝ := none) : Prop :=
  SeedMachCenterRemainderBound X τ μ freq
    (C*(((Finset.Icc 2 N).card:ℝ)*(4*X^(q*2))+1)*freq⁻¹) N b q U flow (baseCap := baseCap)

/-- Read the paid center bound on the same actual seed, with the same
parent, first polarization and finite phase sum. -/
theorem SeedMachCenterBound.first_ray_remainder {X τ μ L C : ℝ} {N b q : ℕ}
    {U : SpaceTime → SoundState} {f : Flow} {baseCap : Option ℝ}
    (h : SeedMachCenterBound X τ μ (X^L) C N b q U f (baseCap := baseCap))
    (paid : SeedFirstRayCenterPayment N q X L C) :
    SeedMachCenterRemainderBound X τ μ (X^L) ((X^L)^(-(1/4:ℝ))) N b q U f (baseCap := baseCap) := by
  obtain ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,w,φ,m,a,P₂,V,K,hHistory,hProfiles,hU,hReg,hBound⟩ := h
  refine ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,w,φ,m,a,P₂,V,K,hHistory,hProfiles,hU,hReg,?_⟩
  cases baseCap with
  | none => exact fun s hs => ⟨(hBound s hs).1.trans paid,(hBound s hs).2.trans paid⟩
  | some G => exact ⟨fun s hs => ⟨(hBound.1 s hs).1.trans paid,(hBound.1 s hs).2.trans paid⟩,hBound.2⟩

/-- Keep the center estimate and its witnesses when a caller only needs
the original remainder budget. -/
theorem SeedMachCenterBound.without_base_bound {X τ μ freq C G : ℝ} {N b q : ℕ}
    {U : SpaceTime → SoundState} {f : Flow}
    (h : SeedMachCenterBound X τ μ freq C N b q U f (baseCap := some G)) :
    SeedMachCenterBound X τ μ freq C N b q U f := by
  obtain ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,w,φ,m,a,P₂,V,K,hHistory,hProfiles,hU,hReg,hBound,_⟩ := h
  exact ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,w,φ,m,a,P₂,V,K,hHistory,hProfiles,hU,hReg,hBound⟩

/-- An actual prepared seed at the selected Mach number and frequency. -/
def HasSelectedSeedNewtonEntryWithBounds (curvature radialBudget : Option ℝ)
    (Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow : ℝ) (N bLin b q : ℕ) (μ : ℝ) (baseCap : Option ℝ := none) : Prop :=
    let X : ℝ := μ^(-1/(Rm*L))
    let freq : ℝ := X^L
    let τ : ℝ := 6*X^(-(498:ℝ))
    let T : ℝ := τ/μ
    let R : ℝ := μ⁻¹*X^(9034:ℕ)
    let G : ℝ := 1+(1+Rm)*Real.log freq
    let err : ℝ := Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)
    ∃ entry : SelectedSeedNewtonEntry T freq R G dLow Bphys γ ε C N bLin b,
      16 ≤ X ∧ T ≤ R ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧ Cq*G ≤ (N:ℝ)*Real.log freq ∧
      R*err ≤ μ^2*freq⁻¹ ∧ IsPreparedSeedPhaseSum X τ μ freq N b entry.approximate ∧
      SeedMachStateTransfer T μ Kstate err entry.approximate ∧
      SeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) entry.approximate ∧
      ∀ q₀, 1 ≤ q₀ → ∀ seed : ClosedSeedNewtonSolution entry.approximate T (5/4) R err q₀,
        match curvature with
        | none => SeedMachCenterBound X τ μ freq Ccenter N b q entry.approximate seed.flow (baseCap := baseCap)
        | some Ch => SeedMachCenterBound X τ μ freq Ccenter N b q entry.approximate seed.flow (baseCap := baseCap) ∧
            match radialBudget with
            | none => 2 ≤ q₀ → SeedMachEnthalpyHessianBound T μ X Ch seed.flow
            | some δ => (2 ≤ q₀ → SeedMachEnthalpyHessianBound T μ X Ch seed.flow) ∧
                SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) seed.flow

abbrev HasSelectedSeedNewtonEntryWithCurvature (curvature : Option ℝ)
    (Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow : ℝ) (N bLin b q : ℕ) (μ : ℝ) : Prop :=
  HasSelectedSeedNewtonEntryWithBounds curvature none
    Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ

/-- The selection statement used by the original callers. -/
abbrev HasSelectedSeedNewtonEntry
    (Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow : ℝ) (N bLin b q : ℕ) (μ : ℝ) : Prop :=
  HasSelectedSeedNewtonEntryWithCurvature none
    Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 24000000 in
theorem exists_selected_seed_inputs_at_manuscript_mach_with_uniform_center_budget
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let Rm : ℝ := s+11+s/η
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Cq : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ Cq →
    ∃ (N q : ℕ) (L Dinit Kstate Ccenter Ch Gbase : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1 ≤ Gbase ∧ 1506 < Rm*L ∧
      ((q*2+3:ℕ):ℝ) < L ∧ SeedFirstRayFrequencyMargin q L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasSelectedSeedNewtonEntryWithBounds (some Ch) (some δ) Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ (baseCap := some Gbase) := by
  intro Rm d₀ k₀ dLow
  let aw : ℝ := 5/4
  have hs0 : 0 < s := (by norm_num : (0:ℝ) < 5/2).trans hs
  have rm : 0 < Rm := by dsimp only [Rm]; positivity
  let trial := @exists_seed_trial_neighborhood_at_mach 1 (1/2) 1 Rm aw
    (by norm_num) (by norm_num) le_rfl rm (by norm_num [aw]) (by norm_num [aw]) bLin b hLin hb
  obtain ⟨Bphys,γ,Bpos,γpos,trialSpec⟩ := trial
  refine ⟨Bphys,γ,Bpos,γpos,?_⟩
  intro ε C Cq εpos Cpos Cqpos
  let smallε := min ε 1
  have he : 0 < smallε := lt_min εpos zero_lt_one
  have heMom : smallε^(4/3:ℝ) ≤ 1 := by
    exact (Real.rpow_le_rpow he.le (min_le_right ε 1) (by norm_num)).trans_eq (Real.one_rpow _)
  let q₀ := ⌊max (s+8) 20⌋₊+1
  let N := ⌊(2*Cq+9034+2)*(1+Rm)+2⌋₊+1
  let family := exists_actual_profiles_for_newton_trial (Cq := Cq) (dR := 9034)
    hs hη Cqpos (by norm_num) b (by omega)
  obtain ⟨speed,A,Q,family⟩ := family
  obtain ⟨At,Qt,B,family⟩ := family
  obtain ⟨Rn,P,r,family⟩ := family
  obtain ⟨M,Mt,Dinit,family⟩ := family
  obtain ⟨qm,p,kCyl,family⟩ := family
  obtain ⟨hspeed,hA,hQ,hAt,hQt,family⟩ := family
  obtain ⟨hB,hRn,hP,hr,hM,hMt,dpos,two,select⟩ := family
  let chosen := @trialSpec speed A Q At Qt B Rn P r M Mt hspeed hA hQ hAt hQt hB hRn hr hM hMt
    smallε C ε he heMom Cpos (min_le_left ε 1) N qm kCyl two
  obtain ⟨τH,Ch,hτH,hCh,hessian⟩ := PreparedFiniteSeedHistory.corrected_seed_enthalpy_hessian
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hRn hr hM hMt
  obtain ⟨kH,hessianAt⟩ := hessian N qm two
  let k := max chosen.choose kH
  let j := chosen.choose_spec.choose
  let cost := max (max (p:ℝ) (qm*2+3:ℕ)) (max (max (kCyl:ℝ) k) (max (j:ℝ) 9034))
  let L : ℝ := (⌊max (10*(cost+q₀+100)) (1506/Rm)⌋₊:ℝ)+1
  have plan := select k j
  have rayMargin : SeedFirstRayFrequencyMargin qm L :=
    seedFirstRayFrequencyMargin_of_selection Rm q₀ p qm kCyl k j
  have hL := plan.1
  have lifetime := plan.2.1
  have cQ := plan.2.2.1
  have cK := plan.2.2.2.1
  have cJ := plan.2.2.2.2.1
  obtain ⟨Kbase,KbasePos,closedState⟩ := PreparedFiniteSeedHistory.closed_corrected_state
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt)
    (B := B) (R := Rn) (P := P) hr hM hMt
  let nv : ℝ := (Finset.Icc 1 N).card
  let nc : ℝ := (Finset.Icc 2 N).card
  let Kstate := Kbase+max nv nc+1
  have KstatePos : 0 < Kstate := by
    have nonneg : 0 ≤ max nv nc := (Nat.cast_nonneg _).trans (le_max_left nv nc)
    exact add_pos (add_pos_of_pos_of_nonneg KbasePos nonneg) zero_lt_one
  obtain ⟨Ccenter,CcenterPos,center⟩ := PreparedFiniteSeedHistory.corrected_center_from_actual_tensors
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hRn hr hM hMt
  have baseGrad := PreparedFiniteSeedHistory.center_base_gradient_slow_time_bounds
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (Bn := B) (Rn := Rn) (P := P) hr hM hMt
  rcases baseGrad with ⟨Gbase,Gbase1,baseGradient⟩
  refine ⟨N,qm,L,Dinit,Kstate,Ccenter,Ch,Gbase,two,hL,dpos,KstatePos,CcenterPos,hCh,Gbase1,
    lifetime,cQ,rayMargin,?_⟩
  have kTrial : (chosen.choose:ℝ) ≤ L :=
    (Nat.cast_le.mpr (le_max_left _ _)).trans cK
  have kHessian : (kH:ℝ) ≤ L := (Nat.cast_le.mpr (le_max_right _ _)).trans cK
  have gate := chosen.choose_spec.choose_spec (L := L) hL lifetime cQ kTrial cJ
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) (mul_pos rm (zero_lt_one.trans_le hL)))
  have decay := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 498)).comp grow).const_mul 6
  have short : ∀ᶠ μ in 𝓝[>] (0:ℝ), 6*(μ^(-1/(Rm*L)))^(-(498:ℝ)) ≤ τH := by
    rw [mul_zero] at decay
    exact (decay.eventually (Iio_mem_nhds hτH)).mono fun _ h => h.le
  have radial := @PreparedFiniteSeedHistory.eventually_actual_radial_feedback_at_mach
    speed A Q At Qt B Rn P r M Mt hspeed hr hM hMt N b qm two (by omega)
    L Rm (δ/4) cQ lifetime (by positivity)
  let CA := 1+(aw-1)⁻¹+(1+(4*aw-1)⁻¹)^(1/4:ℝ)
  have CA0 : 0 ≤ CA := by
    dsimp only [CA,aw]
    positivity
  have machToZero : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have errCost : ∀ᶠ μ in 𝓝[>] (0:ℝ), 6*CA*μ^2 ≤ δ/2 := by
    have lim := (machToZero.pow 2).const_mul (6*CA)
    have zero : (6*CA)*(0:ℝ)^2 = 0 := by ring
    rw [zero] at lim
    exact (lim.eventually_lt_const (half_pos hδ)).mono fun _ h => h.le
  refine ((plan.2.2.2.2.2.and gate).and (short.and (radial.and errCost))).mono ?_
  intro μ facts
  unfold HasSelectedSeedNewtonEntryWithBounds
  intro X freq τ T R G err
  have seedData := facts.1.1
  have mu : 0 < μ := seedData.1
  have prepared := facts.1.2
  have hx16 : 16 ≤ X := seedData.2.2.1
  have hx : 2 ≤ X := (by norm_num : (2:ℝ) ≤ 16).trans hx16
  have hf : 1 ≤ freq := prepared.choose_spec.choose_spec.choose
  have hτ : 0 < τ := prepared.choose
  have timeData := seedData.2.2.2.2.2.2.2
  let history := timeData.2.2.2.2.2.2
  let w := history.choose
  let phase := history.choose_spec
  let φ := phase.choose
  let normal := phase.choose_spec
  let m := normal.choose
  let amplitude := normal.choose_spec
  let a := amplitude.choose
  let second := amplitude.choose_spec
  let P₂ := second.choose
  let profiles := second.choose_spec
  let V := profiles.choose
  let support := profiles.choose_spec
  let K := support.choose
  have fields := support.choose_spec
  have data := fields.1
  have grades := fields.2.1
  have Finit := fields.2.2.1
  have ready := prepared.choose_spec.choose_spec.choose_spec.choose_spec
  have R1 : 1 ≤ R := ready.1
  have TR : T ≤ R := ready.2.1
  have g1 : 1 ≤ G := ready.2.2.1
  have lf : Real.log freq ≤ G := ready.2.2.2.1
  let hT := div_pos hτ mu
  let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  let U (z : SpaceTime) := W z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
  let pf := zero_lt_one.trans_le hf
  let base := (data.existsUnique_weighted_base_graph hτ mu pf aw R b).exists.choose
  have hData := @ready.2.2.2.2.2 w φ m a P₂ V K data grades
    (fields.2.2.2.2 aw (by norm_num [aw,Set.mem_Ioo]))
  have sU := data.finite_phaseGraph_contDiff freq
  let u₀ (t : Icc (0:ℝ) T) (x : Space) := soundFibreEquiv (U (t,x))-soundRest
  have iniCont (t : Icc (0:ℝ) T) : Continuous (u₀ t) := (soundFibreEquiv.continuous.comp
    (sU.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩))).sub continuous_const
  have hTrace := (data.existsUnique_weighted_base_graph hτ mu pf aw R b).exists.choose_spec.1
  have reflection := data.closed_reflected_newton_graph hx hτ mu two
  have parity := ((reflection.2 freq pf).2 aw R b).1
  have paid : Cq*G ≤ (N:ℝ)*Real.log freq := timeData.2.2.2.2.1
  have errorPay : R*err ≤ μ^2*freq⁻¹ := timeData.2.2.2.2.2.1
  let entry : SelectedSeedNewtonEntry T freq R G dLow Bphys γ ε C N bLin b := by
    refine {
      graph_order := ?order
      time_pos := hT
      frequency_lower := hf
      radius_lower := R1
      approximate := U
      base := ?base
      smooth := ?smooth
      continuous_slice := ?continuous
      represents := ?rep
      reflection := ?reflect
      budget := ?budget
      trial := ?trial }
    case order => omega
    case base => exact base
    case smooth => exact sU
    case continuous => exact iniCont
    case rep => exact hTrace
    case reflect => exact parity
    case budget => with_reducible exact hData.1
    case trial => with_reducible exact hData.2
  have mu1 : μ ≤ 1 := seedData.2.1.trans (by norm_num)
  refine ⟨entry,hx16,TR,g1,lf,paid,errorPay,?_,?_,Finit,?_⟩
  · exact ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,qm,w,φ,m,a,P₂,V,K,data,grades,rfl⟩
  · intro flow difference
    have hqm : (qm:ℝ) ≤ L := by
      refine le_trans ?_ cQ.le
      exact_mod_cast (by omega : qm ≤ qm*2+3)
    have freqGate : X^qm ≤ freq := (Real.rpow_natCast X qm).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hx) hqm)
    have sum := finite_state_sums_at_trial_frequency mu.le hf freqGate grades
    have correctedError : err ≤ μ^2*freq⁻¹ :=
      (le_mul_of_one_le_left (Real.exp_nonneg _) R1).trans errorPay
    exact closedState hτ mu mu1 hf data flow nv nc correctedError difference
      (fun t x => (sum t x (freq*φ (t,x))).1) (fun t x => (sum t x (freq*φ (t,x))).2)
  · intro q₀ hq₀ seed
    have centerBound := center data hx hτ mu mu1 hf (one_le_two.trans two)
      (by omega) hq₀ grades R1 (Real.exp_nonneg _) errorPay seed
    have hBase : SeedBaseCenterGradientBound τ μ Gbase w := baseGradient hτ mu mu1 data
    refine ⟨⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,w,φ,m,a,P₂,V,K,data,grades,rfl,
      centerBound.1,centerBound.2,hBase⟩,?_,?_⟩
    · intro hq₂
      have payH : X^kH ≤ freq := (Real.rpow_natCast X kH).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hx) kHessian)
      have rm1 : 1 ≤ Rm := by
        dsimp only [Rm]
        linarith only [hs0, div_nonneg hs0.le hη.le]
      have mach : μ ≤ freq⁻¹ := by
        rw [seedData.2.2.2.2.1, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hf (neg_le_neg rm1)
      have oneProd : μ*freq ≤ 1 :=
        (mul_le_mul_of_nonneg_right mach (zero_le_one.trans hf)).trans_eq
          (inv_mul_cancel₀ (zero_lt_one.trans_le hf).ne')
      have scale : μ^2*freq ≤ 1 := calc
        _ = μ*(μ*freq) := by ring
        _ ≤ μ*1 := mul_le_mul_of_nonneg_left oneProd mu.le
        _ ≤ 1 := by simpa only [mul_one] using mu1
      have correctionPay : err ≤ μ^2/freq :=
        ((le_mul_of_one_le_left (Real.exp_nonneg _) R1).trans errorPay).trans_eq (div_eq_mul_inv _ _).symm
      exact hessianAt hx hτ facts.2.1 mu mu1 hf payH scale data grades (by norm_num [aw])
        (Real.exp_nonneg _) correctionPay hq₂ seed
    · obtain ⟨E,hMeas,hMono,hE0,hBudget,hCoeff⟩ := facts.2.2.1
      have half : (δ/2)/2 = δ/4 := by ring
      obtain ⟨mE,aE,nE,iE,bE,gE⟩ := seed.spatial_radial_envelope (budget := δ/2)
        (by norm_num [aw]) (zero_lt_one.trans_le R1) TR (Real.exp_nonneg _) errorPay
        (half_pos hδ).le hq₀ sU E hMeas hMono hE0 (hCoeff data grades) (half.symm ▸ hBudget)
      refine ⟨_,mE,aE,nE,iE,bE.trans (ENNReal.ofReal_le_ofReal ?_),gE⟩
      change δ/2+6*CA*(μ^2*freq⁻¹) ≤ δ
      have correctionCost : (6*CA)*(μ^2*freq⁻¹) ≤ δ/2 :=
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg μ)
          (inv_le_one_of_one_le₀ hf)) (mul_nonneg (by norm_num) CA0)).trans facts.2.2.2
      linarith only [correctionCost]

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 15000000 in
/-- Project the original center remainder from the same selection. -/
theorem exists_selected_seed_inputs_at_manuscript_mach_with_first_ray_margin
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let Rm : ℝ := s+11+s/η
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Cq : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ Cq →
    ∃ (N q : ℕ) (L Dinit Kstate Ccenter Ch : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1506 < Rm*L ∧
      ((q*2+3:ℕ):ℝ) < L ∧ SeedFirstRayFrequencyMargin q L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasSelectedSeedNewtonEntryWithBounds (some Ch) (some δ) Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ := by
  intro Rm d₀ k₀ dLow
  have selection := exists_selected_seed_inputs_at_manuscript_mach_with_uniform_center_budget hs hη hδ bLin b hLin hb
  rcases selection with ⟨Bphys,γ,hB,hγ,select⟩
  refine ⟨Bphys,γ,hB,hγ,?_⟩
  intro ε C Cq hε hC hCq
  have candidates := select hε hC hCq
  rcases candidates with ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,Gbase,hN,hL,hInit,hState,hCenter,hH,_,hTime,hFreq,rayMargin,entry⟩
  refine ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,hN,hL,hInit,hState,hCenter,hH,hTime,hFreq,rayMargin,entry.mono ?_⟩
  intro μ h
  rcases h with ⟨e,hX,hTR,hG,hLog,hNpay,hErr,hPhase,hStateTransfer,hFourier,hTransfer⟩
  refine ⟨e,hX,hTR,hG,hLog,hNpay,hErr,hPhase,hStateTransfer,hFourier,?_⟩
  intro q₀ hq₀ seed
  have bounds := hTransfer q₀ hq₀ seed
  exact ⟨bounds.1.without_base_bound,bounds.2⟩

/-- The selected radial envelope, with the center frequency margin available
from the same selection. -/
theorem exists_selected_seed_inputs_at_manuscript_mach_with_spatial_radial_envelope
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let Rm : ℝ := s+11+s/η
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Cq : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ Cq →
    ∃ (N q : ℕ) (L Dinit Kstate Ccenter Ch : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1506 < Rm*L ∧
      ((q*2+3:ℕ):ℝ) < L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasSelectedSeedNewtonEntryWithBounds (some Ch) (some δ) Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ := by
  intro Rm d₀ k₀ dLow
  have selection := exists_selected_seed_inputs_at_manuscript_mach_with_first_ray_margin hs hη hδ bLin b hLin hb
  rcases selection with ⟨Bphys,γ,hB,hγ,select⟩
  refine ⟨Bphys,γ,hB,hγ,?_⟩
  intro ε C Cq hε hC hCq
  have candidates := select hε hC hCq
  rcases candidates with ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,hN,hL,hInit,hState,hCenter,hH,hTime,hFreq,_,entry⟩
  exact ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,hN,hL,hInit,hState,hCenter,hH,hTime,hFreq,entry⟩

/-- Keep the existing selection interface for the two enthalpy bounds. -/
theorem exists_selected_seed_inputs_at_manuscript_mach_with_enthalpy_hessian
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let Rm : ℝ := s+11+s/η
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Cq : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ Cq →
    ∃ (N q : ℕ) (L Dinit Kstate Ccenter Ch : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧ 1506 < Rm*L ∧
      ((q*2+3:ℕ):ℝ) < L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasSelectedSeedNewtonEntryWithCurvature (some Ch) Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ := by
  intro Rm d₀ k₀ dLow
  obtain ⟨Bphys,γ,hB,hγ,pick⟩ :=
    exists_selected_seed_inputs_at_manuscript_mach_with_spatial_radial_envelope
      hs hη (δ := 1) zero_lt_one bLin b hLin hb
  refine ⟨Bphys,γ,hB,hγ,?_⟩
  intro ε C Cq hε hC hCq
  obtain ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,hN,hL,hInit,hState,hCenter,hH,hTime,hFreq,entry⟩ :=
    pick hε hC hCq
  refine ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,hN,hL,hInit,hState,hCenter,hH,hTime,hFreq,entry.mono ?_⟩
  intro μ h
  obtain ⟨e,hx,hTR,hG,hLog,hPay,hErr,hPhase,hState,hInit,hBody⟩ := h
  exact ⟨e,hx,hTR,hG,hLog,hPay,hErr,hPhase,hState,hInit,
    fun k hk seed => ⟨(hBody k hk seed).1,(hBody k hk seed).2.1⟩⟩

/-- The previous selection interface retains the strict frequency margin. -/
theorem exists_selected_seed_inputs_at_manuscript_mach_with_frequency_margin
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let Rm : ℝ := s+11+s/η
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Cq : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ Cq →
    ∃ (N q : ℕ) (L Dinit Kstate Ccenter : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 1506 < Rm*L ∧
      ((q*2+3:ℕ):ℝ) < L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasSelectedSeedNewtonEntry Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ := by
  intro Rm d₀ k₀ dLow
  obtain ⟨Bphys,γ,hB,hγ,select⟩ :=
    exists_selected_seed_inputs_at_manuscript_mach_with_enthalpy_hessian hs hη bLin b hLin hb
  refine ⟨Bphys,γ,hB,hγ,?_⟩
  intro ε C Cq hε hC hCq
  obtain ⟨N,q,L,Dinit,Kstate,Ccenter,Ch,hN,hL,hInit,hState,hCenter,_,hTime,hFreq,entry⟩ :=
    select hε hC hCq
  refine ⟨N,q,L,Dinit,Kstate,Ccenter,hN,hL,hInit,hState,hCenter,hTime,hFreq,entry.mono ?_⟩
  intro μ h
  obtain ⟨e,hx,hTR,hG,hLog,hPay,hErr,hPhase,hState,hInit,hCenter⟩ := h
  exact ⟨e,hx,hTR,hG,hLog,hPay,hErr,hPhase,hState,hInit,fun k hk seed => (hCenter k hk seed).1⟩

/-- Retain the original selection interface for callers that do not use the
profile frequency margin. -/
theorem exists_selected_seed_inputs_at_manuscript_mach
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let Rm : ℝ := s+11+s/η
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Cq : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ Cq →
    ∃ (N q : ℕ) (L Dinit Kstate Ccenter : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 1506 < Rm*L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      HasSelectedSeedNewtonEntry Rm L Dinit Kstate Ccenter s η Cq Bphys γ ε C dLow N bLin b q μ := by
  intro Rm d₀ k₀ dLow
  obtain ⟨Bphys,γ,hB,hγ,chooseProfile⟩ :=
    exists_selected_seed_inputs_at_manuscript_mach_with_frequency_margin hs hη bLin b hLin hb
  refine ⟨Bphys,γ,hB,hγ,?_⟩
  intro ε C Cq hε hC hCq
  obtain ⟨N,q,L,Dinit,Kstate,Ccenter,hN,hL,hInit,hState,hCenter,hTime,_,entry⟩ :=
    chooseProfile hε hC hCq
  exact ⟨N,q,L,Dinit,Kstate,Ccenter,hN,hL,hInit,hState,hCenter,hTime,entry⟩

end ChaplyginBlowup.Seed
