import ChaplyginBlowup.SeedActualSecondRawVelocityMixed
import ChaplyginBlowup.SeedSecondRawVelocityAngularCost
import ChaplyginBlowup.SeedPreparedLongitudinalVelocityRemainder
import ChaplyginBlowup.SeedPreparedLongitudinalAllTime
import ChaplyginBlowup.SeedTransverseMixedUniformSlice
import ChaplyginBlowup.SeedPhysicalIncomingSoundFromSlices
import ChaplyginBlowup.SeedMixedInitialSlice
import ChaplyginBlowup.SeedPreparedSecondSoundIdentity

/-! The second step of the actual construction. Apply its transverse
solution to the velocity Jacobian before taking the longitudinal
projection. The normalized primitive of this remainder gives the sound
of the incoming third profile on the same closed time interval. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle
local notation "Op" => (Space →L[ℝ] Space)

set_option maxHeartbeats 5500000 in
theorem exists_actualSeed_third_incoming_sound_mixed (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt : ℝ, ∃ u q qκ qL : ℕ,
    0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧
    0 ≤ B ∧ 0 < R ∧ 1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 < N →
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∃ (before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
      (U Rt Rl : SoundProfile) (J J' : Set Space),
    before 1 = V 1 ∧ before 2 = P₂ ∧ V 2 = (fun e => P₂ e+L e.1+(κ e,0)) ∧
    (∀ x θ, V 3 ((0,x),θ) = U ((0,x),θ)) ∧
    ClosedProfileStepEquations T period 2 W L m before κ U J J' ∧
    (∀ e ∈ (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ),
      let Aₛ (y : SpaceTime × ℝ) := L y.1+before 2 y
      Rt e = profileLinearized W Aₛ e+profileKnownForce 2 (m e.1) before e+
        (⟪m e.1,(Aₛ e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) ∧
    (∀ e ∈ Ω, (Rl e).fst = phaseLongitudinal (m e.1) (Rt e).fst+
      (2:ℝ) • phaseLongitudinal (m e.1) (velocityJacobian (fun z => (W z).fst) e.1 (κ e))) ∧
    (∀ e ∈ Ω, U e = -phaseAcousticInverse (W e.1).snd (m e.1)
      (normalizedPrimitive period (fun β => Rl (e.1,β)) e.2)) ∧
    ContDiffOn ℝ ∞ Rl Ω ∧ IsCompact J' ∧
    (∀ z ∈ S, Function.Periodic (fun θ => Rl (z,θ)) period ∧ averageOf period (fun θ => Rl (z,θ)) = 0) ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ J', ∀ θ, Rl ((t,x),θ) = 0) ∧
    (∀ θ, EqOn (fun z => (Rt (z,θ)).snd) (fun z => (soundJetLinearizationWithin S W (fun y => P₂ (y,θ)) z).snd) S) ∧
    (∀ e ∈ Ω, (Rl e).snd = (Rt e).snd+(fderiv ℝ (fun x => (W (e.1.1,x)).snd) e.1.2 (κ e)-
      (W e.1).snd*∑ h : Fin 3, (velocityJacobian (fun z => κ (z,e.2)) e.1 (axis h)) h)) ∧
    (∀ x θ, κ ((0,x),θ) = 0) ∧ ContDiffOn ℝ ∞ L S ∧
    (∀ (t : Icc (0:ℝ) T), let h := X^qL
      SpatialGevreySup (fun x => (L (t,x)).snd) (h*μ^2) h ∧
      SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (h*μ^2) h ∧
      ∀ i, i ≤ b+1 → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x))
        (h*μ^(if i=0 then 1 else 2 : ℕ)) h) ∧
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
      let size (n : ℕ) := X^(n*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let gain := μ^(if i=0 then 1 else 2 : ℕ)
      ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t i j l) (gain*size q) ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).fst) t i j l) (gain*size q) ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).snd) t i j l) (μ^2*size q) ∧
      ProfileMixedBounds (profileMixedJet T κ t i j l) (gain*size qκ)) ∧
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
      let cost := μ^2*(X^(u*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)
      ProfileMixedBounds (profileMixedJet T (fun e => (Rl e).fst) t i j l) cost ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) cost) ∧
    ∀ j (l : List (Fin 3)), ProfileMixedBounds (profileMixedJet T (fun e => (V 3 e).snd) 0 0 j l)
      (μ^2*(X^(u*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,Hv,Rv,Cp,Dp,Ce,R₀,Qe,Hc,Rc,k,q,
    ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,hn,rn,hG,hD,hv,rv,hCp,hDp,hCe,hR₀,hQe,hHc,hRc,choose⟩ :=
    exists_actualSeed_second_raw_velocity_mixed b
  obtain ⟨Cl,Dl,Hj,Rj,hCl,hDl,hj,rj,project⟩ := PreparedFiniteSeedHistory.longitudinal_velocity_remainder_mixed
    b (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨Hm,Rm,hc,rm,mult⟩ := PreparedFiniteSeedHistory.longitudinal_multiplier_time_grades
    b (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  let H (x : ℝ) := C*x^k
  let Z (x : ℝ) := x^q
  let Y (x : ℝ) := secondTransverseDataScale D Rn (H x) (Z x)
  let price (x : ℝ) := secondTransverseForceAmplitude (b+1) G (H x) Hn (Y x) (Z x)
  let rad (x : ℝ) := max (4*Rv) (max (4*Z x) (Y x))
  let cap := max Hv (12*Rv*Hv)
  let L₁ := ∑ l : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj l : Space →L[ℝ] ℝ)‖
  let ev := ‖ContinuousLinearMap.id ℝ Op‖
  let ad := ‖(adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap‖
  let Dtr (x : ℝ) := max R₀ (2*max Dp (8*Y x))
  let Rtr (x : ℝ) := Qe*(1+12*Dtr x)
  let Rd (x : ℝ) := max Rc (max (Rtr x) (Dtr x))
  let Kt (x : ℝ) := 1+(2:ℝ)^(b+1)*(ev*Hc+L₁*Hc*(4*((8:ℝ)^(b+1)*Rd x)))
  let Ar (x : ℝ) := price x+(Z x+(2:ℝ)^b*L₁*cap*(4*rad x*Z x))+(2:ℝ)^b*ev*ad*cap*Z x
  let Ak (x : ℝ) := (1+(Kt x)^(b+1))*(1+Ce*τ₀)*Cp*price x
  let Rf (x : ℝ) := max (8*rad x) ((8:ℝ)^(b+1)*Rd x)
  let Al (x : ℝ) := Cl*(Ar x+2*((2:ℝ)^b*ev*Hj*Ak x))
  let Rl₀ (x : ℝ) := 2*max Dl (2*max Rj (Rf x))
  let Ang (x : ℝ) := 16*Z x
  have pH : HasSeedScalePowerBound H := (HasSeedScalePowerBound.const C).mul (HasSeedScalePowerBound.coordinate.pow k)
  have pZ : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow q
  have pY : HasSeedScalePowerBound Y := ((HasSeedScalePowerBound.const (1+D+Rn)).add pH).add
    ((HasSeedScalePowerBound.const 4).mul pZ)
  have pp : HasSeedScalePowerBound price := by
    dsimp only [price,secondTransverseForceAmplitude]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  have prad : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const (4*Rv)).max
    (((HasSeedScalePowerBound.const 4).mul pZ).max pY)
  have pD : HasSeedScalePowerBound Dtr := (HasSeedScalePowerBound.const R₀).max
    ((HasSeedScalePowerBound.const 2).mul ((HasSeedScalePowerBound.const Dp).max ((HasSeedScalePowerBound.const 8).mul pY)))
  have pt : HasSeedScalePowerBound Rtr := (HasSeedScalePowerBound.const Qe).mul
    ((HasSeedScalePowerBound.const 1).add ((HasSeedScalePowerBound.const 12).mul pD))
  have pd : HasSeedScalePowerBound Rd := (HasSeedScalePowerBound.const Rc).max (pt.max pD)
  have pk : HasSeedScalePowerBound Kt := by
    dsimp only [Kt]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  have pr : HasSeedScalePowerBound Ar := by
    dsimp only [Ar]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  have pak : HasSeedScalePowerBound Ak := ((((HasSeedScalePowerBound.const 1).add (pk.pow (b+1))).mul
    (HasSeedScalePowerBound.const (1+Ce*τ₀))).mul (HasSeedScalePowerBound.const Cp)).mul pp
  have prf : HasSeedScalePowerBound Rf := ((HasSeedScalePowerBound.const 8).mul prad).max
    ((HasSeedScalePowerBound.const ((8:ℝ)^(b+1))).mul pd)
  have pal : HasSeedScalePowerBound Al := by
    dsimp only [Al]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  have pl : HasSeedScalePowerBound Rl₀ := (HasSeedScalePowerBound.const 2).mul
    ((HasSeedScalePowerBound.const Dl).max ((HasSeedScalePowerBound.const 2).mul ((HasSeedScalePowerBound.const Rj).max prf)))
  have pang : HasSeedScalePowerBound Ang := (HasSeedScalePowerBound.const 16).mul pZ
  obtain ⟨u,budget⟩ := physical_mixed_incoming_sound_of_velocity_slices b pal pang pl hc.le rm.le
  obtain ⟨qκ,kbudget⟩ := polynomial_mixed_bound_of_physical_slices (F := Space) pak pang prf
  obtain ⟨qL,meanCost⟩ := pH
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,u,q,qκ,qL,ht,lt_min hm zero_lt_one,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  have hu := leμ.trans (min_le_right _ _)
  obtain ⟨w,φ,m,a,P₂,V,K,hist,inputs,before,F,L,κ,U,Rt,Rl,J,J',one,two,shape,third,step,_,cJ',sRt,sRl,
    sL,sF,src,_,kzero,mean,meanGrades,rawT,primitive,per,off,components,kappa,rawGrade⟩ :=
    choose X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T S Ω W
  have formula (e) (he : e ∈ Ω) := (components e he).1
  have scalar := hist.second_raw_sound_of_its_step hτ hμ (by omega) before L F Rt one two sL sF.continuousOn
    sRt.continuousOn mean src (fun e he => rawT e he)
  refine ⟨before,L,κ,U,Rt,Rl,J,J',one,two,shape,third,step,rawT,formula,primitive,sRl,cJ',per,off,
    scalar,fun e he => (components e he).2,kzero,sL,?_,?_⟩
  · intro t h
    have base₀ : 0 ≤ H X := mul_nonneg hC.le (pow_nonneg (zero_lt_two.trans_le hX).le _)
    have capL : H X ≤ h := (le_abs_self _).trans (meanCost X hX)
    have scale := mul_le_mul_of_nonneg_right capL (sq_nonneg μ)
    obtain ⟨full,grad,point,time⟩ := meanGrades t
    refine ⟨spatialGevreySup_mono (mul_nonneg base₀ (sq_nonneg μ)) base₀ scale capL point,
      spatialGevreyL2_mono (mul_nonneg base₀ (sq_nonneg μ)) base₀ scale capL grad,?_⟩
    intro i hi
    by_cases iz : i = 0
    · subst i
      simpa only [soundSlabTimeJet_zero,Function.comp_apply,if_pos rfl,ite_true,pow_one] using
        spatialGevreyL2_mono (mul_nonneg base₀ hμ.le) base₀ (mul_le_mul_of_nonneg_right capL hμ.le) capL full
    · rw [if_neg iz]
      exact spatialGevreyL2_mono (mul_nonneg base₀ (sq_nonneg μ)) base₀ scale capL (time i (Nat.pos_of_ne_zero iz) hi)
  have hT : 0 < T := div_pos hτ hμ
  have hX₀ := (zero_lt_two.trans_le hX).le
  have z₁ : 1 ≤ Z X := one_le_pow₀ (one_le_two.trans hX)
  have z₀ := zero_le_one.trans z₁
  have h₀ : 0 ≤ H X := mul_nonneg hC.le (pow_nonneg hX₀ _)
  have y₀ := zero_le_one.trans (second_transverse_force_radii hD.le rn.le h₀ z₀).1
  have price₀ : 0 ≤ price X := by dsimp only [price,secondTransverseForceAmplitude]; positivity
  have rad₀ : 0 ≤ rad X := (mul_nonneg (by norm_num) rv.le).trans (le_max_left _ _)
  have cap₀ : 0 ≤ cap := hv.le.trans (le_max_left _ _)
  have L₀ : 0 ≤ L₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ev₀ : 0 ≤ ev := norm_nonneg (ContinuousLinearMap.id ℝ Op)
  have ad₀ : 0 ≤ ad := norm_nonneg (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have dtr₀ : 0 ≤ Dtr X := hR₀.le.trans (le_max_left _ _)
  have rtr₀ : 0 ≤ Rtr X := by dsimp only [Rtr]; positivity
  have vr : Rtr X ≤ Rd X := (le_max_left _ _).trans (le_max_right _ _)
  have rd₀ := rtr₀.trans vr
  have k₁ : 1 ≤ Kt X := by
    dsimp only [Kt]
    apply le_add_of_nonneg_right
    positivity
  have k₀ := zero_le_one.trans k₁
  have ar₀ : 0 ≤ Ar X := by dsimp only [Ar]; positivity
  have ak₀ : 0 ≤ Ak X := by dsimp only [Ak]; positivity
  have rf₀ : 0 ≤ Rf X := (mul_nonneg (by norm_num) rad₀).trans (le_max_left _ _)
  have al₀ : 0 ≤ Al X := by dsimp only [Al]; positivity
  have rl₀ : 0 ≤ Rl₀ X := mul_nonneg (by norm_num) (hDl.le.trans (le_max_left _ _))
  have ang₁ : 1 ≤ Ang X := z₁.trans (le_mul_of_one_le_left z₀ (by norm_num))
  have geo := project hτ hμ hu hist κ Rt Rl step.1 sRt formula
  have bg := mult hτ hμ hu hist
  have transverse (t : Icc (0:ℝ) T) (n : ℕ) (hn : n ≤ b+1) (j : ℕ) (θ : ℝ) :
      let weight := (Ang X)^j*(j.factorial:ℝ)^2
      let gain := μ^(if n=0 then 1 else 2 : ℕ)
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate n ((1,0):SpaceTime))
        (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) κ (z,θ)) (t,x))
        ((Ak X*weight)*gain) (Rf X) := by
    intro weight gain
    have hw : 0 ≤ weight := mul_nonneg (pow_nonneg (zero_le_one.trans ang₁) _) (sq_nonneg _)
    obtain ⟨val,time⟩ := kappa j θ t
    have gk := transverse_mixed_uniform_slice hμ leτ ht.le hCe.le hCp.le price₀ hw rtr₀ vr k₁
      (b+1) n hn t (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) κ (z,θ)) val time
    exact spatialGevreyL2_mono (mul_nonneg (pow_nonneg hμ.le _) (mul_nonneg ak₀ hw)) (by positivity)
      (mul_comm gain (Ak X*weight)).le (le_max_right _ _) gk
  refine ⟨?_,?_⟩
  · intro t i hi j l size gain
    exact ⟨(inputs t i hi j l).1,(inputs t i hi j l).2.1,(inputs t i hi j l).2.2,kbudget X hX ak₀ (zero_le_one.trans ang₁) rf₀
      hT (pow_nonneg hμ.le _) t i j κ step.1 (transverse t i hi j) l⟩
  suffices bounds : ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
      let cost := μ^2*(X^(u*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)
      ProfileMixedBounds (profileMixedJet T (fun e => (Rl e).fst) t i j l) cost ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) cost by
    refine ⟨bounds,?_⟩
    intro j l
    let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
    have smoothU := (longitudinal_inverse_primitive_on_slab period_pos.le hT (fun z => (W z).snd)
      m U Rl bg.2.1 sRl primitive).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := hist
    have thirdReg := (reg 3 (Finset.mem_Icc.mpr ⟨by decide,by omega⟩)).1
    have eq := profileMixedJet_of_equal_time_slice hT t₀ thirdReg.snd smoothU.snd
      (fun x θ => congrArg Prod.snd (third x θ)) j l
    exact eq.symm ▸ (bounds t₀ 0 (Nat.zero_le _) j l).2
  apply budget X hX al₀ ang₁ rl₀ hT (fun z => (W z).snd) m Rl U cJ' bg.2.1 sRl
    (fun y hy hx θ => off y.1 hy.1 y.2 hx θ) per primitive
  · intro t i hi
    have gain : μ^(if i=0 then 0 else 1 : ℕ) ≤ 1 := pow_le_one₀ hμ.le hu
    exact spatialGevreySup_mono (by positivity) rm.le (mul_le_of_le_one_right hc.le gain) le_rfl ((bg.2.2 t i hi).2)
  · intro t i hi j θ
    let weight := (Ang X)^j*(j.factorial:ℝ)^2
    have hw : 0 ≤ weight := mul_nonneg (pow_nonneg (zero_le_one.trans ang₁) _) (sq_nonneg _)
    have bound := geo t j θ (mul_nonneg ar₀ hw) (mul_nonneg ak₀ hw) rf₀ (fun n hn => by
        have cost := second_raw_velocity_angular_cost (price := price X) (r := rad X) z₀ rad₀
          L₀ cap₀ ev₀ ad₀ hn j
        exact spatialGevreyL2_mono (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right cost (sq_nonneg μ)) (le_max_left _ _) (rawGrade t n hn j θ))
      (fun n hn => by
        have gain : μ^(if n=0 then 1 else 2 : ℕ) ≤ μ := by
          split
          · simp
          · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
        exact spatialGevreyL2_mono (mul_nonneg (mul_nonneg ak₀ hw) (pow_nonneg hμ.le _)) rf₀
          (mul_le_mul_of_nonneg_left gain (mul_nonneg ak₀ hw)) le_rfl (transverse t n (by omega) j θ)) i hi
    convert bound using 1
    dsimp only [Al,weight]
    ring

end ChaplyginBlowup.Seed
