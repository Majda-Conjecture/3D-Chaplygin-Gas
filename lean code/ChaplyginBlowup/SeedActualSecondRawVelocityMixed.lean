import ChaplyginBlowup.SeedRawVelocityMixedGrade
import ChaplyginBlowup.SeedActualSecondTransverseMixedTransport
import ChaplyginBlowup.SeedLongitudinalRemainderComponents
import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup

/-! The force used for the second transverse transport restores the full
velocity component of the raw remainder of that same step. Its longitudinal
primitive is the incoming third profile. The estimates below keep the
frequency scale independent of the Mach number. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Angle
local notation "Op" => (Space →L[ℝ] Space)

set_option maxHeartbeats 3500000 in
theorem exists_actualSeed_second_raw_velocity_mixed (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C Hn Rn G D Hv Rv Cp Dp Ce R₀ Qe Hc Rc : ℝ, ∃ k q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧ 0 < Hn ∧ 0 < Rn ∧ 0 < G ∧ 0 < D ∧ 0 < Hv ∧ 0 < Rv ∧
      0 < Cp ∧ 0 < Dp ∧ 0 < Ce ∧ 0 < R₀ ∧ 0 < Qe ∧ 0 < Hc ∧ 0 < Rc ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 < N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let H := C*X^k
      let Z := X^q
      let Y := secondTransverseDataScale D Rn H Z
      let price := secondTransverseForceAmplitude (b+1) G H Hn Y Z
      let rad := max (4*Rv) (max (4*Z) Y)
      let cap := max Hv (12*Rv*Hv)
      let L₁ := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
      let ad : Op →L[ℝ] Op := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
      let Dtr := max R₀ (2*max Dp (8*Y))
      let Rtr := Qe*(1+12*Dtr)
      let Rd := max Rc (max Rtr Dtr)
      let Kt := 1+(2:ℝ)^(b+1)*(‖ContinuousLinearMap.id ℝ Op‖*Hc+L₁*Hc*(4*((8:ℝ)^(b+1)*Rd)))
      (∀ (t : I) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
        let size := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
        let v := μ^(if i=0 then 1 else 2 : ℕ)*size
        ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).snd) t i j l) (μ^2*size)) ∧
      ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U Rt Rl : SoundProfile) (J J' : Set Space), before 1 = V 1 ∧ before 2 = P₂ ∧
        V 2 = (fun e => P₂ e+L e.1+(κ e,0)) ∧ (∀ x θ, V 3 ((0,x),θ) = U ((0,x),θ)) ∧
        ClosedProfileStepEquations T period 2 W L m before κ U J J' ∧
        IsCompact J ∧ IsCompact J' ∧ ContDiffOn ℝ ∞ Rt Ω ∧ ContDiffOn ℝ ∞ Rl Ω ∧ ContDiffOn ℝ ∞ L S ∧ ContDiffOn ℝ ∞ F S ∧
        EqOn F (fun z => -averageOf period (fun θ => profileKnownForce 2 (m z) before (z,θ)+
          (⟪m z,(before 2 (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0)))
          (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ∧
        (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧ EqOn (soundJetLinearizationWithin S W L) F S ∧
        (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
          SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H ∧
          SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H ∧
          ∀ i, 0 < i → i ≤ b+1 → SpatialGevreyL2
            (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ^2) H) ∧
        (∀ e ∈ (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ),
          let Aₛ (y : SpaceTime × ℝ) := L y.1+before 2 y
          Rt e = profileLinearized W Aₛ e+profileKnownForce 2 (m e.1) before e+
            (⟪m e.1,(Aₛ e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) ∧
        (∀ e ∈ Ω, U e = -phaseAcousticInverse (W e.1).snd (m e.1)
          (normalizedPrimitive period (fun θ => Rl (e.1,θ)) e.2)) ∧
        (∀ z ∈ S, Function.Periodic (fun θ => Rl (z,θ)) period ∧ averageOf period (fun θ => Rl (z,θ)) = 0) ∧
        (∀ t ∈ I, ∀ x ∉ J', ∀ θ, Rl ((t,x),θ) = 0) ∧
        (∀ e ∈ Ω, (Rl e).fst = phaseLongitudinal (m e.1) (Rt e).fst+
          (2:ℝ) • phaseLongitudinal (m e.1) (velocityJacobian (fun z => (W z).fst) e.1 (κ e)) ∧
          (Rl e).snd = (Rt e).snd+(fderiv ℝ (fun x => (W (e.1.1,x)).snd) e.1.2 (κ e)-
            (W e.1).snd*∑ k : Fin 3, (velocityJacobian (fun z => κ (z,e.2)) e.1 (axis k)) k)) ∧
        (∀ j θ, let α := List.replicate j ((0,1):SpaceTime × ℝ)
          let qκ (z : SpaceTime) := orderedDerivativeWithin Ω α κ (z,θ)
          let bound := Cp*(price*((16*Z)^j*(j.factorial:ℝ)^2))
          ∀ t : I, SpatialGevreyL2 (fun x => qκ (t,x)) (Ce*(bound*μ^2*(t:ℝ))) Rtr ∧
            ∀ i, 0 < i → i ≤ b+1 → SpatialGevreyL2
              (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) qκ (t,x))
              (Kt^i*((1+Ce*τ₀)*bound)*μ^2) ((8:ℝ)^i*Rd)) ∧
        ∀ (t : I) i, i ≤ b → ∀ j θ,
          let weight := (16*Z)^j*(j.factorial:ℝ)^2
          let angular := Z*(4*Z)^j*(j.factorial:ℝ)^2
          let p := price*weight+(angular+(2:ℝ)^i*L₁*cap*(4*rad*angular))+
            (2:ℝ)^i*‖ContinuousLinearMap.id ℝ Op‖*‖ad‖*cap*angular
          SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
            (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ))
              (fun e => (Rt e).fst) (z,θ)) (t,x)) (p*μ^2) (8*rad) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,Cp,Dp,Ce,R₀,Qe,Hc,Rc,k,q,
    ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,hn,rn,hG,hD,hCp,hDp,hCe,hR₀,hQe,hHc,hRc,choose⟩ :=
    exists_actualSeed_second_transverse_mixed_transport b
  obtain ⟨Hv,Rv,hv,rv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,Hv,Rv,Cp,Dp,Ce,R₀,Qe,Hc,Rc,k,q,
    ht,lt_min hm zero_lt_one,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,hn,rn,hG,hD,hv,rv,hCp,hDp,
    hCe,hR₀,hQe,hHc,hRc,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  have hu := leμ.trans (min_le_right _ _)
  obtain ⟨w,φ,m,a,P₂,V,K,hist,raw,before,F,L,κ,U,J,J',one,two,shape,third,cJ,cJ',step,sF,sL,src,l0,k0,mean,means,
    force,_,kappa⟩ :=
    choose X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T I S Ω W H Z Y price rad cap L₁ ad Dtr Rtr Rd Kt
  refine ⟨raw,?_⟩
  have hT : 0 < T := div_pos hτ hμ
  have vx := velocity hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,sw,_,sm,_,_,_,_,_,_,sP,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := hist
  have s1 : ContDiffOn ℝ ∞ (before 1) Ω := one ▸ (regular 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have s2 : ContDiffOn ℝ ∞ (before 2) Ω := two ▸ sP
  have reg (j : ℕ) (hj : j ∈ Finset.Icc 1 2) : ContDiffOn ℝ ∞ (before j) Ω := by
    rcases Finset.mem_Icc.mp hj with ⟨l,u⟩
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · exact s1
    · exact s2
  obtain ⟨Rt,Rl,sRt,sRl,rawT,primitive,per,off,components⟩ :=
    ClosedProfileStepEquations.longitudinal_remainder_components (T := T) (p := period) (n := 2)
      (Z := W) (M := L) (m := m) (V := before) (κ := κ) (P := U)
      (K := J) (K' := J') step hT sw sL s2
  have eq := raw_velocity_from_cancelled_input hT (by decide : 1 ≤ 2) sw sL sF sm reg sRt mean rawT
  refine ⟨before,F,L,κ,U,Rt,Rl,J,J',one,two,shape,third,step,cJ,cJ',sRt,sRl,sL,sF,src,l0,k0,mean,means,
    fun e he => rawT he,primitive,per,off,components,kappa,?_⟩
  intro t i hi j θ weight angular p
  have x₀ := (zero_lt_two.trans_le hX).le
  have z₀ : 0 ≤ Z := pow_nonneg x₀ _
  have hH : 0 ≤ H := mul_nonneg hC.le (pow_nonneg x₀ _)
  have hY := zero_le_one.trans (second_transverse_force_radii hD.le rn.le hH z₀).1
  have price₀ : 0 ≤ price := by dsimp only [price,secondTransverseForceAmplitude]; positivity
  have hr₁ : 4*Rv ≤ rad := le_max_left _ _
  have hr₂ : 4*Z ≤ rad := (le_max_left _ _).trans (le_max_right _ _)
  have hr₃ : Y ≤ rad := (le_max_right _ _).trans (le_max_right _ _)
  have r₀ := hY.trans hr₃
  have ca : 0 ≤ cap := hv.le.trans (le_max_left _ _)
  have ang₀ : 0 ≤ angular := by dsimp only [angular]; positivity
  have weak (k : ℕ) : μ^(if k=0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · simp only [pow_one,le_rfl]
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let u (z : SpaceTime) := orderedDerivativeWithin Ω α (fun e => (before 2 e).fst) (z,θ)
  let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
  have inp (k : ℕ) (hk : k ≤ b+1) : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) u (t,x))
      (angular*μ^(if k=0 then 1 else 2 : ℕ)) (4*Z) := by
    have g := (fixed_angle_profile_rates hT x₀ (pow_nonneg hμ.le (if k=0 then 1 else 2 : ℕ)) t k j q sP.fst
      (fun l => (raw t k hk j l).2.1) θ).1
    change SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z =>
      orderedDerivativeWithin Ω α (fun e => (before 2 e).fst) (z,θ)) (t,x)) _ _
    rw [two,show angular*μ^(if k=0 then 1 else 2 : ℕ) =
      μ^(if k=0 then 1 else 2 : ℕ)*Z*(4*Z)^j*(j.factorial:ℝ)^2 by dsimp only [angular]; ring]
    exact g
  have next := inp (i+1) (by omega)
  simp only [Nat.add_one_ne_zero,if_false] at next
  have gF := force t i (by omega) j θ
  apply raw_velocity_mixed_from_cancelled hT r₀ ca ang₀ hμ.le t i j θ (fun z => (W z).fst) (before 2) Rt
    (cancelledTransverseInput S 2 W F L m before) sw.fst s2 sRt eq
  · intro k hk
    have kb := hk.trans hi
    have vk := spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_left (weak k) hv.le) le_rfl (vx t k kb)
    have jk := spatialJacobian_time_sup_grade hT (mul_nonneg hv.le hμ.le) rv.le k t
      (fun z => (W z).fst) sw.fst vk
    exact ⟨spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
      ((by linarith only [rv] : Rv ≤ 4*Rv).trans hr₁) vk,
      spatialGevreySup_mono (by positivity) (by positivity) ((mul_assoc _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le)) hr₁ jk,
      spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (weak k) ang₀)
        hr₂ (inp k (by omega))⟩
  · exact spatialGevreyL2_mono (by positivity) (by positivity) le_rfl hr₂ next
  · exact spatialGevreyL2_mono (by dsimp only [weight]; positivity) (by positivity)
      le_rfl (by linarith only [hr₃] : 8*Y ≤ 8*rad) gF

end ChaplyginBlowup.Seed
