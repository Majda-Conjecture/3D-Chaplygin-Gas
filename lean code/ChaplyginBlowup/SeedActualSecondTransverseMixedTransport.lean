import ChaplyginBlowup.SeedActualSecondTransverseForce
import ChaplyginBlowup.SeedPreparedCancelledTransverseTransport

/-! Integrate the actual transverse equation of the second profile. The same
zero-initial transverse field occurs in the completed profile and in every
spatial and time estimate, including both ends of the physical interval. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_second_transverse_mixed_transport (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C Hn Rn G D Cp Dp Ce R₀ Qe Hc Rc : ℝ, ∃ k q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧ 0 < Hn ∧ 0 < Rn ∧ 0 < G ∧ 0 < D ∧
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
      let Dtr := max R₀ (2*max Dp (8*Y))
      let Rv := Qe*(1+12*Dtr)
      let Rd := max Rc (max Rv Dtr)
      let D₁ := ∑ l : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj l : Space →L[ℝ] ℝ)‖
      let Kt := 1+(2:ℝ)^(b+1)*(‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*Hc+D₁*Hc*(4*((8:ℝ)^(b+1)*Rd)))
      (∀ (t : I) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
        let size := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
        let v := μ^(if i = 0 then 1 else 2 : ℕ)*size
        ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).snd) t i j l) (μ^2*size)) ∧
      ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U : SoundProfile) (J J' : Set Space),
        before 1 = V 1 ∧ before 2 = P₂ ∧ V 2 = (fun e => P₂ e+L e.1+(κ e,0)) ∧
        (∀ x θ, V 3 ((0,x),θ) = U ((0,x),θ)) ∧
        IsCompact J ∧ IsCompact J' ∧ ClosedProfileStepEquations T period 2 W L m before κ U J J' ∧
        ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧
        EqOn F (fun z => -averageOf period (fun θ => profileKnownForce 2 (m z) before (z,θ)+
          (⟪m z,(before 2 (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0)))
          (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ∧
        (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧ EqOn (soundJetLinearizationWithin S W L) F S ∧
        (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
          SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H ∧
          SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H ∧
          ∀ i, 0 < i → i ≤ b+1 → SpatialGevreyL2
            (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ^2) H) ∧
        let f := cancelledTransverseInput S 2 W F L m before
        let Gs (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (f e))
        (∀ (t : I) i, i ≤ b+1 → ∀ j θ,
          let α := List.replicate j ((0,1):SpaceTime × ℝ)
          let d := List.replicate i ((1,0):SpaceTime)
          SpatialGevreyL2 (fun x => orderedDerivativeWithin S d
            (fun z => orderedDerivativeWithin Ω α f (z,θ)) (t,x))
            ((price*((16*Z)^j*(j.factorial:ℝ)^2))*μ^2) (8*Y)) ∧
        (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,(W e.1).fst) =
          Ray.amplitudeRhs (velocityJacobian (fun z => (W z).fst) e.1) (m e.1) (κ e)+Gs e) ∧
        ∀ j θ,
          let α := List.replicate j ((0,1):SpaceTime × ℝ)
          let u (z : SpaceTime) := orderedDerivativeWithin Ω α κ (z,θ)
          let bound := Cp*(price*((16*Z)^j*(j.factorial:ℝ)^2))
          ∀ t : I, SpatialGevreyL2 (fun x => u (t,x)) (Ce*(bound*μ^2*(t:ℝ))) Rv ∧
            ∀ i, 0 < i → i ≤ b+1 → SpatialGevreyL2
              (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) u (t,x))
              (Kt^i*((1+Ce*τ₀)*bound)*μ^2) ((8:ℝ)^i*Rd) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,k,q,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,
    hr,hM,hMt,hC,hn,rn,hG,hD,select⟩ := exists_actualSeed_second_transverse_force b
  obtain ⟨Cp,Dp,hCp,hDp,project⟩ := PreparedFiniteSeedHistory.signed_transverse_projection_mixed (b+1)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨Ce,R₀,Qe,Hc,Rc,hCe,hR₀,hQe,hHc,hRc,energy⟩ := PreparedFiniteSeedHistory.transverse_mixed_time (b+1)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) ht hB hR hP hr hM hMt
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,Cp,Dp,Ce,R₀,Qe,Hc,Rc,k,q,
    ht,lt_min hm zero_lt_one,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,hn,rn,hG,hD,hCp,hDp,hCe,hR₀,
    hQe,hHc,hRc,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  have hu := leμ.trans (min_le_right _ _)
  obtain ⟨w,φ,m,a,P₂,V,K,hist,raw,before,F,L,κ,U,J,J',bef1,bef2,shape,third,cJ,cJ',step,sF,sL,src,
    l0,k0,eq,means,forces⟩ := select X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T I S Ω W H Z Y price Dtr Rv Rd D₁ Kt
  refine ⟨raw,before,F,L,κ,U,J,J',bef1,bef2,shape,third,cJ,cJ',step,sF,sL,src,l0,k0,eq,means,?_⟩
  intro f Gs
  refine ⟨forces,?_⟩
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let v (z : SpaceTime) := (W z).fst
  have hT : 0 < T := div_pos hτ hμ
  have regularity := hist
  obtain ⟨_,pol,_,_,_,_,sW,sφ,sm,_,_,_,geo,_,_,sP,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := regularity
  have norm₀ z (hz : z ∈ S) := (geo z hz).2.1
  have move (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative v m z = -(velocityJacobian v z).adjoint (m z) := by
    have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
    have rate := seedPhaseNormal_closed_material hT sφ sW.fst sm
      (fun y hy => ⟨(geo y hy).1,(geo y hy).2.2⟩) z (os hz)
    rwa [fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) os)] at rate
  have reg (n : ℕ) (hn' : n ∈ Finset.Icc 1 2) : ContDiffOn ℝ ∞ (before n) Ω := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn'
    rcases (show n=1 ∨ n=2 by omega) with rfl | rfl
    · rw [bef1]
      exact (regular 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1
    · exact bef2 ▸ sP
  have parallel (e) (he : e ∈ Ω) : ∃ l : ℝ, (before 2 e).fst = l • m e.1 := by
    rw [bef2]
    exact ⟨_,pol e he⟩
  obtain ⟨sf,_,law,Rt,sRt,_,rep,seen⟩ := ClosedProfileStepEquations.cancelled_transverse_source hT
    (by decide : 1 ≤ 2) step sW sm norm₀ move sF sL reg parallel eq src
  refine ⟨law,?_⟩
  obtain ⟨R',sR',rep',use⟩ := energy hτ leτ hμ hu hist step cJ cJ' k0
  have sub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) Subset.rfl
  have dense : Ω ⊆ closure (O ×ˢ (univ : Set ℝ)) := by
    simp only [Ω,S,O,I,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have same : EqOn R' Rt Ω := Set.EqOn.of_subset_closure (fun _ he => (rep' he).trans (rep he).symm)
    sR'.continuousOn sRt.continuousOn sub dense
  have rhs : EqOn (fun e => -(phaseTransverse (m e.1) (R' e).fst)) Gs Ω :=
    fun e he => (congrArg (fun b : SoundState => -(phaseTransverse (m e.1) b.fst)) (same he)).trans (seen he)
  have x₀ := (zero_lt_two.trans_le hX).le
  have z₀ : 0 ≤ Z := pow_nonneg x₀ _
  have hH : 0 ≤ H := mul_nonneg hC.le (pow_nonneg x₀ _)
  have y₀ := zero_le_one.trans (second_transverse_force_radii hD.le rn.le hH z₀).1
  have rad₀ : 0 ≤ 8*Y := mul_nonneg (by norm_num) y₀
  have p₀ : 0 ≤ price := by dsimp only [price,secondTransverseForceAmplitude]; positivity
  intro j θ α u bound
  let Aθ := price*((16*Z)^j*(j.factorial:ℝ)^2)
  have af : 0 ≤ Aθ := by dsimp only [Aθ]; positivity
  apply use j θ Dtr bound (le_max_left _ _) (mul_nonneg hCp.le af)
  intro t i hi
  have proj := (project hτ hμ hu hist f sf).2 t j θ (mul_nonneg af (sq_nonneg μ)) rad₀
    (fun i hi => forces t i hi j θ) i hi
  have angle_eq : EqOn
      (fun z => orderedDerivativeWithin Ω α (fun e => -(phaseTransverse (m e.1) (R' e).fst)) (z,θ))
      (fun z => orderedDerivativeWithin Ω α Gs (z,θ)) S :=
    fun z hz => orderedDerivativeWithin_congr_eqOn rhs α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  let d := List.replicate i ((1,0):SpaceTime)
  have time_eq (x : Space) := orderedDerivativeWithin_congr_eqOn angle_eq d
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  change SpatialGevreyL2 (fun x => orderedDerivativeWithin S d
    (fun z => orderedDerivativeWithin Ω α (fun e => -(phaseTransverse (m e.1) (R' e).fst)) (z,θ)) (t,x))
    ((Cp*Aθ)*μ^2) Dtr
  simp_rw [time_eq]
  exact spatialGevreyL2_mono (mul_nonneg hCp.le (mul_nonneg af (sq_nonneg μ)))
    (by positivity : 0 ≤ 2*max Dp (8*Y)) (mul_assoc Cp Aθ (μ^2)).symm.le (le_max_right _ _) proj

end ChaplyginBlowup.Seed
