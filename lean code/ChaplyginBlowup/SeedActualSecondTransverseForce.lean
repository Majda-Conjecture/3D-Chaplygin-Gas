import ChaplyginBlowup.SeedActualSecondTransverseMeanFields
import ChaplyginBlowup.SeedSecondTransverseIntegrandFromProfiles
import ChaplyginBlowup.SeedSecondTransverseForceSum
import ChaplyginBlowup.SeedSecondTransverseForceBudget

/-! The entire cancelled transverse source of the actual second layer.
The choice of histories is made once, prior to reading the components.
Neither a bound for the unprojected transport remainder nor a bound for
the solution of this transverse equation is required. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_second_transverse_force (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C Hn Rn G D : ℝ, ∃ k q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧ 0 < Hn ∧ 0 < Rn ∧ 0 < G ∧ 0 < D ∧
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
        ∀ (t : I) i, i ≤ b+1 → ∀ j θ,
          let α := List.replicate j ((0,1):SpaceTime × ℝ)
          let d := List.replicate i ((1,0):SpaceTime)
          SpatialGevreyL2 (fun x => orderedDerivativeWithin S d
            (fun z => orderedDerivativeWithin Ω α f (z,θ)) (t,x)) ((price*((16*Z)^j*(j.factorial:ℝ)^2))*μ^2) (8*Y) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,k,q,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,
    hr,hM,hMt,hC,hn,rn,hG,hD,select⟩ := exists_actualSeed_second_transverse_mean_fields b
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,k,q,ht,lt_min hm zero_lt_one,hs,
    hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,hn,rn,hG,hD,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  have hu := leμ.trans (min_le_right _ _)
  obtain ⟨w,φ,m,a,P₂,V,K,hist,raw,normal,before,F,L,κ,U,J,J',bef1,bef2,shape,third,cJ,cJ',step,sF,sL,src,
    l0,k0,eq,means,parts⟩ := select X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T I S Ω W H Z Y price
  refine ⟨raw,before,F,L,κ,U,J,J',bef1,bef2,shape,third,cJ,cJ',step,sF,sL,src,l0,k0,eq,means,?_⟩
  intro f t i hi j θ α d
  obtain ⟨_,_,_,_,_,_,sW,_,sm,_,_,_,_,_,_,sP,_,_,one,_,_,_,_,_,_,_,regular,_⟩ := hist
  have s1 : ContDiffOn ℝ ∞ (before 1) Ω := bef1 ▸ (regular 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have s2 : ContDiffOn ℝ ∞ (before 2) Ω := bef2 ▸ sP
  have silent (e : SpaceTime × ℝ) (_he : e ∈ Ω) : (before 1 e).snd = 0 := by rw [bef1,one]
  have hT : 0 < T := div_pos hτ hμ
  have x₀ := (zero_lt_two.trans_le hX).le
  have z₀ : 0 ≤ Z := pow_nonneg x₀ _
  have hH : 0 ≤ H := mul_nonneg hC.le (pow_nonneg x₀ _)
  let I' := innerSL ℝ (E := Space)
  let P' := (lsmul ℝ ℝ (E := Space)).flip
  let E := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
  let π := WithLp.sndL 2 ℝ ℝ Space
  let t₂ := (2:ℝ)^i
  let cost (l : ℕ) := Z*(4*Z)^l*(l.factorial:ℝ)^2
  let weight := (16*Z)^j*(j.factorial:ℝ)^2
  let Rg := max D (4*Z)
  let Rv := max Rn (4*Z)
  let Rf := max (max Rn H) (4*Z)
  let Bv := (1+16*Z)*Z
  let cg := G*(1+Rg)*cost j
  let cs := 3*(t₂*‖E‖*(12*Rv*Bv)*Z)*weight
  let ci := 3*(t₂*‖P'‖*Bv*(t₂*(‖I'‖*Hn*Z)))*weight
  let cf := if j=0 then (1+‖π‖)*H else 0
  let cm := t₂*(‖P'‖*cost (j+1)*(t₂*(‖I'‖*Hn*(‖π‖*H))))
  have hrg : 0 ≤ Rg := hD.le.trans (le_max_left _ _)
  have hrv : 0 ≤ Rv := rn.le.trans (le_max_left _ _)
  have hrf : 0 ≤ Rf := (rn.le.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hBv : 0 ≤ Bv := by dsimp only [Bv]; positivity
  have w₀ : 0 ≤ weight := by dsimp only [weight]; positivity
  have c₀ (n) : 0 ≤ cost n := by dsimp only [cost]; positivity
  have ht₂ : 0 ≤ t₂ := pow_nonneg (by norm_num) _
  have hg₀ : 0 ≤ cg := by dsimp only [cg]; positivity
  have hs₀ : 0 ≤ cs := by dsimp only [cs]; positivity
  have hi₀ : 0 ≤ ci := by dsimp only [ci]; positivity
  have hm₀ : 0 ≤ cm := by dsimp only [cm]; positivity
  have hf₀ : 0 ≤ cf := by dsimp only [cf]; split <;> positivity
  have rad := second_transverse_force_radii hD.le rn.le hH z₀
  obtain ⟨gg,fg,mg⟩ := parts t i hi j θ
  have adv := second_integrand_velocity_from_physical_rates hT x₀ hμ.le hu hn.le rn.le i j q t θ m before sm s1 s2 silent
    (fun k hk => by
      have cap : Hn*μ^(if k=0 then 0 else 1 : ℕ) ≤ Hn := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_one₀ hμ.le hu (n := if k=0 then 0 else 1)) hn.le
      exact spatialGevreySup_mono (mul_nonneg hn.le (pow_nonneg hμ.le _)) rn.le cap le_rfl (normal t k (hk.trans hi)))
    (fun k hk n l => by
      rw [bef1,bef2]
      exact ⟨(raw t k (hk.trans hi) n l).1,(raw t k (hk.trans hi) n l).2.1⟩)
  have fbound : (if j=0 then ((1+‖π‖)*H)*μ^2 else 0) = cf*μ^2 := by by_cases h : j=0 <;> simp [cf,h]
  rw [fbound] at fg
  have joint := cancelled_source_second_mixed_sum hT i j t θ W L F m before sW sL sF sm s1 s2
    (by
      rw [bef2]
      exact spatialGevreyL2_mono (mul_nonneg hg₀ (sq_nonneg μ)) (by positivity) le_rfl rad.2.1 gg)
    (spatialGevreyL2_mono (mul_nonneg (add_nonneg hs₀ hi₀) (sq_nonneg μ)) (by positivity) le_rfl rad.2.2.2.2 adv)
    (spatialGevreyL2_mono (mul_nonneg hf₀ (sq_nonneg μ)) hH le_rfl rad.2.2.1 fg)
    (spatialGevreyL2_mono (mul_nonneg hm₀ (sq_nonneg μ)) (by positivity) le_rfl rad.2.2.2.1 mg)
  have cap : cg+((cs+ci)+cf+cm) ≤ price*weight := second_transverse_force_budget hD.le rn.le hH hG.le hn.le z₀ (b+1) i j hi
  have paid := mul_le_mul_of_nonneg_right cap (sq_nonneg μ)
  rw [add_mul (cg) _,add_mul ((cs+ci)+cf) _,add_mul (cs+ci) cf] at paid
  exact spatialGevreyL2_mono (by positivity) (mul_nonneg (by norm_num) (zero_le_one.trans rad.1)) paid le_rfl joint

end ChaplyginBlowup.Seed
