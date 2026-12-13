import ChaplyginBlowup.SeedActualThirdIncomingSoundMixed
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates
import ChaplyginBlowup.SeedPhysicalIncomingVelocityFromSlices
import ChaplyginBlowup.SeedCompletedVelocityFromPolynomialProfiles
import ChaplyginBlowup.SeedCompletedSoundMixedNorms

/-! Both incoming components use the same second step, mean, transverse
field and longitudinal remainder. At time zero their spatial and angular
derivatives also give those of the third profile of the full finite family. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

set_option maxHeartbeats 5500000 in
theorem exists_actualSeed_third_incoming_mixed (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt : ℝ, ∃ k p : ℕ,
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
      (U F : SoundProfile) (J J' : Set Space),
    before 1 = V 1 ∧ before 2 = P₂ ∧ V 2 = (fun y => P₂ y+L y.1+(κ y,0)) ∧
    (∀ x θ, V 3 ((0,x),θ) = U ((0,x),θ)) ∧ ClosedProfileStepEquations T period 2 W L m before κ U J J' ∧
    (∀ x θ, κ ((0,x),θ) = 0) ∧
    (∀ y ∈ Ω, U y = -phaseAcousticInverse (W y.1).snd (m y.1)
      (normalizedPrimitive period (fun θ => F (y.1,θ)) y.2)) ∧
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
      let size := X^(p*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let gain := μ^(if i=0 then 1 else 2 : ℕ)
      let scalar := profileMixedJet T (fun y => (V 2 y).snd) t i j l
      ProfileMixedBounds (profileMixedJet T (fun y => (V 1 y).fst) t i j l) (gain*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (V 2 y).fst) t i j l) (gain*size) ∧
      (∀ y, ‖scalar y‖ ≤ μ^2*size) ∧
      ProfileMixedBounds scalar (μ^(if i+j+l.length=0 then 1 else 2 : ℕ)*size)) ∧
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
      let size := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let gain := μ^(if i=0 then 1 else 2 : ℕ)
      ProfileMixedBounds (profileMixedJet T (fun y => (F y).fst) t i j l) (μ^2*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (F y).snd) t i j l) (gain*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (U y).fst) t i j l) (gain*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (U y).snd) t i j l) (μ^2*size)) ∧
    ∀ j (l : List (Fin 3)), let size := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      ProfileMixedBounds (profileMixedJet T (fun y => (V 3 y).fst) 0 0 j l) (μ*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (V 3 y).snd) 0 0 j l) (μ^2*size) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,s,q,qκ,qL,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
    exists_actualSeed_third_incoming_sound_mixed b
  obtain ⟨H,D,hc,hd,coeff⟩ := PreparedFiniteSeedHistory.scalar_remainder_coefficients b (speed := speed)
    (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Hm,Rm,hg,rm,mult⟩ := PreparedFiniteSeedHistory.longitudinal_multiplier_time_grades
    b (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨cv,completeVelocity⟩ := completed_velocity_from_polynomial_profiles q qκ qL
  obtain ⟨cs,completeSound⟩ := completed_sound_mixed_norms (C := 1) zero_le_one qL q
  let p := max q (max cv cs)
  let n := max q qκ
  let Z (x : ℝ) := x^n
  let Ang (x : ℝ) := 4*Z x
  let rad (x : ℝ) := max D (Ang x)
  let Af (x : ℝ) := longitudinalScalarCost b (rad x) H*Z x
  let Rf (x : ℝ) := 8*rad x
  have pZ : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow n
  have pang : HasSeedScalePowerBound Ang := (HasSeedScalePowerBound.const 4).mul pZ
  have prad : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const D).max pang
  have pa : HasSeedScalePowerBound Af := (longitudinalScalarCost_polynomial b H prad).mul pZ
  have pr : HasSeedScalePowerBound Rf := (HasSeedScalePowerBound.const 8).mul prad
  obtain ⟨v,budget⟩ := physical_mixed_incoming_velocity_of_sound_slices b pa pang pr hg.le rm.le
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,max s v,p,ht,lt_min hm zero_lt_one,
    hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  have hu := leμ.trans (min_le_right _ _)
  obtain ⟨w,φ,m,a,P₂,V,K,hist,before,L,κ,U,Rt,F,J,J',one,two,shape,third,step,_,_,form,sF,cJ,per,off,
    raw,joined,kzero,sL,means,fields,known,initial⟩ := choose X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T S Ω W
  refine ⟨before,L,κ,U,F,J,J',one,two,shape,third,step,kzero,form,?_⟩
  have hT : 0 < T := div_pos hτ hμ
  have x₁ := one_le_two.trans hX
  have z₁ : 1 ≤ Z X := one_le_pow₀ x₁
  have z₀ := zero_le_one.trans z₁
  have ang₁ : 1 ≤ Ang X := z₁.trans (le_mul_of_one_le_left z₀ (by norm_num))
  have rad₀ : 0 ≤ rad X := hd.le.trans (le_max_left _ _)
  have f₀ : 0 ≤ Af X := mul_nonneg (longitudinalScalarCost_nonneg rad₀ hc.le _) z₀
  have sources := coeff hτ hμ hu hist
  have multiplier := mult hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,sw,_,_,_,_,_,_,_,_,sP,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := hist
  let c (z : SpaceTime) := (W z).snd
  let v₀ (z : SpaceTime) := (W z).fst
  let e (k : ℕ) : ℕ := if k=0 then 0 else 1
  have power (k : ℕ) : (if k=0 then 1 else 2 : ℕ) = 1+e k := by dsimp only [e]; split <;> rfl
  have sV := (reg 2 (Finset.mem_Icc.mpr ⟨by decide,hN.le⟩)).1
  have scalarForm (z : SpaceTime) (_ : z ∈ S) (θ : ℝ) :
      (V 2 (z,θ)).snd = (L z).snd+(P₂ (z,θ)).snd := by
    rw [shape]
    change (P₂ (z,θ)).snd+(L z).snd+0 = _
    abel
  have scalarBounds := completeSound X hX hT hμ.le hu (b+1) L (fun e => (V 2 e).snd)
    (fun e => (P₂ e).snd) sL sV.snd sP.snd scalarForm
    (fun t i hi => by simpa only [one_mul] using (means t).2.2 i hi)
    (fun t => by simpa only [one_mul] using And.intro (means t).1 (means t).2.1)
    (fun t i hi j l => (fields t i hi j l).2.2.1)
  have vshape : (fun y => (V 2 y).fst) = fun y => (P₂ y).fst+(L y.1).fst+κ y := by
    funext y
    simpa only [Prod.fst_add] using congrArg Prod.fst (congrFun shape y)
  have lower : (∀ (t : Icc (0:ℝ) T) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
      let size := X^(p*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let gain := μ^(if i=0 then 1 else 2 : ℕ)
      let scalar := profileMixedJet T (fun y => (V 2 y).snd) t i j l
      ProfileMixedBounds (profileMixedJet T (fun y => (V 1 y).fst) t i j l) (gain*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (V 2 y).fst) t i j l) (gain*size) ∧
      (∀ y, ‖scalar y‖ ≤ μ^2*size) ∧
      ProfileMixedBounds scalar (μ^(if i+j+l.length=0 then 1 else 2 : ℕ)*size)) := by
    intro t i hi j l size gain sc
    have eg : 0 ≤ gain := pow_nonneg hμ.le _
    have vg := completeVelocity X hX hT eg t i j P₂ L κ sP sL step.1
      (fun l => (fields t i hi j l).2.1) ((means t).2.2 i hi) (fun l => (fields t i hi j l).2.2.2) l
    obtain ⟨pt,sg⟩ := scalarBounds t i hi j l
    have cvp : cv ≤ p := (le_max_left cv cs).trans (le_max_right _ _)
    have csp : cs ≤ p := (le_max_right cv cs).trans (le_max_right _ _)
    refine ⟨(fields t i hi j l).1.mono (mixed_rate_enlarge_exponent x₁ eg (le_max_left _ _) l.length j),?_,
      fun y => (pt y).trans (mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) csp l.length j),
      sg.mono (mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le _) csp l.length j)⟩
    rw [vshape]
    exact vg.mono (mixed_rate_enlarge_exponent x₁ eg cvp l.length j)
  have law (y : SpaceTime × ℝ) (hy : y ∈ Ω) :
      (F y).snd = fderivWithin ℝ (fun z => (P₂ (z,y.2)).snd) S y.1 (1,v₀ y.1)+
        fderiv ℝ (fun x => c (y.1.1,x)) y.1.2 (P₂ y).fst-c y.1*spatialDivergence (fun z => (P₂ (z,y.2)).fst) y.1-
        spatialDivergence v₀ y.1*(P₂ y).snd+(fderiv ℝ (fun x => c (y.1.1,x)) y.1.2 (κ y)-
          c y.1*spatialDivergence (fun z => κ (z,y.2)) y.1) := by
    have ss : ContDiffOn ℝ ∞ (fun z : SpaceTime => P₂ (z,y.2)) S :=
      sP.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ y.2⟩)
    have lin := closed_sound_linearization_scalar hT W (fun z => P₂ (z,y.2)) sw ss y.1 hy.1
    rw [mul_comm (spatialDivergence v₀ y.1) (P₂ y).snd]
    exact (joined y hy).trans (congrArg (fun d : ℝ => d+(fderiv ℝ (fun x => c (y.1.1,x)) y.1.2 (κ y)-
      c y.1*spatialDivergence (fun z => κ (z,y.2)) y.1)) ((raw y.2 hy.1).trans lin))
  have quantitative := budget X hX f₀ ang₁ (show 0 ≤ Rf X from mul_nonneg (by norm_num) rad₀) hT hμ.le hu
    c m F U cJ multiplier.2.1 sF (fun z hz hx θ => off z.1 hz.1 z.2 hx θ) per form
    (fun t i hi => (multiplier.2.2 t i hi).2)
  have tail := quantitative (fun t i hi j θ => by
    let weight := (Ang X)^j*(j.factorial:ℝ)^2
    let amplitude := Z X*weight
    have w₀ : 0 ≤ weight := mul_nonneg (pow_nonneg (zero_le_one.trans ang₁) _) (sq_nonneg _)
    have a₀ : 0 ≤ amplitude := mul_nonneg z₀ w₀
    have p := longitudinal_scalar_mixed_from_physical_fields hT rad₀ hc.le a₀ hμ.le hu t i j θ
      v₀ c (fun y => (P₂ y).fst) κ (fun y => (P₂ y).snd) (fun y => (F y).snd)
      sw.fst sw.snd sP.fst step.1 sP.snd law
      (fun k hk => by
        obtain ⟨gv,gc,gj,gd⟩ := sources.2.2 t k (hk.trans hi)
        exact ⟨spatialGevreySup_mono (by positivity) hd.le le_rfl (le_max_left _ _) gv,
          spatialGevreySup_mono (by positivity) hd.le le_rfl (le_max_left _ _) gc,
          spatialGevreySup_mono (by positivity) hd.le le_rfl (le_max_left _ _) gj,
          spatialGevreySup_mono (by positivity) hd.le le_rfl (le_max_left _ _) gd⟩)
      (fun k hk => by
        rw [← power k]
        exact ⟨fixed_angle_compatible_radius hT x₁ (pow_nonneg hμ.le _) (le_max_left q qκ)
          (le_max_right D (Ang X)) t k j θ sP.fst (fun l => (fields t k (by omega) j l).2.1),
          fixed_angle_compatible_radius hT x₁ (pow_nonneg hμ.le _) (le_max_right q qκ)
          (le_max_right D (Ang X)) t k j θ step.1 (fun l => (fields t k (by omega) j l).2.2.2)⟩)
      (fun k hk => fixed_angle_compatible_radius hT x₁ (sq_nonneg μ) (le_max_left q qκ)
        (le_max_right D (Ang X)) t k j θ sP.snd (fun l => (fields t k (by omega) j l).2.2.1))
    apply spatialGevreyL2_mono (mul_nonneg (mul_nonneg (longitudinalScalarCost_nonneg rad₀ hc.le _) a₀)
      (pow_nonneg hμ.le _)) (mul_nonneg (by norm_num) rad₀) _ le_rfl p
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hμ.le _)
    calc
      _ ≤ longitudinalScalarCost b (rad X) H*amplitude := mul_le_mul_of_nonneg_right
        (longitudinalScalarCost_mono rad₀ hc.le hi) a₀
      _ = _ := by dsimp only [Af,amplitude,weight]; ring)
  have allBounds (t : Icc (0:ℝ) T) (i : ℕ) (hi : i ≤ b) (j : ℕ) (l : List (Fin 3)) :
      let size := X^(max s v*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let gain := μ^(if i=0 then 1 else 2 : ℕ)
      ProfileMixedBounds (profileMixedJet T (fun y => (F y).fst) t i j l) (μ^2*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (F y).snd) t i j l) (gain*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (U y).fst) t i j l) (gain*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (U y).snd) t i j l) (μ^2*size) := by
    intro size gain
    have vg := tail t i hi j l
    have sg := known t i hi j l
    have ⟨vf,vu⟩ := vg
    have pre := mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) (le_max_left s v) l.length j
    have post := mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le (1+e i)) (le_max_right s v) l.length j
    dsimp only [gain]
    rw [power i]
    exact ⟨sg.1.mono pre,vf.mono post,vu.mono post,sg.2.mono pre⟩
  refine ⟨lower,allBounds,?_⟩
  intro j l size
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
  have sv3 := (reg 3 (Finset.mem_Icc.mpr ⟨by decide,by omega⟩)).1
  have su := (longitudinal_inverse_primitive_on_slab period_pos.le hT c m U F multiplier.2.1 sF form).1
  have eq := profileMixedJet_of_equal_time_slice hT t₀ sv3.fst su.fst (fun x θ => congrArg Prod.fst (third x θ)) j l
  have initV := (allBounds t₀ 0 (Nat.zero_le _) j l).2.2.1
  simp only [ite_true,pow_one] at initV
  exact ⟨eq.symm ▸ initV,(initial j l).mono (mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) (le_max_left s v) l.length j)⟩

end ChaplyginBlowup.Seed
