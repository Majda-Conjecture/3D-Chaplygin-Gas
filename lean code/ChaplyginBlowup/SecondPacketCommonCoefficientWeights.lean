import ChaplyginBlowup.SecondPacketFinitePhaseCoefficients
import ChaplyginBlowup.SecondPacketLagrangianTotalJets
import ChaplyginBlowup.ProfileGeometryTotalJetReadout
import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight

/-! One set of weighted total derivative parameters for the sound and
geometric coefficients on the actual second packet window. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 14000 in
set_option maxHeartbeats 25000000 in
/-- All finite coefficient arrays needed by the next profile have one
total-order weight and one time factor, on one exact parent and flow. -/
theorem exists_second_packet_common_coefficient_weights (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {R' : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → 1 ≤ R' → FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let X (p : SpaceTime) := Φ p.1 p.2
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    let v := Function.uncurry child.flow.v
    let c (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let W (p : SpaceTime) : SoundState := (v p,c p)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let b (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
    let inv (p : SpaceTime) := (⟪b p,b p⟫_ℝ)⁻¹
    ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
      Real.log H+Real.log r+A+Real.log L ≤ C*(1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ∧
      let timeCost (j : ℕ) := H*profileTimeFactor L j
      ProfileTotalJetBound T v N 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T c (N+1) 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T (soundFibreEquiv ∘ W) (N+1) 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T b (N+1) 0 A r timeCost ∧
      ProfileTotalJetBound T inv (N+1) 0 A r timeCost ∧
      ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r timeCost ∧
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r timeCost ∧
      ProfileTotalJetBound T (v ∘ flowLift X) (N+1) 0 A r timeCost ∧
      ProfileTotalJetBound T (c ∘ flowLift X) (N+1) 0 A r timeCost ∧
      (∀ (t : I) j, j ≤ N+1 → ∀ m x,
        ‖orderedWordJet transverseLabelAngleAxis
          (profileSlabTimeSlice T (profilePhaseDirection b) j t) x m‖ ≤ timeCost j*weight (m+j) A (2*r)) ∧
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ H ∧ ‖Y (t,x)-x‖ ≤ H) ∧
      ∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
        ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r := by
  obtain ⟨Cj,hCj,lag⟩ := exists_centered_packet_lagrangian_total_jet_cost
  obtain ⟨Cφ,hCφ,phase⟩ := exists_second_packet_finite_phase_coefficient_cost N
  obtain ⟨Cp,hCp,parent⟩ := exists_second_packet_measured_parent_words (N+1)
  have c₂ : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have c₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨2*Cj+Cφ+Cp+Real.log 2+Real.log 4,by positivity,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ activationTime R' child Φ hμ hR window center T I X Y v c W m₀ b inv
  obtain ⟨Hg,rg,Ag,hHg,hrg,hAg,paidG,move,positive,Hj,rj,aj,Lj,hHj,hrj,haj,hLj,paidJ,jets⟩ :=
    lag hR window center.profile_particles
  obtain ⟨Hb,rb,Ab,Lb,hHb,hrb,hAb,hLb,paidB,_,hV,hB,hI⟩ := phase hμ hR window center
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,paidP,_,hFull,hC,_velocity⟩ := parent hR window center
  obtain ⟨_,hb,_,_,_⟩ := center.profile_particles.actual_material_phase hμ window
  obtain ⟨K,hK,logK,_,_,_,_,_,_,classes,_⟩ := center.1
  let G := 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)
  have Bflow₀ := (Real.log_nonneg hK).trans logK
  have Gbase : 1+Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ G := by
    dsimp only [G]
    linarith only [Bflow₀]
  have hGp : 1 ≤ G := by
    have base : 0 ≤ Cnext*(outerFastScale z 2)^(7/16:ℝ) := by
      obtain ⟨D,d,A,hD,hd,hA,paid,_,_⟩ := classes R' hR
      exact (add_nonneg (add_nonneg (Real.log_nonneg hD) (Real.log_nonneg hd)) hA).trans paid
    dsimp only [G]
    linarith only [Bflow₀,base]
  let H := Hg*Hj*Hb*(Hp+1)
  let r := rg*rj*rb*(4*rp)
  let A := Ag+aj+Ab+Ap
  let L := Lj*Lb
  have hHp₁ : 1 ≤ Hp+1 := by linarith only [hHp]
  have hrp₄ : 1 ≤ 4*rp := by linarith only [hrp]
  have four {d e f g : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) :
      1 ≤ d*e*f*g ∧ d ≤ d*e*f*g ∧ e ≤ d*e*f*g ∧ f ≤ d*e*f*g ∧ g ≤ d*e*f*g := by
    have hde := one_le_mul_of_one_le_of_one_le hd he
    have hdef := one_le_mul_of_one_le_of_one_le hde hf
    have hde' := (le_mul_of_one_le_right (zero_le_one.trans hde) hf).trans
      (le_mul_of_one_le_right (zero_le_one.trans hdef) hg)
    exact ⟨one_le_mul_of_one_le_of_one_le hdef hg,
      (le_mul_of_one_le_right (zero_le_one.trans hd) he).trans hde',
      (le_mul_of_one_le_left (zero_le_one.trans he) hd).trans hde',
      (le_mul_of_one_le_left (zero_le_one.trans hf) hde).trans
        (le_mul_of_one_le_right (zero_le_one.trans hdef) hg),
      le_mul_of_one_le_left (zero_le_one.trans hg) hdef⟩
  obtain ⟨hH,hHgH,hHjH,hHbH,hHpH⟩ := four hHg hHj hHb hHp₁
  obtain ⟨hr,hrgR,hrjR,hrbR,hrpR⟩ := four hrg hrj hrb hrp₄
  have hA : 0 ≤ A := add_nonneg (add_nonneg (add_nonneg hAg haj) hAb) hAp
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hLj hLb
  have logHp : Real.log (Hp+1) ≤ Real.log 2+Real.log Hp := by
    rw [← Real.log_mul (by norm_num) (zero_lt_one.trans_le hHp).ne']
    exact Real.log_le_log (zero_lt_one.trans_le hHp₁) (by linarith only [hHp])
  have paid : Real.log H+Real.log r+A+Real.log L ≤ (2*Cj+Cφ+Cp+Real.log 2+Real.log 4)*G := by
    dsimp only [H,r,A,L]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity : rg*rj*rb ≠ 0)
        (by positivity : 4*rp ≠ 0),Real.log_mul (by positivity : rg*rj ≠ 0) (by positivity : rb ≠ 0),
      Real.log_mul (by positivity : rg ≠ 0) (by positivity : rj ≠ 0),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : rp ≠ 0),
      Real.log_mul (by positivity : Lj ≠ 0) (by positivity : Lb ≠ 0)]
    nlinarith only [paidG.trans (mul_le_mul_of_nonneg_left Gbase hCj.le),
      paidJ.trans (mul_le_mul_of_nonneg_left Gbase hCj.le),paidB,
      paidP.trans (mul_le_mul_of_nonneg_left Gbase hCp.le),logHp,
      mul_le_mul_of_nonneg_left hGp (add_nonneg c₂ c₄)]
  have upd {h r₀ a : ℝ} (hh : 0 ≤ h) (hr₀ : 0 ≤ r₀) (hH' : h ≤ H) (hr' : r₀ ≤ r) (ha : a ≤ A) (m : ℕ) :
      h*weight m a r₀ ≤ H*weight m A r := by unfold weight; gcongr
  have widen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : SpaceTime → E} {h r₀ a : ℝ} {q : ℕ}
      (hf : ProfileTotalJetBound T f q 0 a r₀ (fun _ => h))
      (hh : 0 ≤ h) (r₀₀ : 0 ≤ r₀) (hh' : h ≤ H) (hr' : r₀ ≤ r) (ha : a ≤ A) :
      ProfileTotalJetBound T f q 0 A r (fun _ => H) :=
    fun t j hj x m => (hf t j hj x m).trans (upd hh r₀₀ hh' hr' ha _)
  have widenTime {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : SpaceTime → E} {h r₀ a L₀ : ℝ} {q : ℕ}
      (hf : ProfileTotalJetBound T f q 0 a r₀ (fun j => h*profileTimeFactor L₀ j))
      (hh : 0 ≤ h) (r₀₀ : 0 ≤ r₀) (L₀₀ : 0 ≤ L₀) (hL₁ : L₀ ≤ L)
      (hh' : h ≤ H) (hr' : r₀ ≤ r) (ha : a ≤ A) :
      ProfileTotalJetBound T f q 0 A r (fun j => H*profileTimeFactor L j) := by
    intro t j hj x m
    have k : profileTimeFactor L₀ j ≤ profileTimeFactor L j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ L₀₀ hL₁ j) (sq_nonneg _)
    exact (hf t j hj x m).trans (by
      have z := mul_le_mul (upd hh r₀₀ hh' hr' ha (m+j+0)) k
        (profileTimeFactor_nonneg L₀₀ j) (by unfold weight; positivity [zero_le_one.trans hH,zero_le_one.trans hr])
      simpa only [mul_right_comm h, mul_right_comm H] using z)
  have V := widen hV (zero_le_one.trans hHb) (zero_le_one.trans hrb) hHbH hrbR (by unfold A; linarith)
  have C := widen hC (zero_le_one.trans hHp₁) (zero_le_one.trans hrp₄) hHpH hrpR (le_add_of_nonneg_left (by positivity))
  have Full := widen hFull (zero_le_one.trans hHp₁) (zero_le_one.trans hrp₄) hHpH hrpR (le_add_of_nonneg_left (by positivity))
  have bUp := widenTime hB (zero_le_one.trans hHb) (zero_le_one.trans hrb) (zero_le_one.trans hLb)
    (le_mul_of_one_le_left (zero_le_one.trans hLb) hLj) hHbH hrbR (by unfold A; linarith)
  have iUp := widenTime hI (zero_le_one.trans hHb) (zero_le_one.trans hrb) (zero_le_one.trans hLb)
    (le_mul_of_one_le_left (zero_le_one.trans hLb) hLj) hHbH hrbR (by unfold A; linarith)
  obtain ⟨jX,jY,jV,jC⟩ := jets (N+1)
  have jtime := le_mul_of_one_le_right (zero_le_one.trans hLj) hLb
  have jA : aj ≤ A := by unfold A; linarith only [hAg,hAb,hAp]
  have hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  refine ⟨H,r,A,L,hH,hr,hA,hL,paid,V,C,Full,bUp,iUp,
    widenTime jX (zero_le_one.trans hHj) (zero_le_one.trans hrj) (zero_le_one.trans hLj) jtime hHjH hrjR jA,
    widenTime jY (zero_le_one.trans hHj) (zero_le_one.trans hrj) (zero_le_one.trans hLj) jtime hHjH hrjR jA,
    widenTime jV (zero_le_one.trans hHj) (zero_le_one.trans hrj) (zero_le_one.trans hLj) jtime hHjH hrjR jA,
    widenTime jC (zero_le_one.trans hHj) (zero_le_one.trans hrj) (zero_le_one.trans hLj) jtime hHjH hrjR jA,
    ?_,?_,?_⟩
  · exact fun t j hj m x => bUp.labelAngleLift hT (zero_le_one.trans hr)
      (fun _ => mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) _)) hb t j hj x m
  · intro t x
    have h : ‖X (t,Y (t,x))-Y (t,x)‖ ≤ H := (move t (Y (t,x))).trans hHgH
    rw [show X (t,Y (t,x)) = x from (Φ t).apply_symm_apply x,norm_sub_rev] at h
    exact ⟨(move t x).trans hHgH,h⟩
  · intro m hm t x
    have inc := upd (zero_le_one.trans hHg) (zero_le_one.trans hrg) hHgH hrgR
      (show Ag ≤ A by unfold A; linarith only [haj,hAb,hAp]) m
    exact ⟨(positive m hm t x).1.trans inc,(positive m hm t x).2.trans inc⟩

end ChaplyginBlowup.Seed
