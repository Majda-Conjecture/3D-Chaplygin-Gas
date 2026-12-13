import ChaplyginBlowup.SecondPacketClosedPhaseTimeJets
import ChaplyginBlowup.SecondPacketMeasuredParentWords
import ChaplyginBlowup.OuterSeedFirstRayNormalInverseClass

/-! All finite physical time grades of the original phase normal and of
its inverse squared norm on the exact parent of the second packet. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 15000 in
set_option maxHeartbeats 26000000 in
/-- The physical phase symbol and its reciprocal keep the original total
derivative order. The finite-order logarithmic constant is chosen
before the actual first child and its Mach number. -/
theorem exists_second_packet_finite_phase_coefficient_cost (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → 1 ≤ R' →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    let b (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
    let inv (p : SpaceTime) := (⟪b p,b p⟫_ℝ)⁻¹
    let v := Function.uncurry child.flow.v
    ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
      Real.log H+Real.log r+A+Real.log L ≤ C*(1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ∧
      ContDiffOn ℝ ∞ inv S ∧
      ProfileTotalJetBound T v N 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T b (N+1) 0 A r (fun j => H*profileTimeFactor L j) ∧
      ProfileTotalJetBound T inv (N+1) 0 A r (fun j => H*profileTimeFactor L j) := by
  obtain ⟨Cb,hCb,phase⟩ := exists_second_packet_phase_time_jet_cost
  obtain ⟨Cp,hCp,parent⟩ := exists_second_packet_measured_parent_words N
  let C₀ := 9*Real.log ((N:ℝ)+1)+Real.log 2+Real.log 8+Real.log 109
  let C₁ := 2*(Cb+Cp+Real.log 2+Real.log 4)+Real.log 7
  have log2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have log4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have log7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    positivity [Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) N)),
      log2,Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num),Real.log_nonneg (show (1:ℝ) ≤ 109 by norm_num)]
  refine ⟨6*C₁+6+C₀,by dsimp only [C₁]; positivity,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ activationTime R' child Φ hμ hR window center T S m₀ Y b inv v
  let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
  let G := 1+Bflow+Γ
  let X (p : SpaceTime) := Φ p.1 p.2
  let I := Icc (0:ℝ) T
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have hv : ContDiffOn ℝ ∞ v S := window.2.2.2.2.2.2.2.1.fst
  obtain ⟨_hφ,_hb,transport,_,grad⟩ := center.profile_particles.actual_material_phase hμ window
  obtain ⟨Hb,rb,Ab,hHb,hrb,hAb,paidB,hφ,hb,_,gφ,_,_,bJet,_⟩ := phase hμ hR window center
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,paidP,_words,_,_,velocity⟩ := parent hR window center
  obtain ⟨K,hK,logK,_,regular,_,_,distortion,_,classes,_,_,history⟩ := center.1
  have hUnit : ‖m₀‖ = 1 := history.2.2.2.1
  obtain ⟨H₀,r₀,A₀,hH₀,hr₀,hA₀,paid₀,_,_⟩ := classes R' hR
  have hΓ : 0 ≤ Γ := (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans paid₀
  have hBflow := (Real.log_nonneg hK).trans logK
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [hΓ,hBflow]
  have hGbase : 1+Γ ≤ G := by dsimp only [G]; linarith only [hBflow]
  have hKG : Real.log K ≤ G := by dsimp only [G]; linarith only [logK,hΓ]
  let H := Hb*(Hp+1)
  let r := rb*(4*rp)
  let A := Ab+Ap
  let L := 1+6*H
  have hHp₁ : 1 ≤ Hp+1 := by linarith only [hHp]
  have hrp₄ : 1 ≤ 4*rp := by linarith only [hrp]
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hHb hHp₁
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hrb hrp₄
  have hA : 0 ≤ A := add_nonneg hAb hAp
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL' : 6*H ≤ L := le_add_of_nonneg_left zero_le_one
  have hLogHp : Real.log (Hp+1) ≤ Real.log 2+Real.log Hp := by
    rw [← Real.log_mul (by norm_num) (zero_lt_one.trans_le hHp).ne']
    exact Real.log_le_log (zero_lt_one.trans_le hHp₁) (by linarith only [hHp])
  have hTotal : Real.log H+Real.log r+A ≤ (Cb+Cp+Real.log 2+Real.log 4)*G := by
    dsimp only [H,r,A]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    nlinarith only [paidB.trans (mul_le_mul_of_nonneg_left hGbase hCb.le),
      paidP.trans (mul_le_mul_of_nonneg_left hGbase hCp.le),hLogHp,
      mul_le_mul_of_nonneg_left hG (add_nonneg log2 log4)]
  have hLogL : Real.log L ≤ Real.log 7+Real.log H := by
    rw [← Real.log_mul (by norm_num) (zero_lt_one.trans_le hH).ne']
    exact Real.log_le_log (zero_lt_one.trans_le hL) (by dsimp only [L]; linarith only [hH])
  have paid : Real.log H+Real.log r+A+Real.log L ≤ C₁*G := by
    dsimp only [C₁]
    nlinarith only [hTotal,hLogL,Real.log_nonneg hr,hA,mul_le_mul_of_nonneg_left hG log7]
  have raise {Hp' rp' Ap' : ℝ} (hHp' : 0 ≤ Hp') (hrp' : 0 ≤ rp')
      (h₁ : Hp' ≤ H) (h₂ : rp' ≤ r) (h₃ : Ap' ≤ A) (m : ℕ) :
      Hp'*weight m Ap' rp' ≤ H*weight m A r := by unfold weight; gcongr
  have V : ProfileTotalJetBound T v N 0 A r (fun _ => H) := fun t j hj x m =>
    (velocity t j hj x m).trans
      (raise (zero_le_one.trans hHp₁) (zero_le_one.trans hrp₄)
        (le_mul_of_one_le_left (zero_le_one.trans hHp₁) hHb)
        (le_mul_of_one_le_left (zero_le_one.trans hrp₄) hrb) (le_add_of_nonneg_left hAb) _)
  have B : ProfileMixedJetBound T b 0 A r H := profileMixedJetBound_zero_iff.mpr fun t x m =>
    (bJet t 0 (by decide) x m).trans
      (raise (zero_le_one.trans hHb) (zero_le_one.trans hrb)
        (le_mul_of_one_le_right (zero_le_one.trans hHb) hHp₁)
        (le_mul_of_one_le_right (zero_le_one.trans hrb) hrp₄) (le_add_of_nonneg_right hAp) _)
  have rate := closed_phase_normal_time_rate hT hφ hv hb gφ transport
  have factor (j : ℕ) : 1 ≤ profileTimeFactor L j := by
    have hFact : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hFact)
  have bAll := profile_covector_total_budgets hT v b N hA (zero_le_one.trans hr)
    (zero_le_one.trans hH) (zero_le_one.trans hH) (zero_le_one.trans hL) hL' hv hb rate B
    (V.mono_budget (zero_le_one.trans hr) fun j _ => le_mul_of_one_le_right (zero_le_one.trans hH) (factor j))
  have lower (p : SpaceTime) (hp : p ∈ S) : 1 ≤ K*‖b p‖ := by
    let t : I := ⟨p.1,hp.1⟩
    let a := Y p
    have label : X (t,a) = p.2 := (Φ t).apply_symm_apply p.2
    have read := (grad t a).2.2.2
    change b (t,X (t,a)) = transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*t,a) at read
    have jac : velocityJacobian (slowParticleMap μ Φ) (μ*t,a) = velocityJacobian X (t,a) := by
      change fderiv ℝ (fun x => Φ (μ*(t:ℝ)/μ) x) a = fderiv ℝ (fun x => Φ t x) a
      rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']]
    rw [label] at read
    simp only [transportedPhaseCovector,inverseFlowJacobian,jac] at read
    have pull : (velocityJacobian X (t,a)).adjoint (b p) = m₀ := by
      rw [show b p = b (t,p.2) from rfl, read]
      exact transportedPhaseCovector_pullback (regular.jacobian_isUnit t a) m₀
    rw [← hUnit,← pull]
    exact ((velocityJacobian X (t,a)).adjoint.le_opNorm (b p)).trans
      (by rw [adjoint.norm_map]; exact mul_le_mul_of_nonneg_right (distortion t a).1 (norm_nonneg _))
  have hInv := closed_normal_reciprocal_total_jets hT N (zero_lt_one.trans_le hK) hH hr hA hL hb lower bAll
  let Hrate := H*L*((N:ℝ)+1)^2
  let ρ := 2*r*(1+3*K^2*Hrate^2)
  let Ci := 2*K^2
  let J := 6*Hrate^2*((N:ℝ)+1)
  let L' := max L (1+9*Ci*J)
  have hρ : r ≤ ρ := by
    dsimp only [ρ]
    nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hr) (sq_nonneg K)) (sq_nonneg Hrate),hr]
  have hCi : 1 ≤ Ci := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hHCi : 1 ≤ H*Ci := one_le_mul_of_one_le_of_one_le hH hCi
  have hLwide : 1 ≤ L' := hL.trans (le_max_left _ _)
  have hLog := phaseReciprocal_log_budget N hH hr hA hL hK paid
  have finalCost : Real.log (H*Ci)+Real.log ρ+A+Real.log L' ≤ (6*C₁+6+C₀)*G := by
    have h := mul_le_mul_of_nonneg_left hG hC₀
    dsimp only [Ci,ρ,Hrate,L',J,C₀] at hLog h ⊢
    have hKN := mul_le_mul_of_nonneg_left hKG (by norm_num : (0:ℝ) ≤ 6)
    nlinarith only [hLog,h,hKN]
  have raiseFactor (j : ℕ) : H*profileTimeFactor L j ≤ (H*Ci)*profileTimeFactor L' j := by
    have inc : profileTimeFactor L j ≤ profileTimeFactor L' j := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hL) (le_max_left _ _) j) (sq_nonneg _)
    exact mul_le_mul (le_mul_of_one_le_right (zero_le_one.trans hH) hCi) inc
      (profileTimeFactor_nonneg (zero_le_one.trans hL) j) (zero_le_one.trans hHCi)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hρ₀ : 0 ≤ ρ := hr₀.trans hρ
  refine ⟨H*Ci,ρ,A,L',hHCi,hr.trans hρ,hA,hLwide,finalCost,hInv.1,?_,?_,?_⟩
  · exact (V.mono_radius hr₀ hρ (fun _ _ => zero_le_one.trans hH)).mono_budget hρ₀
      (fun _ _ => le_mul_of_one_le_right (zero_le_one.trans hH) hCi)
  · exact (bAll.mono_radius hr₀ hρ (fun j _ => mul_nonneg (zero_le_one.trans hH)
      (profileTimeFactor_nonneg (zero_le_one.trans hL) j))).mono_budget hρ₀ (fun j _ => raiseFactor j)
  · exact hInv.2.mono_budget hρ₀ (fun j _ => mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hCi) hH) (profileTimeFactor_nonneg (zero_le_one.trans hLwide) j))

end ChaplyginBlowup.Seed
