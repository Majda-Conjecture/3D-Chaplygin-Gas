import ChaplyginBlowup.FirstChildSecondMaterialPhase
import ChaplyginBlowup.PacketMaterialPhaseTimeCoefficient
import ChaplyginBlowup.ProfileTotalJetLinearAlgebra
import ChaplyginBlowup.ProfileTotalJetCongruence

/-! Read the first two physical time grades of the original phase and
normal from the exact parent's closed derivative class. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

private theorem totalJets_of_weighted_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a R A r H : ℝ} {u : SpaceTime → E}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hr : 1 ≤ r) (hH : 0 ≤ H)
    (jets : ∀ (t : Icc (0:ℝ) T) k, k ≤ 2 →
      WeightedSpatialJets a R A r H (profileSlabTimeSlice T u k t)) :
    ProfileTotalJetBound T u 2 0 A r (fun _ => H) := by
  intro t j hj x m
  have hWeight : 1 ≤ conjugatingWeight a R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (div_nonneg ha (by norm_num))
  exact ((le_mul_of_one_le_left (norm_nonneg _) hWeight).trans ((jets t j hj m).2.2 x)).trans
    (mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by omega)) hH)

private theorem constant_closed_totalJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A r : ℝ} (a : E) (hA : 0 ≤ A) (hr : 1 ≤ r) :
    ProfileTotalJetBound T (fun _ : SpaceTime => a) 2 1 A r (fun _ => ‖a‖) := by
  intro t j _ x m
  have W : 1 ≤ weight (m+j+1) A r := by
    simpa [weight]
      using weight_mono_order hA hr (Nat.zero_le (m+j+1))
  by_cases hj : j = 0
  · subst j
    change ‖iteratedFDeriv ℝ m (fun _ : Space => a) x‖ ≤ _
    by_cases hm : m = 0
    · subst m
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) W
    · rw [iteratedFDeriv_const_of_ne hm,Pi.zero_apply,norm_zero]
      exact mul_nonneg (norm_nonneg _) (zero_le_one.trans W)
  · have slice : profileSlabTimeSlice T (fun _ : SpaceTime => a) j t = (0 : Space → E) := by
      funext y
      simp only [profileSlabTimeSlice,iteratedDerivWithin_const,hj,if_false,Pi.zero_apply]
    rw [slice,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (norm_nonneg _) (zero_le_one.trans W)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 18000000 in
/-- The closed physical phase, its spatial covector and its time
coefficient use the same two derivative grades and one logarithmic
cost from the actual first child. -/
theorem exists_second_packet_phase_time_jet_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → 1 ≤ R' →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    let φ (p : SpaceTime) := innerSL ℝ m₀ (Y p)
    let m (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
    let v := Function.uncurry child.flow.v
    let ψ (p : SpaceTime) := -⟪m p,v p⟫_ℝ
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      Real.log H+Real.log r+A ≤ C*(1+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ∧
      ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ m slab ∧ ContDiffOn ℝ ∞ ψ slab ∧
      (∀ (t : Icc (0:ℝ) T) x, HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,x))) x) ∧
      EqOn (fun p => fderivWithin ℝ φ slab p (1,0)) ψ slab ∧
      ProfileTotalJetBound T v 2 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T m 2 0 A r (fun _ => H) ∧
      ProfileTotalJetBound T ψ 2 0 A r (fun _ => H) := by
  let M := Classical.choose lemma_3_4*(2:ℝ)^16
  have hM : 0 < M := mul_pos (Classical.choose_spec lemma_3_4).1 (by positivity)
  let C := 2*(M+3)+Real.log 9
  refine ⟨C,by dsimp only [C]; positivity [Real.log_nonneg (show (1:ℝ) ≤ 9 by norm_num)],?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ activationTime R' child Φ hμ hR window center T S m₀ Y φ m v ψ
  let Δ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  obtain ⟨hφ,hm,hTransport,_,hGrad⟩ := center.profile_particles.actual_material_phase hμ window
  have hGrad' (t : Icc (0:ℝ) T) (x : Space) := (hGrad t x).2.2.1
  have hv : ContDiffOn ℝ ∞ v S := window.2.2.2.2.2.2.2.1.fst
  obtain ⟨_,_,_,_,_,_,hY,_,_,classes,_,_,history⟩ := center.1
  have hUnit : ‖m₀‖ = 1 := history.2.2.2.1
  obtain ⟨H₀,r,A₀,hH₀,hr,hA₀,paid,flow,state⟩ := classes R' hR
  have r₀ : 0 ≤ r := zero_le_one.trans hr
  have Hpos := zero_lt_one.trans_le hH₀
  let Y₀ (p : SpaceTime) := Y p-p.2
  let F (p : SpaceTime) := flowSoundField child.flow p
  have hY₀ : ContDiffOn ℝ ∞ Y₀ S := hY.sub contDiffOn_snd
  have hF : ContDiffOn ℝ ∞ F S := energyPairMap.contDiff.comp_contDiffOn
    ((window.2.2.2.2.2.2.2.1.snd.sub contDiffOn_const).prodMk hv)
  have boundY : ProfileTotalJetBound T Y₀ 2 0 A₀ r (fun _ => H₀) :=
    totalJets_of_weighted_time (by norm_num : 0 ≤ (5:ℝ)/4) hA₀ hr Hpos.le
      (fun t j hj => (flow ⟨j,by omega⟩ t).2.1)
  have boundF : ProfileTotalJetBound T F 2 0 A₀ r (fun _ => H₀) :=
    totalJets_of_weighted_time (by norm_num : 0 ≤ (5:ℝ)/4) hA₀ hr Hpos.le
      (fun t j hj => state t j (by omega))
  let V := WithLp.sndL 2 ℝ ℝ Space
  have hV : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun y => by
    simpa only [V,WithLp.sndL_apply,one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y
  have boundV : ProfileTotalJetBound T v 2 0 A₀ r (fun _ => H₀) :=
    (boundF.map hT V hF).mono_budget r₀ (fun _ _ => mul_le_of_le_one_left Hpos.le hV)
  let J₀ (p : SpaceTime) := fderiv ℝ (fun y => Y₀ (p.1,y)) p.2
  let I₀ : Space →L[ℝ] Space := 1
  have smoothJ₀ : ContDiffOn ℝ ∞ J₀ S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hY₀ 0).1
  have hJ (p : SpaceTime) (hp : p ∈ S) : velocityJacobian Y p = J₀ p+I₀ := by
    have sY : ContDiff ℝ ∞ (fun y => Y (p.1,y)) :=
      hY.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨hp.1,mem_univ x⟩)
    change fderiv ℝ (fun y => Y (p.1,y)) p.2 = fderiv ℝ (fun y => Y (p.1,y)-id y) p.2 + I₀
    rw [fderiv_fun_sub (sY.differentiable (by simp)).differentiableAt differentiableAt_id,fderiv_id]
    exact (sub_add_cancel (fderiv ℝ (fun y => Y (p.1,y)) p.2) I₀).symm
  have boundJ := (boundY.spatialDifferential hT hY₀).add hT smoothJ₀
    (contDiffOn_const (c := I₀)) (constant_closed_totalJets I₀ hA₀ hr)
  let adj := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let atNormal := (ContinuousLinearMap.apply ℝ Space m₀).comp adj
  have hAtNormal : ‖atNormal‖ ≤ 1 := atNormal.opNorm_le_bound zero_le_one fun D => by
    change ‖D.adjoint m₀‖ ≤ 1*‖D‖
    simpa only [hUnit,(adjoint (𝕜 := ℝ)).norm_map,mul_one,one_mul] using D.adjoint.le_opNorm m₀
  have boundM : ProfileTotalJetBound T m 2 1 A₀ r (fun _ => H₀+1) := by
    have h := (boundJ.map hT atNormal (smoothJ₀.add contDiffOn_const)).mono_budget r₀
      (fun _ _ => (mul_le_of_le_one_left (add_nonneg Hpos.le (norm_nonneg I₀)) hAtNormal).trans
        (add_le_add_right (norm_id_le (𝕜 := ℝ) (E := Space)) H₀))
    apply h.congr_closed
    intro p hp
    change (velocityJacobian Y p).adjoint m₀ = (J₀ p+I₀).adjoint m₀
    rw [hJ p hp]
  let A := A₀+(1+A₀)
  let B := (H₀+1)*r*Real.exp (M*(1+A₀))
  let H := 9*B^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith only [hH₀]) hr) (Real.one_le_exp (by positivity))
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)
  have hBH : B ≤ H := (le_self_pow₀ hB (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hB0 : H₀ ≤ B := calc
    H₀ ≤ H₀+1 := le_add_of_nonneg_right zero_le_one
    _ ≤ (H₀+1)*r := le_mul_of_one_le_right (by positivity) hr
    _ ≤ B := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have vBound : ProfileTotalJetBound T v 2 0 A r (fun _ => B) := by
    intro t j hj x n
    refine (boundV t j hj x n).trans ?_
    have hA' : A₀ ≤ A := le_add_of_nonneg_right (by positivity)
    unfold weight
    gcongr
  have mBound : ProfileTotalJetBound T m 2 0 A r (fun _ => B) := by
    intro t j hj x n
    refine (boundM t j hj x n).trans ?_
    have shift := ((Classical.choose_spec lemma_3_4).2 (n+j) 1 A₀ 0 r 1
      hA₀ le_rfl hr zero_lt_one le_rfl).1
    have paidShift : weight (n+j+1) A₀ r ≤ r*Real.exp (M*(1+A₀))*weight (n+j) A r := by
      have h : (Classical.choose lemma_3_4)*(1+A₀)*(2:ℝ)^16 = M*(1+A₀) := by dsimp only [M]; ring
      simpa only [A,zero_mul,Real.exp_zero,one_mul,add_zero,one_add_one_eq_two,Nat.cast_one,pow_one,inv_one,
        one_pow,mul_one,h] using shift
    simpa only [Nat.add_zero,B,mul_assoc] using mul_le_mul_of_nonneg_left paidShift
      (show 0 ≤ H₀+1 by positivity)
  have phase := closed_material_phase_time_coefficient hT hA r₀
    (fun _ => zero_le_one.trans hB) (fun _ => zero_le_one.trans hB)
    hφ hm hv hGrad' hTransport mBound vBound
  have ψBound := phase.2.2.mono_budget r₀ (K := fun _ => H) (fun k hk => by
    calc
      _ = ((k:ℝ)+1)*(3*(B*B)) := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      _ ≤ 3*(3*(B*B)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k+1 ≤ 3 by omega)) (by positivity)
      _ = H := by dsimp only [H]; ring)
  have logH₀ : Real.log (H₀+1) ≤ Real.log 2+Real.log H₀ := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Hpos.ne']
    exact Real.log_le_log (by positivity) (by linarith only [hH₀])
  have log2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [h]
  have Δ₀ : 0 ≤ Δ := (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr)) hA₀).trans paid
  have logB : Real.log B+Real.log r+A ≤ (M+3)*(1+Δ) := by
    dsimp only [B,A]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),Real.log_exp]
    have hAΔ : A₀ ≤ Δ := by linarith only [paid,Real.log_nonneg hH₀,Real.log_nonneg hr]
    nlinarith only [logH₀,log2,paid,Real.log_nonneg hH₀,mul_le_mul_of_nonneg_left hAΔ hM.le, Δ₀]
  have cost : Real.log H+Real.log r+A ≤ C*(1+Δ) := by
    dsimp only [H,C]
    rw [Real.log_mul (by norm_num : (9:ℝ) ≠ 0) (by positivity),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have h9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    nlinarith only [logB,Real.log_nonneg hr,hA,mul_nonneg h9 Δ₀]
  exact ⟨H,r,A,hH,hr,hA,cost,hφ,hm,phase.1,hGrad',phase.2.1,
    vBound.mono_budget r₀ (fun _ _ => hBH),mBound.mono_budget r₀ (fun _ _ => hBH),ψBound⟩

end ChaplyginBlowup.Seed
