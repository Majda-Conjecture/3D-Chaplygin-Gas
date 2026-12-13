import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter
import ChaplyginBlowup.ProfileLagrangianSpatialCost
import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual
import ChaplyginBlowup.SeedParentMapPositiveSpatialJets

/-! The actual first child and its closed particle flow supply the
Lagrangian coefficient budgets on the next packet window. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

private theorem WeightedSpatialJets.pointwise_unweighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R A r H : ℝ} {g : Space → E} (h : WeightedSpatialJets a R A r H g) (ha : 0 ≤ a)
    (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m g x‖ ≤ H*weight m A r := by
  have lower : 1 ≤ conjugatingWeight a R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (div_nonneg ha (by norm_num))
  exact (le_mul_of_one_le_left (norm_nonneg _) lower).trans ((h m).2.2 x)

set_option maxRecDepth 13000 in
set_option maxHeartbeats 20000000 in
/-- The next packet reads the actual forward and inverse map jets and all
finite Lagrangian time grades. The logarithmic constants are selected
before the derivative order. -/
theorem exists_centered_packet_lagrangian_total_jet_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    1 ≤ R' →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ →
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let X (p : SpaceTime) := Φ p.1 p.2
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    let v := Function.uncurry child.flow.v
    let c (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let B := 1+Cnext*(outerFastScale z 2)^(7/16:ℝ)
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*B ∧
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ H) ∧
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
        ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r) ∧
      ∃ D ρ a L : ℝ, 1 ≤ D ∧ 1 ≤ ρ ∧ 0 ≤ a ∧ 1 ≤ L ∧
        Real.log D+Real.log ρ+a+Real.log L ≤ C*B ∧
        ∀ N, let cost j := D*profileTimeFactor L j
          ProfileTotalJetBound T (velocityJacobian X) N 0 a ρ cost ∧
          ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a ρ cost ∧
          ProfileTotalJetBound T (v ∘ flowLift X) N 0 a ρ cost ∧
          ProfileTotalJetBound T (c ∘ flowLift X) N 0 a ρ cost := by
  obtain ⟨C₁,hC₁,build⟩ := exists_lagrangian_total_budgets_of_spatial
  refine ⟨2+2*C₁,by positivity,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget R' child Φ hR window center T I X Y v c B
  let S := I ×ˢ (univ : Set Space)
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have hSol := window.2.2.2.2.2.2.1
  have hSmooth := window.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,regular,hX,hY,_,_,classes,_⟩ := center.ray
  obtain ⟨H₀,r,A,hH₀,hr,hA,paid,flow,state⟩ := classes R' hR
  let H := H₀+1
  have hH : 1 ≤ H := by linarith only [hH₀]
  have h₅ : 0 ≤ (5/4:ℝ) := by norm_num
  have weightOne (n : ℕ) : 1 ≤ weight n A r := by
    simpa [weight] using weight_mono_order hA hr (Nat.zero_le n)
  have diffX (t : I) : ContDiff ℝ ∞ (Φ t : Space → Space) :=
    hX.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have diffY (t : I) : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) :=
    hY.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have X₀ (t : I) : WeightedSpatialJets (5/4) R' A r H₀ (fun x => Φ t x-x) := by
    simpa only [Fin.val_zero,iteratedDerivWithin_zero] using (flow (0:Fin 3) t).1
  have Y₀ (t : I) : WeightedSpatialJets (5/4) R' A r H₀ (fun x => (Φ t).symm x-x) := by
    simpa only [Fin.val_zero,iteratedDerivWithin_zero] using (flow (0:Fin 3) t).2.1
  have move (t : I) (x : Space) : ‖X (t,x)-x‖ ≤ H := by
    have h := (X₀ t).pointwise_unweighted h₅ 0 x
    exact (by simpa [norm_iteratedFDeriv_zero,weight] using h : ‖X (t,x)-x‖ ≤ H₀).trans
      (le_add_of_nonneg_right zero_le_one)
  have mapJets (n : ℕ) (hn : 0 < n) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
      ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r := by
    have upper (g : Space → Space) (hg : ContDiff ℝ ∞ g)
        (data : WeightedSpatialJets (5/4) R' A r H₀ (fun y => g y-y)) :
        ‖iteratedFDeriv ℝ n g x‖ ≤ H*weight n A r :=
      (norm_spatial_derivative_of_displacement g hg hn x).trans
        ((add_le_add (data.pointwise_unweighted h₅ n x) (weightOne n)).trans_eq (by unfold H; ring))
    exact ⟨upper _ (diffX t) (X₀ t),upper _ (diffY t) (Y₀ t)⟩
  have phase (t : I) (x : Space) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fun y => v (t,y)) x‖ ≤ H*weight n A r ∧
      ‖iteratedFDeriv ℝ n (fun y => c (t,y)) x‖ ≤ H*weight n A r := by
    let G (x : Space) := flowSoundField child.flow (t,x)
    let P := WithLp.fstL 2 ℝ ℝ Space
    let Q := WithLp.sndL 2 ℝ ℝ Space
    have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by
      simpa only [P,WithLp.fstL_apply,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y
    have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun y => by
      simpa only [Q,WithLp.sndL_apply,one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y
    have fields : ContDiff ℝ ∞ (fun y => (v (t,y),c (t,y))) :=
      hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
    have hG : ContDiff ℝ ∞ G := energyPairMap.contDiff.comp
      ((fields.snd.sub contDiff_const).prodMk fields.fst)
    have cap (m : ℕ) : ‖iteratedFDeriv ℝ m G x‖ ≤ H₀*weight m A r := by
      have h : WeightedSpatialJets (5/4) R' A r H₀ G := by
        simpa only [iteratedDerivWithin_zero] using state t 0 (by decide)
      exact h.pointwise_unweighted h₅ m x
    have hc : (fun y => c (t,y)) = fun y => 1+(P ∘ G) y := funext fun y =>
      (flowSoundField_fst child.flow (t,y)).symm
    have top : (n:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    have raw (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (proj : AcousticFibre →L[ℝ] E) (projBound : ‖proj‖ ≤ 1) :
        ‖iteratedFDeriv ℝ n (proj ∘ G) x‖ ≤ H₀*weight n A r :=
      (proj.norm_iteratedFDeriv_comp_left hG.contDiffAt top).trans
        ((mul_le_of_le_one_left (norm_nonneg _) projBound).trans (cap n))
    have hUp : H₀*weight n A r ≤ H*weight n A r :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans (weightOne n))
    refine ⟨(raw Space Q hQ).trans hUp,?_⟩
    have first := raw ℝ P hP
    rw [hc]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero] at first ⊢
      have hOne : ‖(1:ℝ)‖ ≤ weight 0 A r := by simpa only [norm_one] using weightOne 0
      exact (norm_add_le 1 ((P ∘ G) x)).trans
        ((add_le_add hOne first).trans_eq (by unfold H; ring))
    | succ n =>
      have smooth : ContDiffAt ℝ (n+1) (P ∘ G) x := (P.contDiff.comp hG).contDiffAt.of_le top
      change ‖iteratedFDeriv ℝ (n+1) ((fun _ => (1:ℝ)) + P ∘ G) x‖ ≤ _
      rw [iteratedFDeriv_add_apply contDiffAt_const smooth]
      have hZero : iteratedFDeriv ℝ (n+1) (fun _ : Space => (1:ℝ)) x = 0 := by
        rw [iteratedFDeriv_const_of_ne (show n+1 ≠ 0 by omega),Pi.zero_apply]
      change ‖iteratedFDeriv ℝ (n+1) (fun _ : Space => (1:ℝ)) x+
        iteratedFDeriv ℝ (n+1) (P ∘ G) x‖ ≤ _
      rw [hZero,zero_add]
      exact first.trans hUp
  have boundV : ProfileMixedJetBound T v 0 A r H :=
    profileMixedJetBound_zero_iff.mpr fun t x n => (phase t x n).1
  have boundC : ProfileMixedJetBound T c 0 A r H :=
    profileMixedJetBound_zero_iff.mpr fun t x n => (phase t x n).2
  have residual : EqOn (soundResidual v c) 0 (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := by
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
    intro p hp
    have smooth := ((hSmooth.mono hOS).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have h := soundJetResidualWithin_zero_of_exact_parent hT le_rfl hSol hSmooth (hOS hp)
    change soundJetResidual (v p,c p)
      (fderivWithin ℝ (fun w => (v w,c w)) S p) = 0 at h
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hp) hOS)] at h
    have dv : DifferentiableAt ℝ v p := smooth.fst
    have dc : DifferentiableAt ℝ c p := smooth.snd
    exact (soundJetResidual_eq_soundResidual dv dc).symm.trans h
  obtain ⟨D,ρ,a,L,hD,hρ,ha,hL,Lcost,jets⟩ := build hT hH hr hA X Y v c hX hY hSmooth.fst hSmooth.snd
    regular.path_rate (fun t x => (Φ t).symm_apply_apply x) (fun t x => (Φ t).apply_symm_apply x)
    residual mapJets boundV boundC
  have hΔ : 0 ≤ Cnext*(outerFastScale z 2)^(7/16:ℝ) :=
    (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr)) hA).trans paid
  have hB : 1 ≤ B := le_add_of_nonneg_right hΔ
  have hlog : Real.log H ≤ 1+Real.log H₀ := by
    have h := Real.log_le_log (zero_lt_one.trans_le hH) (show H ≤ 2*H₀ by unfold H; linarith)
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hH₀).ne'] at h
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have cost : Real.log H+Real.log r+A ≤ B := by unfold B; linarith only [hlog,paid]
  refine ⟨H,r,A,hH,hr,hA,cost.trans ?_,move,mapJets,D,ρ,a,L,hD,hρ,ha,hL,Lcost.trans ?_,jets⟩
  · exact le_mul_of_one_le_left (zero_le_one.trans hB) (by linarith only [hC₁])
  · have hCost : 1+Real.log H+Real.log r+A ≤ 2*B := by linarith only [cost,hB]
    calc
      _ ≤ C₁*(2*B) := mul_le_mul_of_nonneg_left hCost hC₁.le
      _ ≤ (2+2*C₁)*B := by nlinarith only [zero_le_one.trans hB]

theorem exists_second_packet_lagrangian_total_jet_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    1 ≤ R' →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ →
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let X (p : SpaceTime) := Φ p.1 p.2
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    let v := Function.uncurry child.flow.v
    let c (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let B := 1+Cnext*(outerFastScale z 2)^(7/16:ℝ)
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*B ∧
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ H) ∧
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
        ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r) ∧
      ∃ D ρ a L : ℝ, 1 ≤ D ∧ 1 ≤ ρ ∧ 0 ≤ a ∧ 1 ≤ L ∧
        Real.log D+Real.log ρ+a+Real.log L ≤ C*B ∧
        ∀ N, let cost j := D*profileTimeFactor L j
          ProfileTotalJetBound T (velocityJacobian X) N 0 a ρ cost ∧
          ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a ρ cost ∧
          ProfileTotalJetBound T (v ∘ flowLift X) N 0 a ρ cost ∧
          ProfileTotalJetBound T (c ∘ flowLift X) N 0 a ρ cost := by
  obtain ⟨C,hC,make⟩ := exists_centered_packet_lagrangian_total_jet_cost
  refine ⟨C,hC,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ R' child Φ hR window center
  exact make hR window center.profile_particles

end ChaplyginBlowup.Seed
