import ChaplyginBlowup.OuterSeedPhysicalResidualFirstJet
import ChaplyginBlowup.OuterSeedMassReserveFromMixedGrades

/-! The same representative supplies the physical velocity Jacobian, mass
residual and differentiated momentum residual in the Jacobi coefficient. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.closed_velocity_jacobian_polynomial
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) (N q : ℕ) :
    ∃ k : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, 1 ≤ b → (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ G : SpaceTime → SoundState, EqOn G U S → ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
      ‖velocityJacobian (fun z => (G z).fst) (t,x)‖ ≤ X^k := by
  obtain ⟨H,hH,parent⟩ := PreparedFiniteSeedHistory.parent_phase_slice_c1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let I := Finset.Icc 1 N
  let k₀ := 3*q+8
  let B₀ := max 1 B
  obtain ⟨k,pay⟩ := (HasSeedScalePowerBound.const H).add
    (((HasSeedScalePowerBound.const (I.card:ℝ)).mul (HasSeedScalePowerBound.const B₀)).mul
      (HasSeedScalePowerBound.coordinate.pow k₀))
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht hm hu hf w φ m a P₂ V K hist b hb grades S W U G agree t x
  have fp := zero_lt_one.trans_le hf
  have xp := zero_lt_two.trans_le hx
  have tp := div_pos ht hm
  have data := hist
  obtain ⟨_,_,_,_,_,_,_,sp,_,_,_,_,geo,_,_,_,_,_,_,_,_,_,normal,_,_,_,reg,_⟩ := data
  let p₀ (u : Space × ℝ) := W (t,u.1)
  let liftX := ContinuousLinearMap.inl ℝ Space ℝ
  let xv (y : Space) := W (t,y)
  let Γ (y : Space) := (y,freq*φ (t,y))
  let J := (ContinuousLinearMap.id ℝ Space).prod (freq • fderiv ℝ (fun y => φ (t,y)) x)
  let f (j : ℕ) (p : Space × ℝ) := V j ((t,p.1),p.2)
  let d (j : ℕ) := (freq⁻¹)^j
  let Hj (j : ℕ) := d j • (fderiv ℝ (f j) (Γ x)).comp J
  have base := parent ht hm hu hist t
  have derivative := (base.1.differentiable (by simp) (x,(0:ℝ))).hasFDerivAt.comp x liftX.hasFDerivAt
  have Db : HasFDerivAt xv ((fderiv ℝ p₀ (x,0)).comp liftX) x := derivative
  have bc : ‖(fderiv ℝ p₀ (x,0)).comp liftX‖ ≤ H := by
    apply ((fderiv ℝ p₀ (x,0)).opNorm_comp_le liftX).trans
    exact (mul_le_mul (base.2.2.2 (x,0)).1.2 (ContinuousLinearMap.norm_inl_le_one ..) (norm_nonneg _) (zero_le_one.trans hH)).trans_eq (mul_one _)
  have hs : ContDiff ℝ ∞ (fun y : Space => φ (t,y)) := contDiffOn_univ.mp
    (sp.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ _⟩))
  have gd : HasFDerivAt Γ J x := (hasFDerivAt_id x).prodMk ((hs.differentiable (by simp) _).hasFDerivAt.const_smul freq)
  have mB : ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B := by
    rw [← (toDual ℝ Space).symm.norm_map]
    change ‖gradient (fun y : Space => φ (t,y)) x‖ ≤ B
    rw [← (geo (t,x) ⟨t.property,mem_univ _⟩).1]
    simpa [orderedDerivative] using (normal t).1 [] x
  have B₁ : 1 ≤ B₀ := le_max_left _ _
  have budget : ‖J‖ ≤ freq*B₀ := by
    rw [show ‖J‖ = _ from opNorm_prod ..]
    apply max_le (norm_id_le.trans (one_le_mul_of_one_le_of_one_le hf B₁))
    rw [norm_smul,Real.norm_of_nonneg fp.le]
    exact mul_le_mul_of_nonneg_left (mB.trans (le_max_right _ _)) fp.le
  have field (j : ℕ) (hj : j ∈ I) :=
    (grades j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).closed_state_spatial_angle
      tp hx hm.le hu hb t (reg j hj).1
  have term (j : ℕ) (hj : j ∈ I) : HasFDerivAt (fun y => d j • f j (Γ y)) (Hj j) x :=
    ((((field j hj).1.differentiable (by simp) _).hasFDerivAt.comp x gd).const_smul (d j))
  have rep : (fun y => G (t,y)) = fun y => xv y+∑ j ∈ I, d j • f j (Γ y) :=
    funext fun y => agree (show ((t:ℝ),y) ∈ S from ⟨t.property,mem_univ _⟩)
  have dg : HasFDerivAt (fun y => G (t,y)) ((fderiv ℝ p₀ (x,0)).comp liftX+∑ j ∈ I,Hj j) x :=
    rep ▸ Db.add (HasFDerivAt.fun_sum term)
  have pj : ‖velocityJacobian (fun z => (G z).fst) (t,x)‖ ≤ H+∑ j ∈ I, ‖Hj j‖ := by
    change ‖fderiv ℝ (fun y => (G (t,y)).fst) x‖ ≤ _
    rw [dg.fst.fderiv]
    apply ((ContinuousLinearMap.fst ℝ Space ℝ).opNorm_comp_le _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
    exact (norm_add_le _ _).trans (add_le_add bc (norm_sum_le _ _))
  have limit (j : ℕ) (hj : j ∈ I) : ‖Hj j‖ ≤ B₀*X^k₀ := by
    have dc : d j ≤ freq⁻¹ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr fp.le) (inv_le_one_of_one_le₀ hf) (Finset.mem_Icc.mp hj).1
    have grad : ‖fderiv ℝ (f j) (Γ x)‖ ≤ X^k₀ := ((field j hj).2 (Γ x)).2.trans
      (mul_le_of_le_one_left (pow_nonneg xp.le _) hu)
    rw [show ‖Hj j‖ = d j*‖(fderiv ℝ (f j) (Γ x)).comp J‖ by
      dsimp only [Hj]
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr fp.le) _)]]
    exact (mul_le_mul dc (((fderiv ℝ (f j) (Γ x)).opNorm_comp_le J).trans
      (mul_le_mul grad budget (norm_nonneg _) (pow_nonneg xp.le _))) (norm_nonneg _) (inv_nonneg.mpr fp.le)).trans_eq (by field_simp)
  apply pj.trans
  apply (add_le_add_right (Finset.sum_le_sum limit) H).trans
  simpa [mul_assoc] using (le_abs_self _).trans (pay X hx)

end ChaplyginBlowup.Seed
