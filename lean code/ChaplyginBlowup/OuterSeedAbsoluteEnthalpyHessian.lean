import ChaplyginBlowup.OuterSeedPaidEnthalpyHessian
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! The parent sound's logarithmic derivative carries two actual Mach
factors. Adding its enthalpy Hessian to the signed packet difference gives
the full closed-slab upper bound in the seed curvature margin. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.parent_enthalpy_hessian_mach
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
      let c (y : Space) := (w.ρ t y)⁻¹
      ‖fderiv ℝ (gradient (fun y => (1-(c y)^2)/2)) x‖ ≤ C*μ^2 := by
  obtain ⟨H,D,hH,hD,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let L := lsmul ℝ ℝ (E := Space →L[ℝ] ℝ)
  let J := (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (‖-J‖*(‖L‖*H*(‖L‖*H*H)))*(3*(2*(2*D)))
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro X τ μ ht hm hu N w φ m a P₂ V K hist t x c
  let base (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
  let q (y : Space) := seedLogSoundGradient base (t,y)
  let e (y : Space) := (1-(c y)^2)/2
  have par := sound ht hm hu hist
  obtain ⟨_,_,_,_,_,_,sw,_⟩ := hist
  have cs : ContDiff ℝ ∞ c := contDiffOn_univ.mp (sw.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨t.property,mem_univ y⟩))
  have es : ContDiff ℝ ∞ e := (contDiff_const.sub (cs.pow 2)).div_const 2
  have cp (y : Space) : c y ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<2⁻¹).trans_le
    (par.1 (t,y) ⟨t.property,mem_univ y⟩).1)
  have qs : ContDiff ℝ ∞ q := (cs.inv cp).smul (cs.fderiv_right (m := ∞) (by simp))
  have cg : SpatialGevreySup c H D := by simpa [orderedDerivativeWithin,c] using ((par.2.2 t).2 0 le_rfl).1
  have qg : SpatialGevreySup q (H*μ^2) D := (par.2.2 t).1
  have cgrade := SpatialGevreySup.bilinear L cs qs hH.le (mul_nonneg hH.le (sq_nonneg _)) hD.le cg qg
  have cg₂ := spatialGevreySup_mono hH.le hD.le le_rfl (show D ≤ 2*D by linarith only [hD.le]) cg
  have reg : ContDiff ℝ ∞ (fun y => L (c y) (q y)) := cs.smul qs
  have full := SpatialGevreySup.bilinear L cs reg hH.le (by positivity) (by positivity) cg₂ cgrade
  have sf : ContDiff ℝ ∞ (fun y => L (c y) (L (c y) (q y))) := cs.smul reg
  have sharp := full.postcomp sf (-J)
  have eq : (-J) ∘ (fun y => L (c y) (L (c y) (q y))) = gradient e := by
    funext y
    have restore : c y • q y = fderiv ℝ c y := by
      change c y • ((c y)⁻¹ • fderiv ℝ c y) = _
      rw [smul_smul,mul_inv_cancel₀ (cp y),one_smul]
    change -(J (c y • (c y • q y))) = _
    rw [restore,map_smul,show gradient e y = -(c y) • gradient c y from
      enthalpy_gradient_of_soundSpeed (cs.differentiable (by simp) y),neg_smul]
    rfl
  rw [eq] at sharp
  have estimate := norm_iteratedFDeriv_le_of_spatialGevrey_bound (smooth_gradient es) sharp 1 x
  rw [norm_iteratedFDeriv_one] at estimate
  apply estimate.trans_eq
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one,C]
  ring

theorem PreparedFiniteSeedHistory.finite_enthalpy_hessian_seed_margin
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ N q : ℕ, 2 ≤ N → ∃ k : ℕ,
    ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 → X^k ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x e : Space),
      let c (y : Space) := (w.ρ t y)⁻¹
      let cfin (y : Space) := ((w.v t y,c y)+
        ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,y))).snd
      let hess := fderiv ℝ (gradient (fun y => (1-(cfin y)^2)/2)) x
      ⟪hess e,e⟫_ℝ ≤ (C*μ^2)*‖e‖^2 ∧ (τ/μ)^2*⟪hess e,e⟫_ℝ ≤ (C*τ^2)*‖e‖^2 := by
  obtain ⟨τ₀,C,pt,pc,paid⟩ := PreparedFiniteSeedHistory.finite_enthalpy_hessian_paid
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨Cp,pcp,parent⟩ := PreparedFiniteSeedHistory.parent_enthalpy_hessian_mach
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  refine ⟨τ₀,Cp+(2*C+1),pt,by positivity,?_⟩
  intro N q hN
  obtain ⟨k,gate⟩ := paid N q hN
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht short hm hu large w φ m a P₂ V K hist b grades t x e c cfin full
  let H := fderiv ℝ (gradient (fun y => (1-(c y)^2)/2)) x
  have h := (gate hx ht short hm hu large hist grades t x).2 e
  change ⟪(full-H) e,e⟫_ℝ ≤ ((2*C+1)*μ^2*(X^10)⁻¹)*‖e‖^2 at h
  have cap := parent ht hm hu hist t x
  have parentBound : ⟪H e,e⟫_ℝ ≤ (Cp*μ^2)*‖e‖^2 := calc
    _ ≤ |⟪H e,e⟫_ℝ| := le_abs_self _
    _ ≤ ‖H e‖*‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ (Cp*μ^2*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right (H.le_of_opNorm_le cap _) (norm_nonneg _)
    _ = _ := by ring
  have small : (X^10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hx))
  have loss : (2*C+1)*μ^2*(X^10)⁻¹ ≤ (2*C+1)*μ^2 := mul_le_of_le_one_right (by positivity) small
  have step := h.trans (mul_le_mul_of_nonneg_right loss (sq_nonneg _))
  rw [sub_apply,inner_sub_left] at step
  have bound : ⟪full e,e⟫_ℝ ≤ (Cp+(2*C+1))*μ^2*‖e‖^2 := by linarith only [step,parentBound]
  refine ⟨bound,(mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_⟩
  field_simp

end ChaplyginBlowup.Seed
