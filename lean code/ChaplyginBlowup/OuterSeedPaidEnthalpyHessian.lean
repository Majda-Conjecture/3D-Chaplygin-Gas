import ChaplyginBlowup.OuterSeedActualFiniteSoundRemainders
import ChaplyginBlowup.OuterSeedActualEnthalpyHessianSplit
import ChaplyginBlowup.SeedPreparedSoundAllTime

/-! On the actual seed phase graph, the full operator remainder gains an
inverse frequency after the signed rank-one Hessian is removed. Choosing the
frequency after the finite profile order leaves the original scale X⁻¹⁰. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.finite_enthalpy_hessian_paid
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ N q : ℕ, 2 ≤ N → ∃ k : ℕ,
    ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 → X^k ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
      let c (y : Space) := (w.ρ t y)⁻¹
      let cfin (y : Space) := ((w.v t y,c y)+
        ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,y))).snd
      let hess (f : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(f y)^2)/2)) x
      let s := ⟪m (t,x),fderiv ℝ (w.v t) x (a (t,x))⟫_ℝ
      let leading := leadingPacketEnthalpyHessian (m (t,x)) s (deriv (profile (angularWidth X)) (freq*φ (t,x)))
      ‖hess cfin-hess c-leading‖ ≤ μ^2*(X^10)⁻¹ ∧
        ∀ e : Space, ⟪(hess cfin-hess c) e,e⟫_ℝ ≤ ((2*C+1)*μ^2*(X^10)⁻¹)*‖e‖^2 := by
  obtain ⟨τ₀,C,pt,pc,ray⟩ := PreparedFiniteSeedHistory.transported_ray_strength_on_short_slab
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨H,D,hH,hD,sounds⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let G := H*(3*D)
  let D₂ := H*(3*D)^2*4
  have g₀ : 0 ≤ G := by dsimp only [G]; positivity
  have d₀ : 0 ≤ D₂ := by dsimp only [D₂]; positivity
  refine ⟨τ₀,C,pt,pc,?_⟩
  intro N q hN
  obtain ⟨p,perturb⟩ := PreparedFiniteSeedHistory.finite_sound_remainders_spatial_bounds
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) (r := r) (M := M) (Mt := Mt) hB hR.le N q hN
  obtain ⟨v,nonleading⟩ := PreparedFiniteSeedHistory.second_sound_remainder_frequency_bound
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) (r := r) (M := M) (Mt := Mt) q
  let cost (X : ℝ) := 2*(X^v+X^p)+X^p*(D₂+X^p)+X^p*G+(G+X^p)*X^p
  have poly : HasSeedScalePowerBound cost := by
    dsimp only [cost]
    repeat' first | apply HasSeedScalePowerBound.add | apply HasSeedScalePowerBound.mul
                  | exact HasSeedScalePowerBound.const _ | exact HasSeedScalePowerBound.coordinate.pow _
  obtain ⟨k,pay⟩ := poly.mul (HasSeedScalePowerBound.coordinate.pow 10)
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht short hm hu large w φ m a P₂ V K hist b grades t x c cfin hess s leading
  let T := τ/μ
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Z := μ^2*X^p
  let δ := cfin-c
  let rest (y : Space) := (freq^2)⁻¹*((V 2 ((t,y),0)).snd-(P₂ ((t,y),0)).snd)+
      ∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^j*(V j (phaseGraph freq φ (t,y))).snd
  let phase (y : Space) := φ (t,y)
  let coeff (y : Space) := 2*⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ/(c y*‖m (t,y)‖^2)
  let W := secondSoundProfileHessianRemainder freq coeff phase (normalizedPrimitive period (profile (angularWidth X))) x
  have xp := zero_lt_two.trans_le hx
  have freq1 := (one_le_pow₀ (one_le_two.trans hx)).trans large
  have fp := zero_lt_one.trans_le freq1
  have Tpos : 0 < T := div_pos ht hm
  have Z₀ : 0 ≤ Z := mul_nonneg (sq_nonneg _) (pow_nonneg xp.le _)
  have zcap : Z ≤ X^p := mul_le_of_le_one_left (pow_nonneg xp.le _) (pow_le_one₀ hm.le hu)
  obtain ⟨sd,value,gradδ,hδ,hrst⟩ := perturb hx Tpos freq1 hist grades t x
  change ContDiff ℝ ∞ δ at sd
  change |δ x| ≤ Z/freq^2 at value
  change ‖gradient δ x‖ ≤ Z/freq at gradδ
  change ‖fderiv ℝ (gradient δ) x‖ ≤ Z at hδ
  change ‖fderiv ℝ (gradient rest) x‖ ≤ Z/freq at hrst
  have gδ : ‖gradient δ x‖ ≤ X^p := gradδ.trans ((div_le_self Z₀ freq1).trans zcap)
  have vδ : |δ x| ≤ Z/freq := value.trans (div_le_div_of_nonneg_left Z₀ fp
    (by nlinarith only [mul_le_mul_of_nonneg_left freq1 fp.le]))
  have tail : ‖W‖ ≤ μ^2*X^v/freq := nonleading hx Tpos freq1 hN hist (grades 2 (by decide) hN) t x
  obtain ⟨_,_,_,_,_,_,sw,_⟩ := (show PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K from hist)
  have sc : ContDiff ℝ ∞ c := contDiffOn_univ.mp (sw.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨t.property,mem_univ y⟩))
  have parent := sounds ht hm hu hist
  have cr := parent.1 (t,x) ⟨t.property,mem_univ x⟩
  have absC : |c x| ≤ 2 := (abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 2⁻¹).trans cr.1)).le.trans cr.2
  have cg : SpatialGevreySup c H D := by simpa [orderedDerivativeWithin,c]
    using ((parent.2.2 t).2 0 le_rfl).1
  have dC := norm_iteratedFDeriv_le_of_spatialGevrey_bound sc cg
  have gC : ‖gradient c x‖ ≤ G := by
    rw [gradient,LinearIsometryEquiv.norm_map,← norm_iteratedFDeriv_one]
    simpa only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] using dC 1 x
  have hC : ‖fderiv ℝ (gradient c) x‖ ≤ D₂ := by
    apply (seed_scalar_hessian_le_second_derivative sc x).trans
    simpa only [show (((2:ℕ).factorial:ℝ)^2) = 4 by norm_num [Nat.factorial]] using dC 2 x
  have cf : cfin = c+δ := by funext y; change cfin y = c y+(cfin y-c y); abel
  have combined : ‖fderiv ℝ (gradient cfin) x‖ ≤ D₂+X^p := by
    rw [cf,gradient_add_of_differentiable (sc.differentiable (by simp)) (sd.differentiable (by simp)),
      fderiv_add ((smooth_gradient sc).differentiable (by simp) _) ((smooth_gradient sd).differentiable (by simp) _)]
    exact (norm_add_le _ _).trans (add_le_add hC (hδ.trans zcap))
  obtain ⟨_,E,eq,err⟩ := hist.actual_enthalpy_hessian_split hx hN ht hm fp t x
  change hess cfin-hess c = leading+E at eq
  change ‖E‖ ≤ |c x| *(‖W‖+‖fderiv ℝ (gradient rest) x‖)+|δ x| *‖fderiv ℝ (gradient cfin) x‖+
    ‖gradient δ x‖*‖gradient c x‖+‖gradient c x+gradient δ x‖*‖gradient δ x‖ at err
  have dsum := (norm_add_le (gradient c x) (gradient δ x)).trans (add_le_add gC gδ)
  have price : cost X/freq ≤ (X^10)⁻¹ := (div_le_iff₀ fp).2 (by
    rw [inv_mul_eq_div,le_div_iff₀ (pow_pos xp _)]
    exact ((le_abs_self _).trans (pay X hx)).trans large)
  have paid : ‖E‖ ≤ μ^2*(X^10)⁻¹ := by
    apply err.trans
    calc
      _ ≤ 2*(μ^2*X^v/freq+Z/freq)+(Z/freq)*(D₂+X^p)+(Z/freq)*G+(G+X^p)*(Z/freq) :=
        add_le_add (add_le_add (add_le_add (mul_le_mul absC (add_le_add tail hrst) (by positivity) (by norm_num))
          (mul_le_mul vδ combined (norm_nonneg _) (div_nonneg Z₀ fp.le)))
          (mul_le_mul gradδ gC (norm_nonneg _) (div_nonneg Z₀ fp.le)))
          (mul_le_mul dsum gradδ (norm_nonneg _) (add_nonneg g₀ (pow_nonneg xp.le _)))
      _ = μ^2*(cost X/freq) := by dsimp only [Z,cost]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left price (sq_nonneg _)
  refine ⟨(by rw [eq,add_sub_cancel_left]; exact paid),?_⟩
  intro e
  have one := (ray hx ht short hm hu hN hist t t.property x).2.2 (freq*φ (t,x)) e
  have two : ⟪E e,e⟫_ℝ ≤ (μ^2*(X^10)⁻¹)*‖e‖^2 := calc
    _ ≤ |⟪E e,e⟫_ℝ| := le_abs_self _
    _ ≤ ‖E e‖*‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ ((μ^2*(X^10)⁻¹)*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right (E.le_of_opNorm_le paid _) (norm_nonneg _)
    _ = _ := by ring
  rw [eq,add_apply,inner_add_left]
  exact (add_le_add one two).trans_eq (by ring)

end ChaplyginBlowup.Seed
