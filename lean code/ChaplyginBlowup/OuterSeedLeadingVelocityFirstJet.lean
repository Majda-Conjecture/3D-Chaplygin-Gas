import ChaplyginBlowup.OuterSeedParentPhaseFirstJets
import ChaplyginBlowup.AngleEstimate

/-! The actual first packet has a fixed polynomial first-jet cost. The
cutoff does not enter the exponent. Only the initial threshold absorbs
the constants in the two amplitude grades of a prepared history. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

private theorem embedding_factor {b y : ℝ} (hb : 0 ≤ b) (hy : 1 ≤ y) :
    1+8*(b*y)+(4*(b*y))^2*4 ≤ (1+8*b+(4*b)^2*4)*y^2 := by
  have ys := one_le_pow₀ (n := 2) hy
  have yy := le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0)
  nlinarith only [ys,mul_le_mul_of_nonneg_left yy (show 0 ≤ 8*b by positivity)]

set_option maxHeartbeats 950000 in
/-- Above the stated scale threshold, every prepared history and every
angle have the same first-profile exponent 3011. -/
theorem PreparedFiniteSeedHistory.leading_velocity_first_jet
    {A Q At Qt : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hAt : 0 < At) (hQt : 0 < Qt) :
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧ ∀ {X τ μ speed B R P r M Mt : ℝ}, Xmin ≤ X →
    0 < τ → 0 < μ → μ ≤ 1 → ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ}
      {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    ∀ z ∈ O, ∀ θ : ℝ, ‖fderivWithin ℝ (V 1) (S ×ˢ (univ : Set ℝ)) (z,θ)‖ ≤ μ*X^3011 := by
  obtain ⟨D,hD,embed⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  obtain ⟨E,hE,angle⟩ := exists_profile_constant
  let B (b a : ℝ) := D*(1+8*b+(4*b)^2*4)*a
  let b := B Q A
  let bt := B Qt At
  let d := bt+3*(b*(4*Q))
  let C := E*d+E^2*b
  refine ⟨max 2 C,le_max_left _ _,?_⟩
  intro X τ μ speed Bn R P r M Mt hx ht hm hu N w φ m a P₂ V K data S O z hz θ
  have x2 := (le_max_left _ _).trans hx
  have x1 := one_le_two.trans x2
  have x0 := zero_le_one.trans x1
  have e0 := zero_le_one.trans hE
  have b0 : 0 ≤ b := by dsimp [b,B]; positivity
  have bt0 : 0 ≤ bt := by dsimp [bt,B]; positivity
  have d0 : 0 ≤ d := by dsimp only [d]; positivity
  let Y := X^1000
  have Y1 : 1 ≤ Y := one_le_pow₀ x1
  have Y0 := zero_le_one.trans Y1
  let t : Icc (0:ℝ) (τ/μ) := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
  have raw := data
  obtain ⟨_,_,_,_,_,_,_,_,_,sa,_,_,_,_,_,_,_,_,first,_,_,_,amplitude,_⟩ := raw
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (div_pos ht hm)).prod uniqueDiffOn_univ
  have Snh : S ∈ nhds z := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have Ωnh : S ×ˢ (univ : Set ℝ) ∈ nhds (z,θ) := prod_mem_nhds Snh Filter.univ_mem
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : SpaceTime → F} (h : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun y : Space => f (t,y)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have av := embed (mul_nonneg hA.le hm.le) (mul_nonneg hQ.le Y0) (slice sa) (amplitude t).2.1
  have atime := embed (mul_nonneg (mul_nonneg hAt.le Y0) (sq_nonneg μ)) (mul_nonneg hQt.le Y0)
    (slice ((sa.fderivWithin unique (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((1,0):SpaceTime)))))
    (amplitude t).2.2
  have avc : D*(1+8*(Q*Y)+(4*(Q*Y))^2*4)*(A*μ) ≤ b*μ*Y^2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (embedding_factor hQ.le Y1) hD.le)
      (mul_nonneg hA.le hm.le)).trans_eq (by dsimp only [b,B]; ring)
  have atc : D*(1+8*(Qt*Y)+(4*(Qt*Y))^2*4)*(At*Y*μ^2) ≤ bt*μ*Y^3 := calc
    _ ≤ D*((1+8*Qt+(4*Qt)^2*4)*Y^2)*(At*Y*μ^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (embedding_factor hQt.le Y1) hD.le) (by positivity)
    _ = bt*μ^2*Y^3 := by dsimp only [bt,B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa only [sq] using mul_le_of_le_one_right hm.le hu : μ^2 ≤ μ) bt0) (pow_nonneg Y0 _)
  have value : ‖a z‖ ≤ b*μ*Y^2 := (show ‖a z‖ ≤ _ by simpa [t,orderedDerivative,orderedDerivativeWithin] using av [] z.2).trans avc
  have timeCap : ‖fderivWithin ℝ a S z (1,0)‖ ≤ bt*μ*Y^3 :=
    (show ‖fderivWithin ℝ a S z (1,0)‖ ≤ _ by simpa [t,orderedDerivative,orderedDerivativeWithin] using atime [] z.2).trans atc
  have ax (i : Fin 3) : ‖fderiv ℝ (fun x => a (z.1,x)) z.2 (axis i)‖ ≤ (b*(4*Q))*μ*Y^3 :=
    (show ‖fderiv ℝ (fun x => a (z.1,x)) z.2 (axis i)‖ ≤ _ by
      simpa [t,orderedDerivative,orderedDerivativeWithin,directional] using av [i] z.2).trans
      ((mul_le_mul_of_nonneg_right avc (show 0 ≤ 4*(Q*Y) by positivity)).trans_eq (by ring))
  let J := (fderivWithin ℝ a S z).comp (inr ℝ ℝ Space)
  have space : ‖J‖ ≤ 3*((b*(4*Q))*μ*Y^3) := by
    rw [show J = fderiv ℝ (fun x => a (z.1,x)) z.2 from
      (fderiv_spaceSlice (sa.differentiableOn (by simp)) t.property z.2).symm]
    exact (opNorm_le_sum_axis _).trans ((Finset.sum_le_sum (fun i _ => ax i)).trans_eq (by simp))
  have Da : ‖fderivWithin ℝ a S z‖ ≤ d*μ*Y^3 := by
    apply opNorm_le_bound _ (by positivity)
    intro y
    have form : y = y.1 • ((1,0):SpaceTime)+(0,y.2) := by ext <;> simp
    have e : (fderivWithin ℝ a S z) y = y.1 • (fderivWithin ℝ a S z) (1,0)+J y.2 := by
      conv_lhs => rw [form,map_add,map_smul]
      rfl
    rw [e]
    have left := mul_le_mul (norm_fst_le y) timeCap (norm_nonneg _) (norm_nonneg _)
    have right := (J.le_opNorm y.2).trans (mul_le_mul space (norm_snd_le y) (norm_nonneg _) (by positivity))
    rw [← norm_smul] at left
    exact (norm_add_le _ _).trans ((add_le_add left right).trans_eq (by dsimp only [d]; ring))
  rw [fderivWithin_of_mem_nhds Snh] at Da
  let f := profile (angularWidth X)
  have nu : 0 < angularWidth X := inv_pos.mpr (pow_pos (zero_lt_two.trans_le x2) _)
  have nu1 : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ x1)
  have vθ : |f θ| ≤ E := by simpa [f] using angle _ nu nu1 0 θ
  have dθ : |deriv f θ| ≤ E^2*X^1010 := by simpa [f,angularWidth] using angle _ nu nu1 1 θ
  have dg := ((profile_smooth nu nu1).differentiable (by simp) θ).hasDerivAt.comp_hasFDerivAt
    (z,θ) (hasFDerivAt_snd (p := (z,θ)) (𝕜 := ℝ))
  have da := ((sa.contDiffAt Snh).differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.fst) (z,θ) (hasFDerivAt_fst (p := (z,θ)) (𝕜 := ℝ))
  have product := (dg.smul da).prodMk (hasFDerivAt_const (0:ℝ) (z,θ))
  simp only [Pi.smul_apply',Function.comp_apply] at product
  let Kvel := f θ • (fderiv ℝ a z).comp (fst ℝ SpaceTime ℝ) +
    (deriv f θ • snd ℝ SpaceTime ℝ).smulRight (a z)
  have eq : fderivWithin ℝ (V 1) (S ×ˢ (univ : Set ℝ)) (z,θ) =
      Kvel.prod (0 : SpaceTime × ℝ →L[ℝ] ℝ) := by
    rw [fderivWithin_of_mem_nhds Ωnh,first]
    exact product.fderiv
  rw [eq,opNorm_prod]
  apply norm_prod_le_iff.mpr
  refine ⟨?_,by simpa only [norm_zero] using mul_nonneg hm.le (pow_nonneg x0 _)⟩
  dsimp only [Kvel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smulRight_apply]
  have da' := ((fderiv ℝ a z).opNorm_comp_le (fst ℝ SpaceTime ℝ)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans Da)
  have dg' : ‖deriv f θ • snd ℝ SpaceTime ℝ‖ ≤ E^2*X^1010 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans dθ
  have left := mul_le_mul vθ da' (norm_nonneg _) e0
  have right := mul_le_mul dg' value (norm_nonneg _) (mul_nonneg (sq_nonneg _) (pow_nonneg x0 _))
  apply (add_le_add left right).trans
  have slow : Y^3 ≤ X^3010 := by
    change (X^1000)^3 ≤ _
    rw [← pow_mul]
    exact pow_le_pow_right₀ x1 (by decide)
  have fast : X^1010*Y^2 = X^3010 := by change X^1010*(X^1000)^2 = _; rw [← pow_mul,← pow_add]
  have lift := mul_le_mul_of_nonneg_left slow (show 0 ≤ E*d*μ by positivity)
  calc
    _ = E*d*μ*Y^3 + (E^2*b*μ)*(X^1010*Y^2) := by ring
    _ ≤ E*d*μ*X^3010 + (E^2*b*μ)*X^3010 := add_le_add lift (by rw [fast])
    _ = (E*d+E^2*b)*μ*X^3010 := by ring
    _ ≤ X*μ*X^3010 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right 2 C).trans hx) hm.le) (pow_nonneg x0 _)
    _ = μ*X^3011 := by rw [show (3011:ℕ) = 3010+1 from rfl,pow_succ]; ring

end ChaplyginBlowup.Seed
