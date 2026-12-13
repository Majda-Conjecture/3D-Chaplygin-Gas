import ChaplyginBlowup.SeedPreparedParticleMapsForPhase
import ChaplyginBlowup.SeedPreparedRayFromCoefficients
import ChaplyginBlowup.OuterSeedParentPhaseFirstJets
import ChaplyginBlowup.RayHistoryAmplitudeBound

/-! Transport preserves the height and narrow spatial radius of the
leading amplitude on any previously selected physical seed history. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray

private theorem seed_path_norm_le {T L : ℝ} {p q : ℝ → Space}
    (path : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (q t) (Icc 0 T) t)
    (bound : ∀ t ∈ Ico 0 T, ‖q t‖ ≤ L*‖p t‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖p t‖ ≤ ‖p 0‖*Real.exp (L*t) := by
  have g := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (path s hs).continuousWithinAt)
    (fun s hs => (path s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (le_refl ‖p 0‖) (fun s hs => (bound s hs).trans_eq (add_zero _).symm) t ht
  simpa only [gronwallBound_ε0,sub_zero] using g

theorem PreparedFiniteSeedHistory.narrow_transported_amplitude
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X τ μ : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 1 → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ}, 2 ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ t ∈ Icc (0:ℝ) (τ/μ), ∀ x : Space,
      ‖a (t,x)‖ ≤ C*(μ*(X^10)⁻¹) ∧ (C*(X^1000)⁻¹ < ‖x‖ → a (t,x) = 0) := by
  obtain ⟨H,D,hH,hD,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let L := 3*H*D
  have lp : 0 ≤ L := by dsimp only [L]; positivity
  let C := Real.exp L
  have c1 : 1 ≤ C := Real.one_le_exp lp
  refine ⟨C,c1,?_⟩
  intro X τ μ hx hτ τ1 hm hu N hN w φ m a P₂ V K data t ht x
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let v (z : SpaceTime) := w.v z.1 z.2
  have xp := zero_lt_two.trans_le hx
  obtain ⟨F,Y,_,_,inverse,initial,ode,_,sym⟩ := data.particle_maps_for_its_phase hx hτ hm
  obtain ⟨initialA,ray⟩ := data.first_ray_from_coefficients hx hτ hm hN
  have deri := velocity hτ hm hu data
  obtain ⟨_,_,_,_,_,_,smooth,_,_,sa,_⟩ := data
  have dv (s : ℝ) (hs : s ∈ I) (y : Space) : ‖fderiv ℝ (w.v s) y‖ ≤ L*μ := by
    have g := deri (⟨s,hs⟩ : Icc (0:ℝ) (τ/μ)) 0 le_rfl
    apply (opNorm_le_sum_axis _).trans
    calc
      _ ≤ ∑ _i : Fin 3, H*μ*D := Finset.sum_le_sum fun i _ => by
        simpa [orderedDerivativeWithin,orderedDerivative,directional] using g [i] y
      _ = L*μ := by simp [L]; ring
  have vel (s : ℝ) (hs : s ∈ Ico (0:ℝ) T) (y : Space) : ‖w.v s y‖ ≤ L*μ*‖y‖ := by
    have h0 : w.v s 0 = 0 := by
      have h : w.v s 0 = -w.v s 0 := by simpa only [neg_zero] using (sym s hs).1 (0:Space)
      have twice : (2:ℝ) • w.v s 0 = 0 := by
        rw [two_smul]
        nth_rw 1 [h]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp twice).resolve_left two_ne_zero
    have ss : ContDiff ℝ ∞ (w.v s) := contDiffOn_univ.mp
      (smooth.fst.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y _ => ⟨Ico_subset_Icc_self hs,mem_univ y⟩))
    have mean := Convex.norm_image_sub_le_of_norm_fderiv_le (s := (univ : Set Space))
      (fun y _ => ss.differentiable (by simp) y) (fun y _ => dv s (Ico_subset_Icc_self hs) y)
      convex_univ (mem_univ 0) (mem_univ y)
    simpa only [h0,sub_zero] using mean
  let y := Y (t,x)
  let p (s : ℝ) := F (s,y)
  let Z (s : ℝ) : SpaceTime := (s,p s)
  have p0 : p 0 = y := initial y
  have pt : p t = x := (inverse t x).2
  have zmap : MapsTo Z I S := fun _ hs => ⟨hs,mem_univ _⟩
  have rate (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun u => a (Z u))
      (amplitudeRhs (fderiv ℝ (w.v s) (p s)) (m (Z s)) (a (Z s))) I s := by
    have r := ((sa.differentiableOn (by simp) _ (zmap hs)).hasFDerivWithinAt).comp_hasDerivWithinAt s
      ((hasDerivWithinAt_id s I).prodMk (ode s hs y)) zmap
    exact r.congr_deriv (ray _ (zmap hs)).2
  have arate (s : ℝ) (hs : s ∈ Ico 0 T) :
      ‖amplitudeRhs (fderiv ℝ (w.v s) (p s)) (m (Z s)) (a (Z s))‖ ≤ L*μ*‖a (Z s)‖ := by
    rw [amplitudeRhs_norm]
    exact (fderiv ℝ (w.v s) (p s)).le_of_opNorm_le (dv s (Ico_subset_Icc_self hs) _) _
  have expo : Real.exp ((L*μ)*t) ≤ C := by
    apply Real.exp_le_exp.mpr
    have μt : μ*t ≤ 1 := ((le_div_iff₀ hm).mp ht.2).trans τ1 |>.trans' (le_of_eq (mul_comm μ t))
    simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left μt lp
  have amp := seed_path_norm_le rate arate ht
  have pos := seed_path_norm_le (fun s hs => ode s hs y) (fun s hs => vel s hs (p s)) ht
  change ‖p t‖ ≤ ‖p 0‖ * _ at pos
  change ‖a (t,p t)‖ ≤ ‖a (0,p 0)‖ * _ at amp
  rw [p0,pt] at pos amp
  have a0 : ‖a (0,y)‖ ≤ μ*(X^10)⁻¹ := by
    rw [initialA,norm_smul,Real.norm_of_nonneg (mul_nonneg (by positivity) (SpatialCutoff.cutoff_range _).1)]
    simpa [axis] using mul_le_of_le_one_right (by positivity : 0 ≤ μ*(X^10)⁻¹) (SpatialCutoff.cutoff_range _).2
  refine ⟨amp.trans ((mul_le_mul a0 expo (Real.exp_nonneg _) (by positivity)).trans_eq (mul_comm _ _)),?_⟩
  intro beyond
  have large : (X^1000)⁻¹ < ‖y‖ := by
    by_contra! back
    apply beyond.not_ge
    exact pos.trans ((mul_le_mul back expo (Real.exp_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
  have cutoff : SpatialCutoff.χ₀ (X^1000 • y) = 0 := by
    apply SpatialCutoff.cutoff_zero
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg xp.le _)]
    have positive := (mul_lt_mul_of_pos_left large (pow_pos xp 1000))
    rw [mul_inv_cancel₀ (pow_ne_zero _ xp.ne')] at positive
    exact (by norm_num : (3/8:ℝ) ≤ 1).trans positive.le
  apply norm_le_zero_iff.mp
  simpa only [initialA,cutoff,mul_zero,zero_smul,norm_zero,zero_mul] using amp

end ChaplyginBlowup.Seed
