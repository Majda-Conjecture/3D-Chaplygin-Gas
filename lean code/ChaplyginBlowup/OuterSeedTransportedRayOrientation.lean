import ChaplyginBlowup.OuterSeedShortPhysicalJacobian
import ChaplyginBlowup.SeedPreparedParticleMapsForPhase
import ChaplyginBlowup.SeedPreparedRayFromCoefficients
import ChaplyginBlowup.RayHistoryAmplitudeBound
import ChaplyginBlowup.PacketCurvatureBound

/-! The packet strength is the signed scalar formed from the actual prepared
normal, physical velocity Jacobian, and transported cutoff amplitude. The
relative change of that amplitude along each trajectory is proportional to
its own initial magnitude, including for labels where the cutoff vanishes. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

private theorem relative_amplitude_along_path
    {T B : ℝ} (hB : 0 ≤ B) {p u : ℝ → Space}
    (der : ∀ s ∈ Icc 0 T, HasDerivWithinAt p (u s) (Icc 0 T) s)
    (rate : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ B*‖p s‖) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖p t‖ ≤ ‖p 0‖*Real.exp (B*T) ∧ ‖p t-p 0‖ ≤ (B*Real.exp (B*T)*t)*‖p 0‖ := by
  have val (s : ℝ) (hs : s ∈ Icc 0 T) : ‖p s‖ ≤ ‖p 0‖*Real.exp (B*T) := by
    have law := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun r hr => (der r hr).continuousWithinAt)
      (fun r hr => (der r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
      (le_refl ‖p 0‖) (fun r hr => (rate r (Ico_subset_Icc_self hr)).trans_eq (add_zero _).symm) s hs
    rw [gronwallBound_ε0,sub_zero] at law
    exact law.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB))
      (norm_nonneg _))
  have change := norm_image_sub_le_of_norm_deriv_le_segment' der
    (fun s hs => (rate s (Ico_subset_Icc_self hs)).trans (mul_le_mul_of_nonneg_left (val s (Ico_subset_Icc_self hs)) hB))
    t ht
  exact ⟨val t ht,(by simpa only [sub_zero] using change : ‖p t-p 0‖ ≤ (B*(‖p 0‖*Real.exp (B*T)))*t).trans_eq (by ring)⟩

set_option maxHeartbeats 1700000 in
theorem PreparedFiniteSeedHistory.transported_ray_strength_on_short_slab
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ {X τ μ : ℝ}, 2 ≤ X → 0 < τ → τ ≤ τ₀ →
    0 < μ → μ ≤ 1 → ∀ {N : ℕ}, 2 ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ}
      {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ t ∈ Icc (0:ℝ) (τ/μ), ∀ x : Space,
    let z := (t,x)
    let strength := ⟪m z,fderiv ℝ (w.v t) x (a z)⟫_ℝ
    0 ≤ strength ∧ strength ≤ C*μ^2*(X^10)⁻¹ ∧
      ∀ θ : ℝ, ∀ e : Space,
        ⟪leadingPacketEnthalpyHessian (m z) strength (deriv (Angle.profile (angularWidth X)) θ) e,e⟫_ℝ ≤
          (2*C*μ^2*(X^10)⁻¹)*‖e‖^2 := by
  obtain ⟨L,l1,close⟩ := PreparedFiniteSeedHistory.short_physical_jacobian_and_normal
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨H,D,hH,_,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let E := Real.exp L
  let F := max H (L*E)
  let τ₀ := min 1 ((1/32:ℝ)/F)
  have lp := zero_lt_one.trans_le l1
  have ep : 0 < E := Real.exp_pos _
  have E1 : 1 ≤ E := Real.one_le_exp lp.le
  have LE := le_mul_of_one_le_right lp.le E1
  have fp : 0 < F := hH.trans_le (le_max_left _ _)
  let C := 2*L*E
  refine ⟨τ₀,C,lt_min zero_lt_one (div_pos (by norm_num) fp),by dsimp only [C]; positivity,?_⟩
  intro X τ μ hx ht short hm hu N hN w φ m a P₂ V K hist t st x z strength
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  have tp : 0 < T := div_pos ht hm
  have τ1 := short.trans (min_le_left _ _)
  have small : F*τ ≤ 1/32 := (mul_comm _ _).le.trans ((le_div_iff₀ fp).mp (short.trans (min_le_right _ _)))
  have slow : μ*t ≤ τ := (mul_comm μ t).le.trans ((le_div_iff₀ hm).mp st.2)
  have eps {G : ℝ} (h : G ≤ F) : G*τ ≤ 1/32 := (mul_le_mul_of_nonneg_right h ht.le).trans small
  have Cshort := eps (LE.trans (le_max_right _ _))
  have range := close hx ht hm hu hist
  have j := range t st x
  have v0 := velocity ht hm hu hist
  have value (s : ℝ) (hs : s ∈ I) (y : Space) : ‖w.v s y‖ ≤ H*μ := by
    simpa [orderedDerivative,orderedDerivativeWithin] using v0 ⟨s,hs⟩ 0 le_rfl [] y
  obtain ⟨Xf,Y,_,_,inverse,initial,ode,_,_⟩ := hist.particle_maps_for_its_phase hx ht hm
  obtain ⟨a0,ray⟩ := hist.first_ray_from_coefficients hx ht hm hN
  have data := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,sa,_,_,normal,_⟩ := data
  let y := Y (t,x)
  let path (s : ℝ) := Xf (s,y)
  let Z (s : ℝ) : SpaceTime := (s,path s)
  let α := μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • y)
  have x1 := one_le_two.trans hx
  have xp := zero_lt_two.trans_le hx
  have α₀ : 0 ≤ α := mul_nonneg (mul_nonneg hm.le (inv_nonneg.mpr (pow_nonneg xp.le _)))
    (SpatialCutoff.cutoff_range _).1
  have αb : α ≤ μ*(X^10)⁻¹ := mul_le_of_le_one_right (by positivity) (SpatialCutoff.cutoff_range _).2
  have p0 : path 0 = y := initial y
  have pt : path t = x := (inverse t x).2
  have Zt : Z t = (t,x) := Prod.ext rfl pt
  have init : a (Z 0) = α • axis 1 := by change a (0,path 0) = _; rw [p0,a0]
  have normInit : ‖a (Z 0)‖ = α := by rw [init,norm_smul,Real.norm_of_nonneg α₀]; simp [axis]
  have zmap : MapsTo Z I S := fun _ h => ⟨h,mem_univ _⟩
  let u (s : ℝ) := amplitudeRhs (fderiv ℝ (w.v s) (path s)) (m (Z s)) (a (Z s))
  have rate (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun q => a (Z q)) (u s) I s := by
    have der := ((sa.differentiableOn (by simp) _ (zmap hs)).hasFDerivWithinAt).comp_hasDerivWithinAt s
      ((hasDerivWithinAt_id s I).prodMk (ode s hs y)) zmap
    exact der.congr_deriv (ray _ (zmap hs)).2
  have g := relative_amplitude_along_path (mul_nonneg lp.le hm.le) rate (fun s hs => (show
    ‖u s‖ ≤ (L*μ)*‖a (Z s)‖ by
      rw [show ‖u s‖ = _ from amplitudeRhs_norm ..]
      exact (fderiv ℝ (w.v s) (path s)).le_of_opNorm_le (range s hs (path s)).1 _)) st
  have expo : Real.exp (L*μ*T) ≤ E := Real.exp_le_exp.mpr (by
    change L*μ*(τ/μ) ≤ L
    rw [mul_assoc,mul_div_cancel₀ _ hm.ne']
    exact mul_le_of_le_one_right lp.le τ1)
  have amp : ‖a z‖ ≤ α*E := by
    have h := g.1
    rw [Zt,normInit] at h
    exact h.trans (mul_le_mul_of_nonneg_left expo α₀)
  have diff : ‖a z-α • axis 1‖ ≤ (1/32:ℝ)*α := by
    have h := g.2
    rw [Zt,normInit,init] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ α₀)
    calc
      _ ≤ (L*μ)*E*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left expo (mul_nonneg lp.le hm.le)) st.1
      _ = (L*E)*(μ*t) := by ring
      _ ≤ (L*E)*τ := mul_le_mul_of_nonneg_left slow (mul_nonneg lp.le ep.le)
      _ ≤ _ := eps (le_max_right _ _)
  have pos : 0 ≤ strength := by
    rcases α₀.eq_or_lt with zero | positive
    · have aZero := norm_le_zero_iff.mp (amp.trans_eq (by rw [← zero,zero_mul]))
      change 0 ≤ ⟪m z,fderiv ℝ (w.v t) x (a z)⟫_ℝ
      rw [aZero,map_zero,inner_zero_right]
    · have cutoff : SpatialCutoff.χ₀ (X^1000 • y) ≠ 0 := by
        intro null
        exact positive.ne' (show α=0 by dsimp only [α]; rw [null,mul_zero])
      have closeY : ‖y‖ < 3/8 := by
        by_contra! big
        apply cutoff
        apply SpatialCutoff.cutoff_zero
        rw [norm_smul,Real.norm_of_nonneg (pow_nonneg xp.le _)]
        exact big.trans (le_mul_of_one_le_left (norm_nonneg y) (one_le_pow₀ x1))
      have move := particleFlow_displacement_le (T := T) (B := H*μ) (v := fun z : SpaceTime => w.v z.1 z.2) (X := Xf) ode value (show (0:ℝ) ∈ I from ⟨le_rfl,tp.le⟩) st y
      change ‖path t-path 0‖ ≤ (H*μ)*|t-0| at move
      rw [pt,p0,sub_zero,abs_of_nonneg st.1] at move
      have travel : ‖x-y‖ ≤ 1/32 := move.trans
        ((mul_assoc H μ t).le.trans ((mul_le_mul_of_nonneg_left slow hH.le).trans (eps (le_max_left _ _))))
      have central : ‖x‖ < 1 := by
        have triangle := (norm_add_le (x-y) y)
        rw [sub_add_cancel] at triangle
        linarith only [triangle,travel,closeY]
      let unitA := α⁻¹ • a z
      have initialUnit : ‖unitA-axis 1‖ ≤ 1/32 := by
        have identical : unitA-axis 1 = α⁻¹ • (a z-α • axis 1) := by
          rw [smul_sub,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]
        rw [identical,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr α₀)]
        exact (mul_le_mul_of_nonneg_left diff (inv_nonneg.mpr α₀)).trans_eq (by field_simp)
      have orientation := seed_ray_orientation_positive x1 (μ⁻¹ • fderiv ℝ (w.v t) x)
        (m z) unitA ((j.2.2 central).trans Cshort) (j.2.1.trans Cshort) initialUnit
      have factor : ⟪m z,(μ⁻¹ • fderiv ℝ (w.v t) x) unitA⟫_ℝ = (μ⁻¹*α⁻¹)*strength := by
        simp only [unitA,strength,z,smul_apply,map_smul,real_inner_smul_right]
        ring
      rw [factor] at orientation
      exact nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 1/2).trans orientation)
        (mul_pos (inv_pos.mpr hm) (inv_pos.mpr positive))
  have upper : strength ≤ C*μ^2*(X^10)⁻¹ := by
    have mNorm : ‖m z‖ ≤ 2 := by
      have triangle := norm_add_le (m z-axis 0) (axis 0)
      rw [sub_add_cancel,show ‖axis 0‖ = 1 by simp [axis]] at triangle
      linarith only [triangle,j.2.1.trans Cshort]
    have size := (fderiv ℝ (w.v t) x).le_of_opNorm_le j.1 (a z)
    apply (le_abs_self strength).trans ((abs_real_inner_le_norm _ _).trans ?_)
    calc
      _ ≤ 2*((L*μ)*(α*E)) := mul_le_mul mNorm
        (size.trans (mul_le_mul_of_nonneg_left amp (mul_nonneg lp.le hm.le))) (norm_nonneg _) (by norm_num)
      _ ≤ 2*((L*μ)*((μ*(X^10)⁻¹)*E)) := by gcongr
      _ = _ := by dsimp only [C]; ring
  refine ⟨pos,upper,?_⟩
  intro θ e
  have nu : 0 < angularWidth X := inv_pos.mpr (pow_pos xp _)
  have nu1 : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ x1)
  have negSlope : -(deriv (Angle.profile (angularWidth X)) θ) ≤ 1 := by
    rw [(Angle.profile_hasDerivAt nu nu1 θ).deriv]
    linarith only [(Angle.slope_bounds nu nu1 θ).1]
  exact (leadingPacketEnthalpyHessian_quadratic_upper (normal z ⟨st,mem_univ _⟩).2.1 pos upper
    zero_le_one negSlope e).trans_eq (by ring)

end ChaplyginBlowup.Seed
