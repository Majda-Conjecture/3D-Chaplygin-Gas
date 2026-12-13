import ChaplyginBlowup.OuterSeedAbsoluteEnthalpyHessian
import ChaplyginBlowup.OuterReflectedSeedAtMach
import ChaplyginBlowup.SeedPacketCurvatureOperator
import ChaplyginBlowup.SeedEnthalpyCurvatureFromPhysicalError
import ChaplyginBlowup.SeedNewtonPhysicalSoundTensors

/-! The absolute Hessian uses the actual seed angular slope, while the
one-sided Hessian uses the negative-slope bound. The physical Newton error
preserves both scales on the same finite approximation. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed
open Acoustic

/-- The two Hessian bounds used to start the outer iteration on this seed. -/
def SeedMachEnthalpyHessianBound (T μ X C : ℝ) (f : Flow) : Prop :=
  ∀ (t : Icc (0:ℝ) T) (x : Space),
    let H := fderiv ℝ (gradient (fun y => (1-((f.ρ t y)⁻¹)^2)/2)) x
    ‖H‖ ≤ C*μ^2*X^1000 ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ (C*μ^2)*‖e‖^2

set_option maxHeartbeats 10500000 in
theorem PreparedFiniteSeedHistory.corrected_seed_enthalpy_hessian
    {speed A Q At Qt B Rn P r M Mt : ℝ} (hB : 0 ≤ B) (hRn : 0 < Rn)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ N qProfile : ℕ, 2 ≤ N → ∃ k : ℕ,
    ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    1 ≤ freq → X^k ≤ freq → μ^2*freq ≤ 1 →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K) →
    ∀ {b : ℕ}, (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b qProfile (V j)) →
    let U (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)+
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ {aw R err : ℝ} {q : ℕ}, 0 ≤ aw → 0 ≤ err → err ≤ μ^2/freq → 2 ≤ q →
    ∀ seed : ClosedSeedNewtonSolution U (τ/μ) aw R err q,
    SeedMachEnthalpyHessianBound (τ/μ) μ X C seed.flow := by
  obtain ⟨τa,Ca,τa0,Ca0,ray⟩ := PreparedFiniteSeedHistory.transported_ray_strength_on_short_slab
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hRn hr hM hMt
  obtain ⟨τh,Ch,τh0,Ch0,hessian⟩ := PreparedFiniteSeedHistory.finite_enthalpy_hessian_paid
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hRn hr hM hMt
  obtain ⟨Cp,Cp0,parent⟩ := PreparedFiniteSeedHistory.parent_enthalpy_hessian_mach
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt
  obtain ⟨H,D,H0,D0,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt
  let K₀ := 3+H*(3*D)+H*(3*D)^2*4
  let E := 16*K₀+18
  let C := Cp+2*max Ca Ch+1+E
  have K₀0 : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have E0 : 0 ≤ E := by dsimp only [E]; positivity
  have C0 : 0 < C := by dsimp only [C]; positivity
  refine ⟨min τa τh,C,lt_min τa0 τh0,C0,?_⟩
  intro N qProfile hN
  obtain ⟨kh,finite⟩ := hessian N qProfile hN
  obtain ⟨ks,delta⟩ := PreparedFiniteSeedHistory.finite_sound_remainders_spatial_bounds
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P)
    (r := r) (M := M) (Mt := Mt) hB hRn.le N qProfile hN
  refine ⟨max kh ks,?_⟩
  intro X τ μ freq hx ht short hm hu hf pay mach w φ m a P₂ V K data b grades U aw R err q haw he
    errorPay hq seed t x Hf
  let c (y : Space) := (w.ρ t y)⁻¹
  let c₀ (y : Space) := (U (t,y)).snd
  let c₁ (y : Space) := (seed.flow.ρ t y)⁻¹
  let Hs (g : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(g y)^2)/2)) x
  let d := c₀-c
  let Z := μ^2*X^ks
  have hx1 := one_le_two.trans hx
  have hm2 : μ^2 ≤ 1 := pow_le_one₀ hm.le hu
  have eμ : err ≤ μ^2 := errorPay.trans (div_le_self (sq_nonneg _) hf)
  have e1 : err ≤ 1 := eμ.trans hm2
  have paid k (hk : k ≤ max kh ks) : X^k ≤ freq :=
    (pow_le_pow_right₀ hx1 hk).trans pay
  have sU := data.finite_phaseGraph_contDiff freq
  have c₀smooth : ContDiff ℝ ∞ c₀ := contDiffOn_univ.mp (sU.snd.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have dataCopy := data
  obtain ⟨_,_,_,_,_,_,sm,_⟩ := dataCopy
  have cs : ContDiff ℝ ∞ c := contDiffOn_univ.mp (sm.snd.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have csound := sound ht hm hu data
  have raw := csound.1 (t,x) ⟨t.property,mem_univ x⟩
  have vc : |c x| ≤ 2 := (abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 2⁻¹).trans raw.1)).le.trans raw.2
  have cg : SpatialGevreySup c H D := by
    simpa [orderedDerivativeWithin,c] using ((csound.2.2 t).2 0 le_rfl).1
  have tensor := norm_iteratedFDeriv_le_of_spatialGevrey_bound cs cg
  have gc : ‖gradient c x‖ ≤ H*(3*D) := by
    rw [gradient,LinearIsometryEquiv.norm_map,← norm_iteratedFDeriv_one]
    simpa only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] using tensor 1 x
  have hc : ‖fderiv ℝ (gradient c) x‖ ≤ H*(3*D)^2*4 := by
    apply (seed_scalar_hessian_le_second_derivative cs x).trans
    simpa only [show (((2:ℕ).factorial:ℝ)^2) = 4 by norm_num [Nat.factorial]] using tensor 2 x
  obtain ⟨sd,vd,gd,hd,_⟩ := delta hx (div_pos ht hm) hf data grades t x
  change ContDiff ℝ ∞ d at sd
  change |d x| ≤ Z/freq^2 at vd
  change ‖gradient d x‖ ≤ Z/freq at gd
  change ‖fderiv ℝ (gradient d) x‖ ≤ Z at hd
  have zle : Z ≤ 1 := (mul_le_mul_of_nonneg_left (paid ks (le_max_right _ _)) (sq_nonneg μ)).trans mach
  have w0 : |d x| ≤ 1 := (vd.trans (div_le_self (by dsimp only [Z]; positivity) (one_le_pow₀ hf))).trans zle
  have w1 : ‖gradient d x‖ ≤ 1 :=
    (gd.trans (div_le_self (by dsimp only [Z]; positivity) hf)).trans zle
  have w2 := hd.trans zle
  have split : c₀ = c+d := by dsimp only [d]; abel
  have c₀val : |c₀ x| ≤ K₀ := by
    rw [split,Pi.add_apply]
    refine ((abs_add_le _ _).trans (add_le_add vc w0)).trans ?_
    dsimp only [K₀]
    linarith only [show 0 ≤ H*(3*D)+H*(3*D)^2*4 by positivity]
  have c₀grad : ‖gradient c₀ x‖ ≤ K₀ := by
    rw [split,gradient_add_of_differentiable (cs.differentiable (by simp)) (sd.differentiable (by simp)),Pi.add_apply]
    refine ((norm_add_le _ _).trans (add_le_add gc w1)).trans ?_
    dsimp only [K₀]
    linarith only [show 0 ≤ H*(3*D)^2*4 by positivity]
  have c₀hess : ‖fderiv ℝ (gradient c₀) x‖ ≤ K₀ := by
    rw [split,gradient_add_of_differentiable (cs.differentiable (by simp)) (sd.differentiable (by simp)),
      fderiv_add ((smooth_gradient cs).differentiable (by simp) _) ((smooth_gradient sd).differentiable (by simp) _)]
    refine ((norm_add_le _ _).trans (add_le_add hc w2)).trans ?_
    dsimp only [K₀]
    linarith only [show 0 ≤ H*(3*D) by positivity]
  let z := c₁-c₀
  obtain ⟨sz,tensors⟩ := seed.physical_sound_error_tensors haw sU t
  change ContDiff ℝ ∞ z at sz
  change ∀ n ≤ q, ∀ x, ‖iteratedFDeriv ℝ n z x‖ ≤ (3:ℝ)^n*err at tensors
  have z0 : |z x| ≤ err := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,one_mul] using tensors 0 (Nat.zero_le _) x
  have z1 : ‖gradient z x‖ ≤ 3*err := by
    rw [gradient,LinearIsometryEquiv.norm_map,← norm_iteratedFDeriv_one]
    simpa only [pow_one] using tensors 1 (by omega) x
  have z2 : ‖fderiv ℝ (gradient z) x‖ ≤ 9*err :=
    (seed_scalar_hessian_le_second_derivative sz x).trans
      (by simpa only [show (3:ℝ)^2 = 9 by norm_num] using tensors 2 hq x)
  have corrected := enthalpy_hessian_after_sound_error (d := z) c₀smooth sz x K₀0 he e1 c₀val c₀grad c₀hess z0 z1 z2
  have eq : c₀+z = c₁ := by dsimp only [z]; abel
  rw [eq] at corrected
  have hBase : ‖Hs c‖ ≤ Cp*μ^2 := parent ht hm hu data t x
  let strength := ⟪m (t,x),fderiv ℝ (w.v t) x (a (t,x))⟫_ℝ
  let Hlead := leadingPacketEnthalpyHessian (m (t,x)) strength
    (deriv (Angle.profile (angularWidth X)) (freq*φ (t,x)))
  have rayBound := ray hx ht (short.trans (min_le_left _ _)) hm hu hN data t t.property x
  have leading : ‖Hlead‖ ≤ 2*Ca*μ^2*X^1000 :=
    packet_enthalpy_hessian_norm_at_seed_scale hx1 Ca0.le rayBound.1 rayBound.2.1 _ _
  have hFinite := finite hx ht (short.trans (min_le_right _ _)) hm hu (paid kh (le_max_left _ _))
    data grades t x
  change ‖Hs c₀-Hs c-Hlead‖ ≤ μ^2*(X^10)⁻¹ ∧
    _ at hFinite
  have abs := corrected_enthalpy_hessian_norm_at_seed_scale hx1 Cp0 E0 eμ
    (Hs c) Hlead (Hs c₀) (Hs c₁) hBase leading hFinite.1 corrected.1
  change ‖Hs c₁‖ ≤ C*μ^2*X^1000 ∧ ∀ e : Space, ⟪Hs c₁ e,e⟫_ℝ ≤ (C*μ^2)*‖e‖^2
  refine ⟨abs.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      dsimp only [C]
      have hc' := le_max_left Ca Ch
      linarith only [hc']) (sq_nonneg _)) (pow_nonneg (zero_le_one.trans hx1) _)
  · intro e
    have hb : ⟪Hs c e,e⟫_ℝ ≤ Cp*μ^2*‖e‖^2 := calc
      _ ≤ ‖Hs c e‖*‖e‖ := real_inner_le_norm _ _
      _ ≤ (Cp*μ^2*‖e‖)*‖e‖ :=
        mul_le_mul_of_nonneg_right ((Hs c).le_of_opNorm_le hBase e) (norm_nonneg e)
      _ = _ := by ring
    have hd' := hFinite.2 e
    rw [sub_apply,inner_sub_left] at hd'
    have smallpow : (X^10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
    have caps : ((2*Ch+1)*μ^2*(X^10)⁻¹)*‖e‖^2 ≤ ((2*Ch+1)*μ^2)*‖e‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) smallpow) (sq_nonneg _)
    have corr := corrected.2 e
    change ⟪Hs c₁ e,e⟫_ℝ ≤ ⟪Hs c₀ e,e⟫_ℝ+(E*err)*‖e‖^2 at corr
    have ecost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eμ E0) (sq_nonneg ‖e‖)
    have larger : ((2*Ch)*μ^2)*‖e‖^2 ≤ ((2*max Ca Ch)*μ^2)*‖e‖^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (sq_nonneg _)) (sq_nonneg _)
    dsimp only [C]
    linarith only [hb,hd',caps,corr,ecost,larger]

end ChaplyginBlowup.Seed
