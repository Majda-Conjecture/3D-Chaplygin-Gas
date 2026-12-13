import ChaplyginBlowup.OuterSeedNarrowTransportedAmplitude
import ChaplyginBlowup.SeedPhysicalProfileFirstJet

/-! The first physical graph has height `μ X^1000` in the ball of radius
`C X⁻¹⁰⁰⁰`, for the actual first profile of the previously chosen history. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.first_phase_radial_derivative
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (b q : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 1 → 0 < μ → μ ≤ 1 →
    X^(q*2+3) ≤ freq → ∀ {N : ℕ}, 2 ≤ N →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    CompletedProfileMixedGrades (τ/μ) X μ b q (V 1) →
    let T := τ/μ
    let Y (z : SpaceTime) := freq⁻¹ • V 1 (phaseGraph freq φ z)
    ∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, DifferentiableAt ℝ Y (t,x) ∧
      ‖fderiv ℝ Y (t,x)‖ ≤ (Iic (C*(X^1000)⁻¹)).indicator
        (fun _ => C*μ*X^1000) ‖x‖ := by
  obtain ⟨H,hH,parent⟩ := PreparedFiniteSeedHistory.parent_phase_first_derivatives
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨C₀,c1,amp⟩ := PreparedFiniteSeedHistory.narrow_transported_amplitude
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let C := 1+H*C₀
  have hp := zero_lt_one.trans_le hH
  have cp := zero_lt_one.trans_le c1
  have liftC : C₀ ≤ C := (le_mul_of_one_le_left cp.le hH).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,c1.trans liftC,?_⟩
  intro X τ μ freq hx hτ τ1 hm hu gate N hN w φ m a P₂ V K data grades T Y t ht x
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let z : SpaceTime := (t,x)
  let e := phaseGraph freq φ z
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have zo : z ∈ O := ⟨ht,mem_univ _⟩
  have inc : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have nh : S ∈ 𝓝 z := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds zo) inc
  have nhe : Ω ∈ 𝓝 e := prod_mem_nhds nh Filter.univ_mem
  have zs := inc zo
  have xp := zero_lt_two.trans_le hx
  have x1 := one_le_two.trans hx
  have fp := zero_lt_one.trans_le ((one_le_pow₀ x1).trans gate)
  have ht0 := div_pos hτ hm
  have hray := amp hx hτ τ1 hm hu hN data
  have phib := (parent hτ hm hu data z zs).2.2
  have phase : ‖fderiv ℝ φ z‖ ≤ H := by rw [← fderivWithin_of_mem_nhds nh]; exact phib
  obtain ⟨_,_,_,_,_,_,_,sφ,_,_,_,_,_,_,_,_,_,_,first,_,_,_,_,_,_,_,reg,_⟩ := data
  have ph := (sφ.contDiffAt nh).differentiableAt (by simp)
  have sm := (reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have dr := (sm.contDiffAt nhe).differentiableAt (by simp)
  let L₀ := profileSlowJet (V 1) e
  let L₁ := profileFastJet (V 1) e (fderiv ℝ φ z)
  have dY : HasFDerivAt Y (freq⁻¹ • L₀ + L₁) z := by
    have d := (hasFDerivAt_profile_on_phaseGraph ph dr).const_smul freq⁻¹
    simpa only [Pi.smul_def,Function.comp_def,smul_add,smul_smul,inv_mul_cancel₀ fp.ne',one_smul,Y,L₀,L₁,e] using d
  refine ⟨dY.differentiableAt,?_⟩
  by_cases inside : ‖x‖ ≤ C*(X^1000)⁻¹
  · rw [indicator_of_mem (show ‖x‖ ∈ Iic _ from inside),dY.fderiv]
    have jet := (grades.closed_first_jet ht0 hx hm.le hu hb sm e ⟨zs,mem_univ _⟩).1.2
    rw [fderivWithin_of_mem_nhds nhe] at jet
    have slow : ‖freq⁻¹ • L₀‖ ≤ μ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr fp.le)]
      have raw : ‖L₀‖ ≤ μ*freq := ((fderiv ℝ (V 1) e).opNorm_comp_le _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one ℝ SpaceTime ℝ)).trans
          (jet.trans (mul_le_mul_of_nonneg_left gate hm.le)))
      exact (mul_le_mul_of_nonneg_left raw (inv_nonneg.mpr fp.le)).trans_eq (by field_simp)
    let ν := angularWidth X
    have np : 0 < ν := inv_pos.mpr (pow_pos xp _)
    have n1 : ν ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ x1)
    have slope : |Angle.slope ν e.2| ≤ X^1010 := by
      have s := Angle.slope_bounds np n1 e.2
      change _ ≤ _ ∧ _ ≤ ((X^1010)⁻¹)⁻¹ at s
      rw [inv_inv] at s
      exact abs_le.mpr ⟨(neg_le_neg (one_le_pow₀ x1)).trans s.1,s.2⟩
    have angleEq : fderiv ℝ (V 1) e (0,1) = (Angle.slope ν e.2 • a z,0) := by
      have slice := profileAngleDerivative_at_slice dr
      rw [show (fun θ => V 1 (z,θ)) = fun θ => (Angle.profile ν θ • a z,0) from
        funext fun θ => congrFun first (z,θ)] at slice
      exact slice.deriv.symm.trans (((Angle.profile_hasDerivAt np n1 e.2).smul_const (a z)).prodMk
        (hasDerivAt_const e.2 (0:ℝ))).deriv
    have fast : ‖L₁‖ ≤ H*C₀*μ*X^1000 := by
      rw [show ‖L₁‖ = _ from norm_smulRight_apply ..,angleEq,Prod.norm_def,norm_zero,
        max_eq_left (norm_nonneg _),norm_smul]
      calc
        _ ≤ H*(X^1010*(C₀*(μ*(X^10)⁻¹))) := mul_le_mul phase
          (mul_le_mul slope (hray t (Ioo_subset_Icc_self ht) x).1 (norm_nonneg _) (pow_nonneg xp.le _))
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hp.le
        _ = H*C₀*μ*X^1000 := by rw [show X^1010 = X^1000*X^10 from pow_add X 1000 10]; field_simp
    apply (norm_add_le _ _).trans ((add_le_add slow fast).trans _)
    have hmul := le_mul_of_one_le_right hm.le (one_le_pow₀ x1 (n := 1000))
    dsimp only [C]
    linarith only [hmul]
  · rw [indicator_of_notMem (show ‖x‖ ∉ Iic _ from inside)]
    have zero : Y =ᶠ[𝓝 z] 0 := by
      let E := {u : Space | C*(X^1000)⁻¹ < ‖u‖}
      have op : IsOpen E := isOpen_lt continuous_const continuous_norm
      filter_upwards [(isOpen_Ioo.prod op).mem_nhds (show z ∈ Ioo (0:ℝ) T ×ˢ E from ⟨ht,lt_of_not_ge inside⟩)] with y hy
      have hy' : C₀*(X^1000)⁻¹ < ‖y.2‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right liftC (inv_nonneg.mpr (pow_nonneg xp.le _))) hy.2
      have vanish := (hray y.1 (Ioo_subset_Icc_self hy.1) y.2).2 hy'
      simp [Y,first,phaseGraph,vanish]
    rw [zero.fderiv_eq]
    simp

end ChaplyginBlowup.Seed
