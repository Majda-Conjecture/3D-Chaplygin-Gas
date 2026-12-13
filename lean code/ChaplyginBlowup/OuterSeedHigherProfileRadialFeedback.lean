import ChaplyginBlowup.OuterSeedParentPhaseFirstJets
import ChaplyginBlowup.SeedPhysicalProfileFirstJet

/-! Every term of index at least two in the selected finite phase sum has
a broad-radius first derivative of order Mach. The factor from one fast
derivative is paid by one of the two inverse frequencies. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.higher_phase_sum_radial_derivative
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (N b q : ℕ) (hb : 1 ≤ b) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 →
    X^(q*2+3) ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let T := τ/μ
    let Y (z : SpaceTime) := ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, DifferentiableAt ℝ Y (t,x) ∧
      ‖fderiv ℝ Y (t,x)‖ ≤ (Iic (2+speed*T)).indicator
        (fun _ => ((Finset.Icc 2 N).card:ℝ)*H*μ) ‖x‖ := by
  obtain ⟨H,hH,parent⟩ := PreparedFiniteSeedHistory.parent_phase_first_derivatives
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  refine ⟨H,hH,?_⟩
  intro X τ μ freq hx ht hm hu gate w φ m a P₂ V K data grade T Y t hto x
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let z : SpaceTime := (t,x)
  let e := phaseGraph freq φ z
  let J := Finset.Icc 2 N
  have time : 0 < T := div_pos ht hm
  have zo : z ∈ O := ⟨hto,mem_univ _⟩
  have inc : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have nh : S ∈ 𝓝 z := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds zo) inc
  have nhe : Ω ∈ 𝓝 e := prod_mem_nhds nh Filter.univ_mem
  have zs := inc zo
  have es : e ∈ Ω := ⟨zs,mem_univ _⟩
  have original := data
  obtain ⟨_,_,_,_,_,_,_,sφ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rad,_,compact,regular,_⟩ := original
  have smoothφ := (sφ.contDiffAt nh).differentiableAt (by simp)
  have Hphase : ‖fderiv ℝ φ z‖ ≤ H := by
    rw [← fderivWithin_of_mem_nhds nh]
    exact (parent ht hm hu data z zs).2.2
  have xf := one_le_two.trans hx
  have ff : 1 ≤ freq := (one_le_pow₀ xf).trans gate
  have fp := zero_lt_one.trans_le ff
  let G := (ContinuousLinearMap.id ℝ SpaceTime).prod (freq • fderiv ℝ φ z)
  have graph : HasFDerivAt (phaseGraph freq φ) G z :=
    (hasFDerivAt_id z).prodMk (smoothφ.hasFDerivAt.const_smul freq)
  have graphBound : ‖G‖ ≤ freq*H := by
    rw [show ‖G‖ = _ from opNorm_prod ..,Prod.norm_def,norm_smul,Real.norm_of_nonneg fp.le]
    apply max_le
    · rw [norm_id]
      exact (one_le_mul_of_one_le_of_one_le ff hH)
    · exact mul_le_mul_of_nonneg_left Hphase fp.le
  have range (j : ℕ) (hj : j ∈ J) : j ∈ Finset.Icc 1 N := by
    obtain ⟨low,high⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,high⟩
  let D (j : ℕ) := (freq⁻¹)^j • ((fderiv ℝ (V j) e).comp G)
  have term (j : ℕ) (hj : j ∈ J) : HasFDerivAt
      (fun y => (freq⁻¹)^j • V j (phaseGraph freq φ y)) (D j) z := by
    have dr := ((regular j (range j hj)).1.contDiffAt nhe).differentiableAt (by simp)
    simpa only [Pi.smul_def,Function.comp_def,D] using
      (dr.hasFDerivAt.comp z graph).const_smul ((freq⁻¹)^j)
  have allTerms : HasFDerivAt Y (∑ j ∈ J, D j) z := HasFDerivAt.fun_sum term
  refine ⟨allTerms.differentiableAt,?_⟩
  by_cases interior : ‖x‖ ≤ 2+speed*T
  · rw [indicator_of_mem (show ‖x‖ ∈ Iic (2+speed*T) from interior),allTerms.fderiv]
    have cost (j : ℕ) (hj : j ∈ J) : ‖D j‖ ≤ H*μ := by
      have low := Finset.mem_Icc.mp hj
      obtain ⟨j₁,jN⟩ := Finset.mem_Icc.mp (range j hj)
      have jet := ((grade j j₁ jN).closed_first_jet time hx hm.le hu hb (regular j (range j hj)).1 e es).1.2
      rw [fderivWithin_of_mem_nhds nhe] at jet
      have wt := pow_le_pow_of_le_one (inv_nonneg.mpr fp.le) (inv_le_one_of_one_le₀ ff) low.1
      change ‖(freq⁻¹)^j • (fderiv ℝ (V j) e).comp G‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr fp.le) _)]
      calc
        _ ≤ (freq⁻¹)^2*((μ*freq)*(freq*H)) := by
          apply mul_le_mul wt _ (norm_nonneg _) (sq_nonneg _)
          apply ((fderiv ℝ (V j) e).opNorm_comp_le G).trans
          exact mul_le_mul (jet.trans (mul_le_mul_of_nonneg_left gate hm.le)) graphBound
            (norm_nonneg _) (mul_nonneg hm.le fp.le)
        _ = H*μ := by field_simp
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum cost).trans_eq (by simp [J]; ring))
  · rw [indicator_of_notMem (show ‖x‖ ∉ Iic (2+speed*T) from interior)]
    have outside : x ∈ Kᶜ := by
      rw [rad]
      simpa only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right] using interior
    have zero : Y =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_Ioo.prod compact.isClosed.isOpen_compl).mem_nhds
        (show z ∈ Ioo (0:ℝ) T ×ˢ Kᶜ from ⟨hto,outside⟩)] with y hy
      apply Finset.sum_eq_zero
      intro j hj
      rw [show V j (phaseGraph freq φ y) = 0 from
        (regular j (range j hj)).2.2 y.1 (Ioo_subset_Icc_self hy.1) y.2 hy.2 _,smul_zero]
    rw [zero.fderiv_eq]
    simp

end ChaplyginBlowup.Seed
