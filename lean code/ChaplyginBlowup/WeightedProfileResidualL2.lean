import ChaplyginBlowup.SoundProfileResidualJets
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The exact low-order cancellations survive spatial differentiation
and give the same frequency gain in the weighted physical norm. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 11000000 in
theorem eLpNorm_soundResidual_spatialProfile_jet_remainder
    {O : Set SpaceTime} (hO : IsOpen O) (N m : ℕ) {freq : ℝ} (hf : 1 ≤ freq)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)))
    (hCancel : ∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ)))
    (t : ℝ) (μ : Measure Space) (hμ : ∀ᵐ x ∂μ, (t,x) ∈ O)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (spatialWeight : Space → ℝ) :
    let U (w : SpaceTime) := Z w+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ w)
    let R (x : Space) := soundResidual (fun w => (U w).fst) (fun w => (U w).snd) (t,x) -
      soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) (t,x)
    let E (k : ℕ) (x : Space) := soundProfileCoefficient N k Z φ V (phaseGraph freq φ (t,x))
    (∀ k ∈ range (2*N+1), AEStronglyMeasurable (fun x => spatialWeight x • iteratedFDeriv ℝ m (E k) x) μ) →
    eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m R x) p μ ≤
      ENNReal.ofReal (freq⁻¹)^N*
      ∑ k ∈ range (2*N+1), eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m (E k) x) p μ := by
  intro U R E hMeas
  let I := range (2*N+1)
  let J (x : Space) := (t,x)
  let O' := J ⁻¹' O
  let D (k : ℕ) (x : Space) := ‖spatialWeight x • iteratedFDeriv ℝ m (E k) x‖
  have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
  have hO' : IsOpen O' := hO.preimage hJ.continuous
  have hGraph : ContDiffOn ℝ ∞ (phaseGraph freq φ) O :=
    contDiffOn_id.prodMk (hφ.const_smul freq)
  have hEG (k : ℕ) : ContDiffOn ℝ ∞ (E k) O' :=
    ((soundProfileCoefficient_contDiffOn hO N k hZ hφ hV).comp hGraph
      (fun _ hz => ⟨hz,mem_univ _⟩)).comp hJ.contDiffOn (fun _ hx => hx)
  have hEx := soundResidual_eqOn_profilePowers hO N (zero_lt_one.trans_le hf).ne'
    (hZ.of_le (by simp)) (hφ.of_le (by simp)) (fun j hj => (hV j hj).of_le (by simp))
  have hInvNonneg : 0 ≤ freq⁻¹ := inv_nonneg.mpr (zero_le_one.trans hf)
  have hInvLeOne : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have hDom :
    eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m R x) p μ ≤
      eLpNorm (((freq⁻¹)^N) • (∑ k ∈ I,D k)) p μ := by
    apply eLpNorm_mono_ae_real
    filter_upwards [hμ] with x hx
    have hEq : R =ᶠ[𝓝 x] (fun y => ∑ k ∈ I, (freq⁻¹)^k • E k y) :=
      Filter.mem_of_superset (hO'.mem_nhds hx) (fun y hy => by
        have hh := hEx hy
        change soundResidual (fun w => (U w).fst) (fun w => (U w).snd) (t,y) =
          soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) (t,y) +
            ∑ k ∈ I, (freq⁻¹)^k • E k y at hh
        change soundResidual (fun w => (U w).fst) (fun w => (U w).snd) (t,y) -
          soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) (t,y) =
            ∑ k ∈ I, (freq⁻¹)^k • E k y
        rw [hh,add_sub_cancel_left])
    have hDiff (k : ℕ) : ContDiffAt ℝ m (E k) x :=
      ((hEG k).contDiffAt (hO'.mem_nhds hx)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
    have hD₀ (k : ℕ) (hk : k < N) : iteratedFDeriv ℝ m (E k) x = 0 := by
      have h : E k =ᶠ[𝓝 x] (0 : Space → SoundState) :=
        Filter.mem_of_superset (hO'.mem_nhds hx) (fun y hy => hCancel k hk ⟨hy,mem_univ _⟩)
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using (h.iteratedFDeriv ℝ m).eq_of_nhds
    have hMul (k : ℕ) :
        iteratedFDeriv ℝ m (fun y => (freq⁻¹)^k • E k y) x =
          (freq⁻¹)^k • iteratedFDeriv ℝ m (E k) x :=
      iteratedFDeriv_const_smul_apply' (hDiff k)
    rw [norm_smul,(hEq.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (fun k _ => (hDiff k).const_smul _)]
    simp_rw [hMul]
    have hBound := finite_profile_remainder_le I (fun k : ℕ => k)
      (fun k => iteratedFDeriv ℝ m (E k) x) hInvNonneg hInvLeOne N
      (fun k hk => sum_eq_zero fun j hj => hD₀ j (by rw [(mem_filter.mp hj).2]; exact hk))
    refine (mul_le_mul_of_nonneg_left hBound (norm_nonneg (spatialWeight x))).trans_eq ?_
    simp only [D,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,norm_smul,← Finset.mul_sum]
    ring
  refine hDom.trans ?_
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (pow_nonneg hInvNonneg _),ENNReal.ofReal_pow hInvNonneg]
  apply mul_le_mul' le_rfl
  simpa only [D,eLpNorm_norm] using (eLpNorm_sum_le (f := D) (s := I)
    (fun k hk => (hMeas k hk).norm) hp)

end ChaplyginBlowup.Acoustic
