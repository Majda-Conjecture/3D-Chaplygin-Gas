import ChaplyginBlowup.ManuscriptScaledCutoffWeight
import ChaplyginBlowup.ManuscriptAngularProfileWeight
import ChaplyginBlowup.ProfileOrderedFDerivNorm
import ChaplyginBlowup.DerivativeWeightProduct

/-! The actual prescribed datum on label and angle has one cutoff-radius
cost and one angular-width cost per derivative in the original weight. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 20800000 in
theorem exists_leadingPacket_prescribedDatum_word_weight :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ℓ ν : ℝ}, 0 < ℓ → 0 < ν → ν ≤ 1 → ∀ a₀ : E,
      let a (p : Space × ℝ) :=
        (ManuscriptPacketCutoff.scaledSpatialCutoff ℓ p.1*ManuscriptPacketAngle.profile ν p.2) • a₀
      let r := max (C*ℓ⁻¹) (C*ν⁻¹)
      ContDiff ℝ ∞ a ∧ ∀ m p,
        ‖orderedWordJet transverseLabelAngleAxis a p m‖ ≤ (3*C^2*‖a₀‖)*weight m 0 (2*r) := by
  obtain ⟨Cχ,hCχ,hχ⟩ := ManuscriptPacketCutoff.exists_scaledSpatialCutoff_gevrey_constant
  obtain ⟨Cf,hCf,hf⟩ := ManuscriptPacketAngle.exists_profile_constant
  let C := max Cχ Cf
  have hC : 1 ≤ C := hCχ.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ℓ ν hℓ hν hν₁ a₀ a r
  let d₁ : (Space × ℝ) →L[ℝ] Space := ContinuousLinearMap.fst ℝ Space ℝ
  let d₂ : (Space × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Space ℝ
  let F := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
  let G := ManuscriptPacketAngle.profile ν
  let P := F ∘ d₁
  let Q := G ∘ d₂
  let k (x : Space × ℝ) := P x*Q x
  let M : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight a₀
  have hF : ContDiff ℝ ∞ F := (ManuscriptPacketCutoff.scaledSpatialCutoff_properties hℓ).1
  have hG : ContDiff ℝ ∞ G := ManuscriptPacketAngle.profile_smooth hν hν₁
  have hP : ContDiff ℝ ∞ P := hF.comp d₁.contDiff
  have hQ : ContDiff ℝ ∞ Q := hG.comp d₂.contDiff
  have hK : ContDiff ℝ ∞ k := hP.mul hQ
  have ha : ContDiff ℝ ∞ a := M.contDiff.comp hK
  have lift {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (L : (Space × ℝ) →L[ℝ] B) (hL : ‖L‖ ≤ 1) (f : B → ℝ)
      (hs : ContDiff ℝ ∞ f) (n : ℕ) (p : Space × ℝ) :
      ‖iteratedFDeriv ℝ n (f ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ n f (L p)‖ := by
    have hn : (n:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    rw [L.iteratedFDeriv_comp_right hs p hn]
    have h := (iteratedFDeriv ℝ n f (L p)).norm_compContinuousLinearMap_le (fun _ => L)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))
  have hPbound (n : ℕ) (p : Space × ℝ) :
      ‖iteratedFDeriv ℝ n P p‖ ≤ C*weight n 0 (C*ℓ⁻¹) := by
    have hL : ‖d₁‖ ≤ 1 := d₁.opNorm_le_bound zero_le_one fun _ => by
      rw [one_mul]; exact norm_fst_le _
    have hp := (lift d₁ hL F hF n p).trans (hχ ℓ hℓ n (d₁ p))
    refine hp.trans ?_
    rw [weight,zero_mul,Real.exp_zero,mul_one,mul_pow]
    calc
      _ ≤ C^(n+1)*(n.factorial:ℝ)^2*(ℓ⁻¹)^n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans hCχ) (le_max_left _ _) _) (sq_nonneg _)) (by positivity)
      _ = _ := by rw [pow_succ']; ring
  have hQbound (n : ℕ) (p : Space × ℝ) :
      ‖iteratedFDeriv ℝ n Q p‖ ≤ C*weight n 0 (C*ν⁻¹) := by
    have hL : ‖d₂‖ ≤ 1 := d₂.opNorm_le_bound zero_le_one fun _ => by
      rw [one_mul]; exact norm_snd_le _
    have hG' : ‖iteratedFDeriv ℝ n G (d₂ p)‖ ≤ Cf^(n+1)*(n.factorial:ℝ)^2*(ν⁻¹)^n := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      exact hf ν hν hν₁ n (d₂ p)
    refine ((lift d₂ hL G hG n p).trans hG').trans ?_
    rw [weight,zero_mul,Real.exp_zero,mul_one,mul_pow]
    calc
      _ ≤ C^(n+1)*(n.factorial:ℝ)^2*(ν⁻¹)^n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans hCf) (le_max_right _ _) _) (sq_nonneg _)) (by positivity)
      _ = _ := by rw [pow_succ']; ring
  refine ⟨ha,?_⟩
  intro m p
  have hB := norm_iteratedFDerivWithin_bilinear_le_weight
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    (mem_univ p) uniqueDiffOn_univ hP.contDiffOn hQ.contDiffOn (A := 0)
    (R := C*ℓ⁻¹) (S := C*ν⁻¹) (C := C) (D := C) le_rfl (by positivity) (by positivity)
    (zero_le_one.trans hC) (zero_le_one.trans hC)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hPbound n p)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hQbound n p) m
  have hk : ‖iteratedFDeriv ℝ m k p‖ ≤ 3*C*C*weight m 0 r := by
    rw [iteratedFDerivWithin_univ] at hB
    exact hB
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hM : ‖M‖ ≤ ‖a₀‖ := M.opNorm_le_bound (norm_nonneg a₀) fun x => by
    change ‖x • a₀‖ ≤ ‖a₀‖*‖x‖
    rw [norm_smul,mul_comm]
  have hDa : ‖iteratedFDeriv ℝ m a p‖ ≤ (3*C^2*‖a₀‖)*weight m 0 r := by
    change ‖iteratedFDeriv ℝ m (M ∘ k) p‖ ≤ _
    rw [M.iteratedFDeriv_comp_left hK.contDiffAt hm]
    exact (M.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul hM hk (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have hd := norm_labelAngle_jet_le_iteratedFDeriv ha p m
  refine hd.trans ((mul_le_mul_of_nonneg_left hDa (by positivity)).trans_eq ?_)
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup.Ray
