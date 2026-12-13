import ChaplyginBlowup.SoundProfileMeanWeightedPointwise
import ChaplyginBlowup.CoordinateJetNorm

/-! The complete mean sound perturbation keeps two inverse powers of
frequency in every fixed spatial jet and uses the original radial weight. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight
open Sobolev (coordinateJet norm_iteratedFDeriv_le_sum_coordinateJets)

set_option maxHeartbeats 17500000 in
theorem ClosedSoundProfilePrefix.meanSoundSum_weightedSpatialJets :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R freq : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
      (hT : 0 < T) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (t : Icc (0:ℝ) T),
      let χ := conjugatingWeight a R
      let I := Finset.Icc 2 N
      let V (i : ℕ) (y : Space) := (P.mean i (t,y)).snd
      let d (y : Space) := ∑ i ∈ I, (freq⁻¹)^i*V i y
      ContDiff ℝ ∞ d ∧ ∀ m x, χ x*‖iteratedFDeriv ℝ m d x‖ ≤
        ((3:ℝ)^m*C₀*(∑ i ∈ I, P.meanCap i 0)*weight (m+2) (max P.A 33) P.r)*(freq^2)⁻¹ := by
  obtain ⟨C₀,hC,pay⟩ := ClosedSoundProfilePrefix.mean_soundWeightedPointwise
  refine ⟨C₀,hC,?_⟩
  intro T a R freq N X normal K old φ amp lead P hT ha hR hf t χ I V d
  have hf₀ : 0 < freq := zero_lt_one.trans_le hf
  have hinv : 0 ≤ freq⁻¹ := inv_nonneg.mpr hf₀.le
  have hinv₁ : freq⁻¹ ≤ 1 := (inv_le_one₀ hf₀).mpr hf
  have hV (i : ℕ) (hi : i ∈ I) : ContDiff ℝ ∞ (V i) := by
    by_cases he : i=N
    · subst i
      change ContDiff ℝ ∞ (fun y : Space => (P.mean N (t,y)).snd)
      rw [P.mean_incoming_zero]
      exact contDiff_const
    · obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
      have hi' : i ∈ Finset.Icc 1 (N-1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      apply contDiffOn_univ.mp
      exact (P.mean_smooth i hi').snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨t.property,mem_univ _⟩)
  let F (i : ℕ) : Space → ℝ := (freq⁻¹)^i • V i
  have hF (i : ℕ) (hi : i ∈ I) : ContDiff ℝ ∞ (F i) := by
    change ContDiff ℝ ∞ (fun y => (freq⁻¹)^i • V i y)
    exact (hV i hi).const_smul ((freq⁻¹)^i)
  refine ⟨ContDiff.sum hF,?_⟩
  intro m x
  let W := weight (m+2) (max P.A 33) P.r
  have hW : 0 ≤ W := by dsimp only [W,weight]; have := P.radius_one_le; positivity
  have hχ := (conjugatingWeight_pos a R x).le
  have hEach (i : ℕ) (hi : i ∈ I) : χ x*‖iteratedFDeriv ℝ m (V i) x‖ ≤
      (3:ℝ)^m*C₀*P.meanCap i 0*W := by
    calc
      _ ≤ χ x*∑ w : Fin m → Fin 3, ‖coordinateJet (V i) (List.ofFn w) x‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_coordinateJets (hV i hi) m x) hχ
      _ ≤ ∑ _w : Fin m → Fin 3, C₀*P.meanCap i 0*W := by
        rw [mul_sum]
        apply sum_le_sum
        intro w _
        simpa only [coordinateJet,V,W,List.length_ofFn] using pay P hT ha hR i hi t (List.ofFn w) x
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        ring
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hTerm (i : ℕ) (hi : i ∈ I) : χ x*‖iteratedFDeriv ℝ m (F i) x‖ ≤
      ((3:ℝ)^m*C₀*P.meanCap i 0*W)*(freq^2)⁻¹ := by
    change χ x*‖iteratedFDeriv ℝ m ((freq⁻¹)^i • V i) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hV i hi).of_le hm).contDiffAt,norm_smul,
      Real.norm_of_nonneg (pow_nonneg hinv _)]
    have hInv : (freq⁻¹)^i ≤ (freq^2)⁻¹ :=
      (pow_le_pow_of_le_one hinv hinv₁ (Finset.mem_Icc.mp hi).1).trans_eq (inv_pow _ _)
    calc
      _ = (freq⁻¹)^i*(χ x*‖iteratedFDeriv ℝ m (V i) x‖) := by ring
      _ ≤ _ := (mul_le_mul hInv (hEach i hi) (mul_nonneg hχ (norm_nonneg _)) (inv_nonneg.mpr (sq_nonneg _))).trans_eq
        (by ring)
  change χ x*‖iteratedFDeriv ℝ m (fun y => ∑ i ∈ I, F i y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((hF i hi).of_le hm).contDiffAt)]
  calc
    _ ≤ ∑ i ∈ I, χ x*‖iteratedFDeriv ℝ m (F i) x‖ :=
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hχ).trans_eq (mul_sum _ _ _)
    _ ≤ ∑ i ∈ I, ((3:ℝ)^m*C₀*P.meanCap i 0*W)*(freq^2)⁻¹ := sum_le_sum hTerm
    _ = _ := by
      simp only [sum_mul,mul_sum]
      ring

end ChaplyginBlowup.Acoustic
