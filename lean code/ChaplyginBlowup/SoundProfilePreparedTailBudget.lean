import ChaplyginBlowup.SoundProfileSoundTailHessian
import ChaplyginBlowup.SoundProfileCylinderSoundSpatialJets
import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts

/-! The slow remainder's physical jet caps come from the actual finite
prefix. The mean uses its own closed-slot budget and no fast phase. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 19000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_soundTail_of_completedWords
    {T w R Peak : ℝ} {N : ℕ} (hN : 2 ≤ N) {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp lead)
    (hT : 0 < T) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    {freq D : ℝ} (hf : 1 ≤ freq) (hD : 0 ≤ D) (t : Icc (0:ℝ) T) (x : Space) :
    let φ₀ (y : Space) := φ (t,y)
    let z₂ (y : Space) := (P.mean 2 (t,y)).snd
    let V (i : ℕ) (z : Space × ℝ) := (P.mean i (t,z.1)+P.oscillation i ((t,z.1),z.2)).snd
    let r (y : Space) := (freq^2)⁻¹*z₂ y+∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^j*V j (y,freq*φ₀ y)
    let J := (Finset.Icc 3 N).card
    let L := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let W := ‖L‖*(16*weight 2 P.A P.r)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let M := W*P.meanCap 2 0
    let C := W*Bword
    ContDiff ℝ ∞ φ₀ →
    (∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ₀ y)) x‖ ≤ D^i) →
    ContDiff ℝ ∞ r ∧ |r x| ≤ (M+(J:ℝ)*C)*(freq^2)⁻¹ ∧
      ‖gradient r x‖ ≤ (M+(J:ℝ)*C*D)*(freq^2)⁻¹ ∧
      ‖fderiv ℝ (gradient r) x‖ ≤ M*(freq^2)⁻¹+(J:ℝ)*2*C*D^2*freq⁻¹ := by
  intro φ₀ z₂ V r J L W Bword M C hφ hφD
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  have hW : 0 ≤ W := by dsimp only [W,weight]; have := P.radius_one_le; positivity
  have hM : 0 ≤ M := mul_nonneg hW (P.caps_nonneg 2 0).1
  obtain ⟨hBword,_,hWord,_⟩ := P.preparedLevelReadouts hT hPeak hAmp
  have hB₀ : 0 ≤ Bword := zero_le_one.trans hBword
  have hC : 0 ≤ C := mul_nonneg hW hB₀
  have hPay {B : ℝ} (hB : 0 ≤ B) (m : ℕ) (hm : m ≤ 2) :
      ‖L‖*(4^m*(B*weight m P.A P.r)) ≤ W*B := by
    have h₄ : (4:ℝ)^m ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hm).trans_eq (by norm_num)
    have hWeight := weight_mono_order P.exponent_nonneg P.radius_one_le hm
    have h₂ : 0 ≤ B*weight m P.A P.r := by unfold weight; have := P.radius_one_le; positivity
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h₄ (mul_le_mul_of_nonneg_left hWeight hB) h₂ (by norm_num))
      (norm_nonneg _)).trans_eq (by dsimp only [W]; ring)
  have hV (i : ℕ) (hi : i ∈ Finset.Icc 3 N) (m : ℕ) (hm : m ≤ 2) :
      ‖iteratedFDeriv ℝ m (V i) (x,freq*φ₀ x)‖ ≤ C := by
    have hi' : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(by decide : 1 ≤ 3).trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
    obtain ⟨hSmooth,hPer,_,_⟩ := P.completedStateWords hT hAmp i hi'
    have hRaw := cylinderSoundSpatialJets_of_closedWords hT (fun z => P.mean i z.1+P.oscillation i z) 2
      (fun m => Bword*weight m P.A P.r) hSmooth hPer (fun t m _ => by
        have h := hWord i hi' t 0 (by decide) m
        simpa only [inv_one,Nat.add_zero] using h.2.2) t (x,freq*φ₀ x) m hm
    exact hRaw.trans (hPay hB₀ m hm)
  have hMean (m : ℕ) (hm : m ≤ 2) : ‖iteratedFDeriv ℝ m z₂ x‖ ≤ M := by
    by_cases he : N=2
    · have h0 : P.mean 2 = 0 := by rw [← he]; exact P.mean_incoming_zero
      have hz : z₂ = (fun _ => (0:ℝ)) := by simp [z₂,h0]
      rw [hz,iteratedFDeriv_fun_zero]
      simpa only [Pi.zero_apply,norm_zero] using hM
    · have h₂ : 2 ∈ Finset.Icc 1 (N-1) := Finset.mem_Icc.mpr ⟨by decide,by omega⟩
      let Z : SoundProfile := P.mean 2 ∘ Prod.fst
      have hZ : ContDiffOn ℝ ∞ Z Ω := (P.mean_smooth 2 h₂).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
      have hRaw := cylinderSoundSpatialJets_of_closedWords hT Z 2 (fun m => P.meanCap 2 0*weight m P.A P.r)
        hZ (fun _ _ _ => rfl) (fun t m _ => by
          have h := P.mean_bounds 2 h₂ t 0 (Nat.zero_le _) m
          simpa only [inv_one,Nat.add_zero] using h.2.2) t (x,0) m hm
      let G (z : Space × ℝ) := (Z ((t,z.1),z.2)).snd
      have hG : ContDiff ℝ ∞ G := by
        apply ContDiff.snd
        apply contDiffOn_univ.mp
        refine hZ.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn) ?_
        exact fun _ _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
      let I := inl ℝ Space ℝ
      have hI : z₂ = G ∘ I := rfl
      have hTop : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
      rw [hI,I.iteratedFDeriv_comp_right hG x hTop]
      have hmI := (iteratedFDeriv ℝ m G (I x)).norm_compContinuousLinearMap_le (fun _ => I)
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hmI
      refine hmI.trans ?_
      have hNorm : ‖I‖^m ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_inl_le_one ℝ Space ℝ) m).trans_eq (one_pow _)
      exact ((mul_le_mul_of_nonneg_left hNorm (norm_nonneg (iteratedFDeriv ℝ m G (I x)))).trans_eq (mul_one _)).trans
        (hRaw.trans (hPay (P.caps_nonneg 2 0).1 m hm))
  have hValue : |z₂ x| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hMean 0 (by decide)
  have hGrad : ‖gradient z₂ x‖ ≤ M := by
    have h := hMean 1 (by decide)
    rw [norm_iteratedFDeriv_one,← toDual_gradient,(toDual ℝ Space).norm_map] at h
    exact h
  exact P.phaseGraph_soundTail_physical_bounds hN hf hD hC t x hφ hφD hV hValue hGrad (hMean 2 le_rfl)

end ChaplyginBlowup.Acoustic
