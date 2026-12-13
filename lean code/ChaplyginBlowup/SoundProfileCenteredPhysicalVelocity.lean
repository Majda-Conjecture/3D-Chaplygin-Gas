import ChaplyginBlowup.SoundProfileCenteredMixedBounds
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! Center the full acoustic fibre before applying a contractive readout.
The angular normalization cancels in the L2 comparison on the actual
period measure. The comparison amplitude is fixed at the slice time. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle

private theorem centredArray_period_l2 {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {μ : Measure Space} [SFinite μ] (F : ℝ × (Space × ℝ) → AcousticFibre)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (j m : ℕ) (t : Icc (0:ℝ) T) :
    let ν := μ.prod ((volume : Measure ℝ).restrict (Ico 0 p))
    let C (z : ℝ × (Space × ℝ)) := F z - averageOf p (fun θ => F (z.1,(z.2.1,θ)))
    let U (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) z m
    let V (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T C j t) z m
    MemLp U 2 ν → MemLp V 2 ν ∧ lpNorm V 2 ν ≤ 2*lpNorm U 2 ν := by
  intro ν C U V hU
  let c : ℝ≥0 := p.toNNReal
  have hc : c ≠ 0 := ne_of_gt (by simpa only [c,Real.toNNReal_pos] using hp)
  have hp₀ : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hν : μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)) = (c⁻¹:ℝ≥0) • ν := by
    rw [← restrict_Ico_eq_restrict_Ioc, ← show (↑c : ℝ≥0∞) = ENNReal.ofReal p from rfl,
      ← ENNReal.coe_inv hc, Measure.prod_smul_right]
    rfl
  have hscaled : MemLp U 2 ((c⁻¹:ℝ≥0) • ν) := hU.smul_measure ENNReal.coe_ne_top
  have h := (profile_centered_mixedArray_bounds hT hp (μ := μ) F hF j m t).2
  change (MemLp U 2 (μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))) →
    MemLp V 2 (μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))) ∧
    lpNorm V 2 (μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))) ≤
      2*lpNorm U 2 (μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)))) at h
  rw [hν] at h
  obtain ⟨hV,hN⟩ := h hscaled
  have hV' : MemLp V 2 ν := by
    have hs := hV.smul_measure (c := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    change MemLp V 2 (ENNReal.ofReal p • ((↑(c⁻¹) : ℝ≥0∞) • ν)) at hs
    rwa [ENNReal.coe_inv hc,show (↑c : ℝ≥0∞) = ENNReal.ofReal p from rfl,
      smul_smul,ENNReal.mul_inv_cancel hp₀ ENNReal.ofReal_ne_top,one_smul] at hs
  refine ⟨hV',?_⟩
  rw [lpNorm_smul_measure_of_ne_top (by norm_num), lpNorm_smul_measure_of_ne_top (by norm_num)] at hN
  let k := ((c⁻¹ : ℝ≥0) ^ (ENNReal.toReal 2)⁻¹ : ℝ≥0)
  have hk : 0 < (k:ℝ) := by
    have hcPos : 0 < (c⁻¹:ℝ≥0) := inv_pos.mpr (pos_of_ne_zero hc)
    exact_mod_cast NNReal.rpow_pos hcPos
  change (k:ℝ)*lpNorm V 2 ν ≤ 2*((k:ℝ)*lpNorm U 2 ν) at hN
  by_contra! hgt
  exact (mul_lt_mul_of_pos_left hgt hk).not_ge (hN.trans_eq (by ring))

set_option maxHeartbeats 9500000 in
theorem profile_centered_mixedWord_le_of_readout {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {μ : Measure Space} [SFinite μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AcousticFibre →L[ℝ] E) (hL : ‖L‖ ≤ 1) (G H : SoundProfile)
    (t : Icc (0:ℝ) T) (j m : ℕ) (q : ℝ) {Bsup B₂ : ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let A (U : SoundProfile) (w : SpaceTime × ℝ) := U w-averageOf p (fun θ => U (w.1,θ))
    let ν := μ.prod ((volume : Measure ℝ).restrict (Ico 0 p))
    let F := profileSoundFibre H
    let J := profileSlabTimeWordJet d q F j t m
    let W (z : ℝ × (Space × ℝ)) := L (profileSoundFibre (A G) z)
    let K := profileSlabTimeWordJet d q W j t m
    ContDiffOn ℝ ∞ H Ω → EqOn (A G) (A H) Ω →
    (∀ x θ, θ ∈ Icc 0 p → ‖J (x,θ)‖ ≤ Bsup) → MemLp J 2 ν → lpNorm J 2 ν ≤ B₂ →
    (∀ x θ, θ ∈ Icc 0 p → ‖K (x,θ)‖ ≤ 2*Bsup) ∧ MemLp K 2 ν ∧ lpNorm K 2 ν ≤ 2*B₂ := by
  intro S Ω d A ν F J W K hH hEq hSup hJ h₂
  let S' := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
  let M (z : SpaceTime) := averageOf p (fun θ => H (z,θ))
  have hM : ContDiffOn ℝ ∞ M S := (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
    ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hp.le hH).const_smul p⁻¹
  have hAH : ContDiffOn ℝ ∞ (A H) Ω := hH.sub (hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1))
  let C := profileSoundFibre (A H)
  let Fq (z : ℝ × (Space × ℝ)) := q • F z
  let Cq (z : ℝ × (Space × ℝ)) := Fq z-averageOf p (fun θ => Fq (z.1,(z.2.1,θ)))
  have hF : ContDiffOn ℝ ∞ F S' := profileSoundFibre_contDiffOn hH
  have hC : ContDiffOn ℝ ∞ C S' := profileSoundFibre_contDiffOn hAH
  have hFq : ContDiffOn ℝ ∞ Fq S' := hF.const_smul q
  have hCenter : EqOn Cq (fun z => q • C z) S' := by
    intro z hz
    let P : SoundState →L[ℝ] AcousticFibre := q • soundFibreEquiv.toContinuousLinearMap
    let w (θ : ℝ) := H ((z.1,z.2.1),θ)
    have hw : Continuous w := continuousOn_univ.mp (hH.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun θ _ => ⟨⟨hz.1,mem_univ _⟩,mem_univ θ⟩))
    change P (w z.2.2) - averageOf p (fun θ => P (w θ)) = P (w z.2.2 - averageOf p w)
    rw [map_sub]
    unfold averageOf
    rw [map_smul,P.intervalIntegral_comp_comm (hw.intervalIntegrable _ _)]
  have hCq : ContDiffOn ℝ ∞ Cq S' := (hC.const_smul q).congr hCenter
  have hRead : EqOn W (L ∘ C) S' := by
    intro z hz
    exact congrArg (fun F => L (soundFibreEquiv F)) (hEq (show ((z.1,z.2.1),z.2.2) ∈ Ω from ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩))
  have hSliceW : profileSlabTimeSlice T W j t = L ∘ profileSlabTimeSlice T C j t := by
    rw [← profileSlabTimeSlice_map hT L hC]
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hRead (show (s,x) ∈ S' from ⟨hs,mem_univ _⟩)) t.property
  have hScaledSlice {U : ℝ × (Space × ℝ) → AcousticFibre} (hU : ContDiffOn ℝ ∞ U S') :
      profileSlabTimeSlice T (fun z => q • U z) j t = fun x => q • profileSlabTimeSlice T U j t x :=
    profileSlabTimeSlice_map hT (q • ContinuousLinearMap.id ℝ AcousticFibre) hU j t
  have hSliceCq : profileSlabTimeSlice T Cq j t = fun x => q • profileSlabTimeSlice T C j t x := by
    rw [← hScaledSlice hC]
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hCenter (show (s,x) ∈ S' from ⟨hs,mem_univ _⟩)) t.property
  have hArray {U : ℝ × (Space × ℝ) → AcousticFibre} (hU : ContDiffOn ℝ ∞ U S') (x : Space × ℝ) :
      orderedWordJet d (fun y => q • profileSlabTimeSlice T U j t y) x m =
        q • orderedWordJet d (profileSlabTimeSlice T U j t) x m := by
    simpa only [one_smul,Pi.smul_apply] using congrFun
      (orderedWordJet_const_smul d q 1 (profileSlabTimeSlice_contDiff hT hU j t) m) x
  have hJq : (fun z => orderedWordJet d (profileSlabTimeSlice T Fq j t) z m) = J := by
    funext z
    change orderedWordJet d (profileSlabTimeSlice T (fun z => q • F z) j t) z m = _
    rw [hScaledSlice hF]
    exact hArray hF z
  let Jc (z : Space × ℝ) := orderedWordJet d (profileSlabTimeSlice T Cq j t) z m
  have hJc (z : Space × ℝ) : Jc z = q • orderedWordJet d (profileSlabTimeSlice T C j t) z m := by
    dsimp only [Jc]
    rw [hSliceCq]
    exact hArray hC z
  have hContract (z : Space × ℝ) : ‖K z‖ ≤ ‖Jc z‖ := by
    change ‖q • orderedWordJet d (profileSlabTimeSlice T W j t) z m‖ ≤ ‖Jc z‖
    rw [hSliceW,hJc,norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_orderedWordJet_map_le d L
      (profileSlabTimeSlice_contDiff hT hC j t) m z).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) (norm_nonneg _)
  have hKCont : Continuous K := by
    change Continuous (fun z => q • orderedWordJet d (profileSlabTimeSlice T W j t) z m)
    rw [hSliceW]
    exact continuous_orderedWordJet_smul d q (L.contDiff.comp (profileSlabTimeSlice_contDiff hT hC j t)) m
  have hPoint := (profile_centered_mixedArray_bounds hT hp (μ := μ) Fq hFq j m t).1 (fun _ => Bsup)
  have hPoint' : ∀ x θ, θ ∈ Icc 0 p → ‖Jc (x,θ)‖ ≤ 2*Bsup := fun x θ hθ =>
    hPoint (fun x θ hθ => by rw [← hJq] at hSup; exact hSup x θ hθ) x θ hθ
  have hJqLp : MemLp (fun z => orderedWordJet d (profileSlabTimeSlice T Fq j t) z m) 2 ν := by
    rw [hJq]
    exact hJ
  have hNorm := centredArray_period_l2 hT hp (μ := μ) Fq hFq j m t hJqLp
  have hNorm' : MemLp Jc 2 ν ∧ lpNorm Jc 2 ν ≤ 2*lpNorm J 2 ν := by
    change MemLp Jc 2 ν ∧ lpNorm Jc 2 ν ≤
      2*lpNorm (fun z => orderedWordJet d (profileSlabTimeSlice T Fq j t) z m) 2 ν at hNorm
    rwa [hJq] at hNorm
  have hK := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hKCont.aestronglyMeasurable hNorm'.1 zero_le_one
    (fun z => by rw [one_mul]; exact hContract z)
  exact ⟨fun x θ hθ => (hContract (x,θ)).trans (hPoint' x θ hθ),hK.1,
    (hK.2.trans (by rw [one_mul]; exact hNorm'.2)).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))⟩

theorem profile_centeredVelocity_mixedWord_le {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {μ : Measure Space} [SFinite μ] (G H : SoundProfile)
    (t : Icc (0:ℝ) T) (j m : ℕ) (q : ℝ) {Bsup B₂ : ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let A (U : SoundProfile) (w : SpaceTime × ℝ) := U w-averageOf p (fun θ => U (w.1,θ))
    let ν := μ.prod ((volume : Measure ℝ).restrict (Ico 0 p))
    let F := profileSoundFibre H
    let J := profileSlabTimeWordJet d q F j t m
    let W (z : ℝ × (Space × ℝ)) := (A G ((z.1,z.2.1),z.2.2)).fst
    let K := profileSlabTimeWordJet d q W j t m
    ContDiffOn ℝ ∞ H Ω → EqOn (A G) (A H) Ω →
    (∀ x θ, θ ∈ Icc 0 p → ‖J (x,θ)‖ ≤ Bsup) → MemLp J 2 ν → lpNorm J 2 ν ≤ B₂ →
    (∀ x θ, θ ∈ Icc 0 p → ‖K (x,θ)‖ ≤ 2*Bsup) ∧ MemLp K 2 ν ∧ lpNorm K 2 ν ≤ 2*B₂ := by
  let L := WithLp.sndL 2 ℝ ℝ Space
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖x.snd‖ ≤ 1*‖x‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x
  exact profile_centered_mixedWord_le_of_readout hT hp L hL G H t j m q

end ChaplyginBlowup.Acoustic
