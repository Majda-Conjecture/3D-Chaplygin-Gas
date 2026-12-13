import ChaplyginBlowup.SoundProfilePhysicalWordReadout
import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! Read global pointwise mixed jets from the normalized cylinder bound
on the same periodic oscillation. -/

noncomputable section

open Set Finset MeasureTheory Function
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem orderedCylinderWord_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space × ℝ → E) (p : ℝ) (h : ∀ x, f (x+(0,p)) = f x)
    (l : List (Space × ℝ)) : ∀ x, orderedDerivative l f (x+(0,p)) = orderedDerivative l f x := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    let f' := orderedDerivative l f
    have he : (fun y => f' (y+(0,p))) = f' := funext ih
    intro x
    change fderiv ℝ f' (x+(0,p)) d = fderiv ℝ f' x d
    rw [← fderiv_comp_add_right,he]

theorem norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top {T R H : ℝ} (hT : 0 < T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × (Space × ℝ) → E)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (hPer : ∀ (t : Icc (0:ℝ) T) (x : Space), Periodic (fun θ => F (t,(x,θ))) (2*Real.pi))
    (t : Icc (0:ℝ) T) (k m : ℕ) (q : ℝ) :
    let J := profileSlabTimeWordJet transverseLabelAngleAxis q F k t m
    MemLp J ∞ (profileCylinderMeasure 0 R) → lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H →
    ∀ z, ‖J z‖ ≤ H := by
  intro J hLp hCap
  let P := 2*Real.pi
  have hP : 0 < P := by dsimp only [P]; positivity
  have hJ : Continuous J := continuous_orderedWordJet_smul _ q (profileSlabTimeSlice_contDiff hT hF k t) m
  have hSlice (y : Space × ℝ) :
      profileSlabTimeSlice T F k t (y+(0,P)) = profileSlabTimeSlice T F k t y := by
    rcases y with ⟨y,φ⟩
    apply iteratedDerivWithin_congr _ t.property
    intro u hu
    simpa only [Prod.mk_add_mk,add_zero,P] using hPer ⟨u,hu⟩ y φ
  rintro ⟨x,θ⟩
  have hPeriodic : Periodic (fun φ => J (x,φ)) P := by
    intro φ
    apply PiLp.ext
    intro w
    have h := orderedCylinderWord_periodic (profileSlabTimeSlice T F k t) P hSlice
      (List.ofFn (transverseLabelAngleAxis ∘ w)) (x,φ)
    exact congrArg (q • ·) (by simpa only [Prod.mk_add_mk,add_zero] using h)
  rw [← hPeriodic.sub_zsmul_eq (x := θ) (toIcoDiv hP 0 θ)]
  have hθ : θ-toIcoDiv hP 0 θ • P ∈ Icc 0 P := Ico_subset_Icc_self (toIcoMod_mem_Ico' hP θ)
  exact profileCylinder_pointwise_le_of_lpNorm_top hJ hLp hCap x _ hθ

set_option maxHeartbeats 4400000 in
theorem profile_completed_mixedPointwise_le_of_split {T R a r hm hu A : ℝ} (hT : 0 < T)
    (M : SpaceTime → SoundState) (U : SoundProfile) (t : Icc (0:ℝ) T) (j m : ℕ)
    (q : ℝ) (hq : 0 < q) (hA : q ≤ A) (hhu : 0 ≤ hu) (hr : 0 ≤ r) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (z : SpaceTime × ℝ) := M z.1 + U z
    let JM := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (M ∘ Prod.fst)) j t m
    let JU := profileSlabTimeWordJet transverseLabelAngleAxis q⁻¹ (profileSoundFibre U) j t m
    ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ U Ω →
    (∀ z ∈ S, Periodic (fun θ => U (z,θ)) (2*Real.pi)) →
    (∀ x, ‖JM x‖ ≤ hm*weight (m+j) a r) →
    MemLp JU ∞ (profileCylinderMeasure 0 R) → lpNorm JU ∞ (profileCylinderMeasure 0 R) ≤ hu*weight (m+j) a r →
    ∀ x, ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profileSoundFibre V) j t) x m‖ ≤
      (hm+A*hu)*weight (m+j) a r := by
  intro S Ω V JM JU hM hU hPer hMean hLp hCap x
  have hMF := profileSoundFibre_contDiffOn (hM.comp contDiff_fst.contDiffOn (fun _ hz => hz.1) :
    ContDiffOn ℝ ∞ (M ∘ Prod.fst) Ω)
  have hUF := profileSoundFibre_contDiffOn hU
  have hPoint := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT (profileSoundFibre U) hUF
    (fun t' y θ => congrArg soundFibreEquiv (hPer (t',y) ⟨t'.property,mem_univ _⟩ θ)) t j m q⁻¹ hLp hCap
  let F : Fin 2 → ℝ × (Space × ℝ) → AcousticFibre := ![profileSoundFibre (M ∘ Prod.fst),profileSoundFibre U]
  have hDiff (i : Fin 2) : ContDiffOn ℝ ∞ (F i) (Icc 0 T ×ˢ (univ : Set (Space × ℝ))) := by
    fin_cases i
    · exact hMF
    · exact hUF
  have hSum : (fun z => ∑ i : Fin 2, F i z) = profileSoundFibre V := by
    funext z
    simp only [Fin.sum_univ_two,F,Matrix.cons_val_zero,Matrix.cons_val_one,profileSoundFibre,V,map_add,Function.comp_apply]
  have hRead := profileSlabTimeWordJet_fun_sum hT (univ : Finset (Fin 2)) transverseLabelAngleAxis 1 F
    (fun i _ => hDiff i) j t m
  rw [hSum] at hRead
  have hRead' := congrFun hRead x
  simp only [Fin.sum_univ_two,F,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply] at hRead'
  have hUScale : q • JU x = orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre U) j t) x m := by
    change q • (q⁻¹ • _) = _
    rw [smul_smul,mul_inv_cancel₀ hq.ne',one_smul]
  have hSplit : orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profileSoundFibre V) j t) x m =
      JM x + orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profileSoundFibre U) j t) x m := by
    simpa only [JM,profileSlabTimeWordJet,one_smul] using hRead'
  rw [hSplit,← hUScale]
  have hWeight : 0 ≤ weight (m+j) a r := by unfold weight; positivity
  have hScaled : ‖q • JU x‖ ≤ (A*hu)*weight (m+j) a r := by
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact (mul_le_mul_of_nonneg_left (hPoint x) hq.le).trans
      ((mul_le_mul_of_nonneg_right hA (mul_nonneg hhu hWeight)).trans_eq (mul_assoc _ _ _).symm)
  exact (norm_add_le _ _).trans ((add_le_add (hMean x) hScaled).trans_eq (add_mul _ _ _).symm)

theorem profile_soundSpeed_mixedWord_le_of_profile {T : ℝ} (hT : 0 < T) (U : SoundProfile)
    (hU : ContDiffOn ℝ ∞ U ((Icc 0 T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (t : Icc (0:ℝ) T) (j m : ℕ) (q : ℝ) (p : ℝ≥0∞) (ν : Measure (Space × ℝ)) :
    let d := transverseLabelAngleAxis
    let A := profileSlabTimeWordJet d q (profileSoundFibre U) j t m
    let B := profileSlabTimeWordJet d q (fun z => (U ((z.1,z.2.1),z.2.2)).snd) j t m
    MemLp A p ν → MemLp B p ν ∧ lpNorm B p ν ≤ lpNorm A p ν := by
  intro d A B hA
  let L := WithLp.fstL 2 ℝ ℝ Space
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖x.fst‖ ≤ 1*‖x‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) x
  have hDiff := profileSoundFibre_contDiffOn hU
  have hSlice := profileSlabTimeSlice_map hT L hDiff j t
  change profileSlabTimeSlice T (fun z : ℝ × (Space × ℝ) => (U ((z.1,z.2.1),z.2.2)).snd) j t =
    L ∘ profileSlabTimeSlice T (profileSoundFibre U) j t at hSlice
  have hBound (x : Space × ℝ) : ‖B x‖ ≤ ‖A x‖ := by
    change ‖q • orderedWordJet d (profileSlabTimeSlice T (fun z => (U ((z.1,z.2.1),z.2.2)).snd) j t) x m‖ ≤
      ‖q • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre U) j t) x m‖
    simp only [hSlice,norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_orderedWordJet_map_le d L
      (profileSlabTimeSlice_contDiff hT hDiff j t) m x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) (norm_nonneg _)
  have hCont : Continuous B := by
    change Continuous (fun x => q • orderedWordJet d
      (profileSlabTimeSlice T (fun z => (U ((z.1,z.2.1),z.2.2)).snd) j t) x m)
    rw [hSlice]
    exact continuous_orderedWordJet_smul d q (L.contDiff.comp (profileSlabTimeSlice_contDiff hT hDiff j t)) m
  have hNorm := lpNorm_mono_real hA.norm hBound
  rw [lpNorm_norm hA.aestronglyMeasurable] at hNorm
  exact ⟨hA.mono hCont.aestronglyMeasurable (.of_forall hBound),hNorm⟩

end ChaplyginBlowup.Acoustic
