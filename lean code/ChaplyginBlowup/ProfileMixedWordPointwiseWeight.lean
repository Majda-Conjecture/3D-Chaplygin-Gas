import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import Mathlib.MeasureTheory.Measure.Dirac

/-! The mixed product estimate at a single point. This preserves the
total derivative grade on regions where the phase is controlled. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open DerivativeWeight TimeSobolev

variable {D E F G ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [Fintype ι] in
theorem contDiffOn_profileBilinear (B : E →L[ℝ] F →L[ℝ] G) {u : D → E} {v : D → F} {S : Set D}
    (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (fun z => B (u z) (v z)) S :=
  (B.contDiff.comp_contDiffOn hu).clm_apply hv

private theorem lpNorm_const_dirac_top_eq {K : Type*} [NormedAddCommGroup K] (b : K) :
    lpNorm (fun _ : ℝ => b) ∞ (Measure.dirac (0:ℝ)) = ‖b‖ := by
  rw [lpNorm_const ENNReal.top_ne_zero Measure.dirac_ne_zero b]
  simp

set_option maxHeartbeats 2400000 in
theorem norm_profileSlabTimeWordJet_clm_apply_le_totalWeight
    {T : ℝ} (hT : 0 < T) (d : ι → D) (A : ℝ × D → E →L[ℝ] F) (u : ℝ × D → E)
    (t : Icc (0:ℝ) T) (x : D) (m k oA oU : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set D)
    ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ u S →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m,
      ‖orderedWordJet d (profileSlabTimeSlice T A j t) x l‖ ≤ C j * weight (l+j+oA) a r) →
    (∀ j ≤ k, ∀ l ≤ m,
      ‖profileSlabTimeWordJet d q u j t l x‖ ≤ H j * weight (l+j+oU) a r) →
    ‖profileSlabTimeWordJet d q (fun z => A z (u z)) k t m x‖ ≤
      (∑ j ∈ range (k+1), 3 * C j * H (k-j)) * weight (m+k+oA+oU) a r := by
  intro S hA hu hC hH hCoeff hInput
  let B (j : ℕ) := profileSlabTimeSlice T A j t
  let U (j : ℕ) := profileSlabTimeSlice T u j t
  let g (j : ℕ) (y : D) := B j y (U (k-j) y)
  let v (j : ℕ) (y : D) := (k.choose j:ℝ) • g j y
  let V (j : ℕ) := (k.choose j:ℝ) • (q • orderedWordJet d (g j) x m)
  have hB (j : ℕ) : ContDiff ℝ ∞ (B j) := profileSlabTimeSlice_contDiff hT hA j t
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) := profileSlabTimeSlice_contDiff hT hu j t
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := (hB j).clm_apply (hU (k-j))
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) := (hg j).const_smul _
  have hTime : profileSlabTimeSlice T (fun z => A z (u z)) k t =
      fun y => ∑ j ∈ range (k+1), v j y := by
    funext y
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,y)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,y)) (Icc 0 T) S := fun _ hs => ⟨hs,mem_univ y⟩
    have ht := iteratedDerivWithin_clm_apply_eq_sum (uniqueDiffOn_Icc hT)
      (B := fun s => A (s,y)) (w := fun s => u (s,y))
      (hA.comp hPath.contDiffOn hMap) (hu.comp hPath.contDiffOn hMap) k t.property
    simpa only [profileSlabTimeSlice,v,g,B,U,Nat.cast_smul_eq_nsmul] using ht
  have hHead (f : D → E →L[ℝ] F) : ‖orderedWordJet d f x 0‖ = ‖f x‖ := by
    simp [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2]
  let μ : Measure ℝ := Measure.dirac 0
  let _ : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hTerm (j : ℕ) (hj : j ∈ range (k+1)) :
      ‖V j‖ ≤ 3*C j*H (k-j)*weight (m+k+oA+oU) a r := by
    have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
    have h := memLp_and_lpNorm_orderedWordJet_clm_timeSplit_le_totalWeight
      (ν := μ) (p := ∞) le_top isOpen_univ (fun _ : ℝ => x) (fun _ => mem_univ x)
      d (B j) (U (k-j)) q (hB j).contDiffOn (hU (k-j)).contDiffOn m k j oA oU hjk
      ha hr (hC j hjk) (hH _ (Nat.sub_le _ _))
      (fun _ => by simpa only [hHead,zero_add] using hCoeff j hjk 0 (Nat.zero_le _))
      (fun l _ hl _ => hCoeff j hjk l hl)
      (fun l hl => ⟨memLp_const _,by rw [lpNorm_const_dirac_top_eq]; exact hInput _ (Nat.sub_le _ _) l hl⟩)
      aestronglyMeasurable_const
    have hBound := h.2
    change lpNorm (fun _ : ℝ => V j) ∞ (Measure.dirac (0:ℝ)) ≤ _ at hBound
    rw [lpNorm_const_dirac_top_eq] at hBound
    exact hBound
  have hOut : profileSlabTimeWordJet d q (fun z => A z (u z)) k t m x = ∑ j ∈ range (k+1), V j := by
    have e : (fun y => q • orderedWordJet d (profileSlabTimeSlice T (fun z => A z (u z)) k t) y m) =
        ∑ j ∈ range (k+1), (k.choose j:ℝ) • (fun y => q • orderedWordJet d (g j) y m) := by
      rw [hTime,orderedWordJet_fun_sum_smul (range (k+1)) d q v (fun j _ => hv j) m]
      exact sum_congr rfl (fun j _ => orderedWordJet_const_smul d _ q (hg j) m)
    simpa only [Finset.sum_apply,Pi.smul_apply,V] using congrFun e x
  rw [hOut]
  exact (norm_sum_le _ _).trans ((sum_le_sum hTerm).trans_eq (sum_mul _ _ _).symm)

theorem norm_profileSlabTimeWordJet_bilinear_le_of_bound
    {T : ℝ} (hT : 0 < T) (d : ι → D) (B : E →L[ℝ] F →L[ℝ] G)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ y, ‖B y‖ ≤ M * ‖y‖) (u : ℝ × D → E) (v : ℝ × D → F)
    (t : Icc (0:ℝ) T) (x : D) (m k oU oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set D)
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m,
      ‖orderedWordJet d (profileSlabTimeSlice T u j t) x l‖ ≤ C j * weight (l+j+oU) a r) →
    (∀ j ≤ k, ∀ l ≤ m,
      ‖profileSlabTimeWordJet d q v j t l x‖ ≤ H j * weight (l+j+oV) a r) →
    ‖profileSlabTimeWordJet d q (fun z => B (u z) (v z)) k t m x‖ ≤
      (∑ j ∈ range (k+1), 3 * (M * C j) * H (k-j)) * weight (m+k+oU+oV) a r := by
  intro S hu hv hC hH hU hV
  have hNorm : ‖B‖ ≤ M := B.opNorm_le_bound hM hB
  exact norm_profileSlabTimeWordJet_clm_apply_le_totalWeight hT d (B ∘ u) v t x m k oU oV q ha hr
    (fun j => M * C j) H (B.contDiff.comp_contDiffOn hu) hv
    (fun j hj => mul_nonneg hM (hC j hj)) hH
    (fun j hj l hl => by
      rw [profileSlabTimeSlice_map hT B hu,mul_assoc]
      exact (norm_orderedWordJet_map_le d B (profileSlabTimeSlice_contDiff hT hu j t) l x).trans
        ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hU j hj l hl) hM))) hV

end ChaplyginBlowup.Ray
