import ChaplyginBlowup.AcousticMollifiedForcing

/-! Bounded Lipschitz sound speed and velocity give bounded Lipschitz coefficients in the acoustic fluxes. -/
noncomputable section

open ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem sound_inv_lipschitz {c : SpaceTime → ℝ} {m : ℝ} (hm : 0 < m) (hc : ∀ z, m ≤ c z)
    {L : ℝ≥0} (hL : LipschitzWith L c) :
    LipschitzWith (⟨(L : ℝ)/(m*m),by positivity⟩ : ℝ≥0) (fun z => (c z)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hz := hm.trans_le (hc z)
  have hw := hm.trans_le (hc w)
  have hs : (c z)⁻¹ - (c w)⁻¹ = (c w-c z)/(c z*c w) := by
    field_simp [hz.ne',hw.ne']
  have hdiff : |c z-c w| ≤ (L : ℝ)*dist z w := by
    simpa only [Real.dist_eq] using hL.dist_le_mul z w
  change dist ((c z)⁻¹) ((c w)⁻¹) ≤ ((L : ℝ)/(m*m))*dist z w
  rw [Real.dist_eq,hs, abs_div, abs_of_pos (mul_pos hz hw), abs_sub_comm]
  calc
    _ ≤ |c z-c w|/(m*m) := div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hm hm)
      (mul_le_mul (hc z) (hc w) hm.le hz.le)
    _ ≤ ((L : ℝ)*dist z w)/(m*m) := div_le_div_of_nonneg_right hdiff (by positivity)
    _ = _ := by ring

private theorem sound_cube_lipschitz {c : SpaceTime → ℝ} {m M : ℝ} (hm : 0 < m)
    (hc : ∀ z, m ≤ c z ∧ c z ≤ M) {L : ℝ≥0} (hL : LipschitzWith L c) :
    LipschitzWith (⟨3*M^2*(L : ℝ),by positivity⟩ : ℝ≥0) (fun z => (c z)^3) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hz := hm.trans_le (hc z).1
  have hw := hm.trans_le (hc w).1
  have hM := hz.trans_le (hc z).2
  have hs : (c z)^3-(c w)^3 = (c z-c w)*((c z)^2+c z*c w+(c w)^2) := by ring
  have hb : (c z)^2+c z*c w+(c w)^2 ≤ 3*M^2 := by
    nlinarith only [pow_le_pow_left₀ hz.le (hc z).2 2, pow_le_pow_left₀ hw.le (hc w).2 2,
      mul_le_mul (hc z).2 (hc w).2 hw.le hM.le, sq_nonneg M]
  have hdiff : |c z-c w| ≤ (L : ℝ)*dist z w := by
    simpa only [Real.dist_eq] using hL.dist_le_mul z w
  change dist ((c z)^3) ((c w)^3) ≤ 3*M^2*(L : ℝ)*dist z w
  rw [Real.dist_eq,hs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c z)^2+c z*c w+(c w)^2)]
  calc
    _ ≤ ((L : ℝ)*dist z w)*(3*M^2) := mul_le_mul hdiff hb (by positivity) (by positivity)
    _ = _ := by ring

/-- The bounds required by Friedrichs' commutator theorem follow from the bounds
on the physical sound and velocity fields. -/
theorem acoustic_fluxMaps_bounded_lipschitz {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {m M N : ℝ} (hm : 0 < m) (hc : ∀ z, m ≤ c z ∧ c z ≤ M) (hv : ∀ z, ‖v z‖ ≤ N)
    {Lc Lv : ℝ≥0} (hlc : LipschitzWith Lc c) (hlv : LipschitzWith Lv v) :
    ∃ (Lv' Ls' : ℝ≥0) (Mv Ms : ℝ),
      LipschitzWith Lv' (fun z => vectorFluxMap (c z) (v z)) ∧
      LipschitzWith Ls' (fun z => scalarFluxMap (c z) (v z)) ∧
      (∀ z, ‖vectorFluxMap (c z) (v z)‖ ≤ Mv) ∧
      (∀ z, ‖scalarFluxMap (c z) (v z)‖ ≤ Ms) := by
  let X := ℝ × Space
  let A : ℝ →L[ℝ] X →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight (snd ℝ ℝ Space)
  let B : Space →L[ℝ] X →L[ℝ] Space := smulRightL ℝ X Space (fst ℝ ℝ Space)
  let C : ℝ →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (fst ℝ ℝ Space)
  let D : Space →L[ℝ] X →L[ℝ] ℝ :=
    ((compL ℝ X Space ℝ).flip (snd ℝ ℝ Space)).comp (innerSL ℝ (E := Space))
  have hi := sound_inv_lipschitz hm (fun z => (hc z).1) hlc
  have hp := sound_cube_lipschitz hm hc hlc
  have hvLip : ∃ K : ℝ≥0, LipschitzWith K (fun z => vectorFluxMap (c z) (v z)) :=
    ⟨_, (A.lipschitz.comp hi).sub (B.lipschitz.comp hlv)⟩
  have hsLip : ∃ K : ℝ≥0, LipschitzWith K (fun z => scalarFluxMap (c z) (v z)) :=
    ⟨_, (C.lipschitz.comp hp).sub (D.lipschitz.comp hlv)⟩
  obtain ⟨Lv',hlv'⟩ := hvLip
  obtain ⟨Ls',hls'⟩ := hsLip
  refine ⟨Lv',Ls',‖A‖*m⁻¹+‖B‖*N,M^3+N,hlv',hls',?_,?_⟩
  · intro z
    have hz := hm.trans_le (hc z).1
    change ‖A ((c z)⁻¹) - B (v z)‖ ≤ _
    have hi : ‖(c z)⁻¹‖ ≤ m⁻¹ := by
      rw [Real.norm_of_nonneg (inv_pos.mpr hz).le]
      exact (inv_le_inv₀ hz hm).mpr (hc z).1
    exact (norm_sub_le _ _).trans (add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv z) (norm_nonneg _))))
  · intro z
    have hz := hm.trans_le (hc z).1
    have hM : 0 ≤ M := hz.le.trans (hc z).2
    unfold scalarFluxMap
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hz.le _)]
      calc
        _ ≤ M^3 * 1 := mul_le_mul (pow_le_pow_left₀ hz.le (hc z).2 3)
          (ContinuousLinearMap.norm_fst_le ℝ ℝ Space) (norm_nonneg _) (pow_nonneg hM _)
        _ = _ := mul_one _
    · refine ((innerSL ℝ (v z)).opNorm_comp_le (snd ℝ ℝ Space)).trans ?_
      rw [innerSL_apply_norm]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Space)).trans (hv z)

end ChaplyginBlowup.Acoustic
