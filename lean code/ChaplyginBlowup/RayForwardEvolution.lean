import ChaplyginBlowup.RayHistoryAmplitudeBound
import ChaplyginBlowup.BoundedSlabEvolution

/-! Genuine ray and transverse amplitude paths on the interval on which
the Chaplygin matrix is defined. The phase covector is transported by the
inverse transpose of the actual particle derivative. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 9000000 in
theorem exists_inverse_transpose_ray {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → Space ≃L[ℝ] Space) {M : ℝ → Space →L[ℝ] Space}
    (hF₀ : F 0 = ContinuousLinearEquiv.refl ℝ Space)
    (hM : ContinuousOn M (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (F s : Space →L[ℝ] Space))
      ((M t).comp (F t : Space →L[ℝ] Space)) (Icc 0 T) t)
    {m₀ : Space} (hm₀ : m₀ ≠ 0) :
    ∃ m : ℝ → Space, m 0 = m₀ ∧ ∀ t ∈ Icc 0 T,
      m t ≠ 0 ∧ m t = ((F t).symm : Space →L[ℝ] Space).adjoint m₀ ∧
      HasDerivAt m (-(M t).adjoint (m t)) t := by
  let A (t : ℝ) := -(M t).adjoint
  have hA : ContinuousOn A (Icc 0 T) :=
    ((adjoint (𝕜 := ℝ) (E := Space) (F := Space)).continuous.comp_continuousOn hM).neg
  obtain ⟨m,hm₀',hm,_⟩ := exists_boundedSlabEvolution hT A (fun _ => 0) hA continuousOn_const m₀
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt m (-(M t).adjoint (m t)) t := by
    simpa only [A,neg_apply,add_zero] using hm t ht
  refine ⟨m,hm₀',fun t ht => ⟨?_,?_,hD t ht⟩⟩
  · intro hzero
    have h := frequency_pairing_constant hF (fun s hs => (hD s hs).hasDerivWithinAt) m₀ ht
    rw [hzero,inner_zero_left,hm₀',hF₀,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_apply,real_inner_self_eq_norm_sq] at h
    exact hm₀ (norm_eq_zero.mp ((sq_eq_zero_iff).mp h.symm))
  · rw [← hm₀']
    exact frequency_inverse_transpose F hF₀ hF (fun s hs => (hD s hs).hasDerivWithinAt) ht

/-- The normalized initial covector associated to a desired physical normal. -/
def activationCovector (F : Space ≃L[ℝ] Space) (n : Space) : Space :=
  ‖(F : Space →L[ℝ] Space).adjoint n‖⁻¹ • (F : Space →L[ℝ] Space).adjoint n

theorem activationCovector_norm (F : Space ≃L[ℝ] Space) {n : Space} (hn : n ≠ 0) :
    ‖activationCovector F n‖ = 1 := by
  have hA : (F : Space →L[ℝ] Space).adjoint n ≠ 0 := by
    intro ht
    have h := adjoint_inner_left (F : Space →L[ℝ] Space) (F.symm n) n
    rw [ht,inner_zero_left,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,real_inner_self_eq_norm_sq] at h
    exact hn (norm_eq_zero.mp ((sq_eq_zero_iff).mp h.symm))
  rw [activationCovector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]

theorem inv_adjoint_activationCovector (F : Space ≃L[ℝ] Space) (n : Space) :
    (F.symm : Space →L[ℝ] Space).adjoint (activationCovector F n) =
      ‖(F : Space →L[ℝ] Space).adjoint n‖⁻¹ • n := by
  rw [activationCovector,map_smul]
  congr 1
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,adjoint_inner_left]
  exact congrArg (inner ℝ n) (F.apply_symm_apply y)

theorem activationRayScale_inverse_le (F : Space ≃L[ℝ] Space) (n : Space)
    (hn : ‖n‖ = 1) {K : ℝ} (hF : ‖(F : Space →L[ℝ] Space)‖ ≤ K) :
    (‖(F : Space →L[ℝ] Space).adjoint n‖⁻¹)⁻¹ ≤ K := by
  rw [inv_inv]
  exact ((F : Space →L[ℝ] Space).adjoint.le_opNorm n).trans (by
    simpa only [hn,mul_one,LinearIsometryEquiv.norm_map] using hF)

theorem inverse_transpose_ray_difference_le (F G : Space →L[ℝ] Space)
    (m₀ : Space) (hm₀ : ‖m₀‖ = 1) :
    ‖F.adjoint m₀-G.adjoint m₀‖ ≤ ‖F-G‖ := by
  have h := (F-G).adjoint.le_opNorm m₀
  rw [LinearIsometryEquiv.norm_map,hm₀,mul_one] at h
  simpa only [map_sub,sub_apply] using h

private theorem amplitudeRhs_sub (M : Space →L[ℝ] Space) (m x y : Space) :
    amplitudeRhs M m (x-y) = amplitudeRhs M m x-amplitudeRhs M m y := by
  simp only [amplitudeRhs,map_sub,inner_sub_right,mul_sub,sub_div,sub_smul]
  abel

theorem amplitudeRhs_lipschitz (M : Space →L[ℝ] Space) (m : Space) {L : ℝ≥0}
    (hL : ‖M‖ ≤ L) : LipschitzWith L (amplitudeRhs M m) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← amplitudeRhs_sub,amplitudeRhs_norm]
  exact M.le_of_opNorm_le hL _

set_option maxHeartbeats 12000000 in
theorem exists_transverse_amplitude {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {M : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hM : ContinuousOn M (Icc a b))
    (hm : ∀ t ∈ Icc a b, HasDerivAt m (-(M t).adjoint (m t)) t)
    (hmN : ∀ t ∈ Icc a b, m t ≠ 0)
    {u₀ : Space} (hu₀ : ⟪m t₀,u₀⟫_ℝ = 0) :
    ∃ u : ℝ → Space, u t₀ = u₀ ∧
      (∀ t ∈ Icc a b, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
      (∀ t ∈ Icc t₀ b, ⟪m t,u t⟫_ℝ = 0) := by
  let p (t : ℝ) := (projIcc a b (ht₀.1.trans ht₀.2) t : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpM (t : ℝ) : p t ∈ Icc a b := (projIcc a b (ht₀.1.trans ht₀.2) t).prop
  have hpE (t : ℝ) (ht : t ∈ Icc a b) : p t = t := by simp only [p,projIcc_of_mem _ ht]
  have hmc : ContinuousOn m (Icc a b) := fun t ht => (hm t ht).continuousAt.continuousWithinAt
  have hCm : Continuous (m ∘ p) :=
    continuousOn_univ.mp (hmc.comp hp.continuousOn (fun t _ => hpM t))
  have hCM : Continuous (M ∘ p) :=
    continuousOn_univ.mp (hM.comp hp.continuousOn (fun t _ => hpM t))
  let f (t : ℝ) := amplitudeRhs (M (p t)) (m (p t))
  have hC : Continuous (Function.uncurry f) := by
    have hs := hCm.comp (continuous_fst : Continuous (Prod.fst : ℝ × Space → ℝ))
    have hL := (hCM.comp continuous_fst).clm_apply (continuous_snd : Continuous (Prod.snd : ℝ × Space → Space))
    have hc := (hs.inner hL).const_mul (2:ℝ)
    have hd := hs.norm.pow 2
    have hh : ∀ z : ℝ × Space, ‖m (p z.1)‖^2 ≠ 0 :=
      fun z => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hmN _ (hpM _)))
    exact hL.neg.add ((hc.div hd hh).smul hs)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  let L : ℝ≥0 := ⟨max K 0,le_max_right _ _⟩
  have hLip (t : ℝ) : LipschitzWith L (f t) :=
    amplitudeRhs_lipschitz _ _ ((hK _ (hpM t)).trans (le_max_left _ _))
  obtain ⟨u,hu,hU⟩ := EulerPacketExistence.exists_solution_on_compact_interval
    (⟨t₀,ht₀⟩ : Icc a b) hC hLip u₀
  have hDer (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t := by
    simpa only [f,hpE t ht] using hU t ht
  have hsub : Icc t₀ b ⊆ Icc a b := fun _ ht => ⟨ht₀.1.trans ht.1,ht.2⟩
  refine ⟨u,hu,hDer,fun t ht => ?_⟩
  have h := inner_constant M m u (fun t hs => hmN t (hsub hs))
    (fun t hs => (hm t (hsub hs)).hasDerivWithinAt)
    (fun t hs => (hDer t (hsub hs)).hasDerivWithinAt) ht
  rw [h,hu,hu₀]

set_option maxHeartbeats 10500000 in
theorem extend_amplitude_from_history {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    {M : ℝ → Space →L[ℝ] Space} {m u_history : ℝ → Space}
    (hM : ContinuousOn M (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (-(M t).adjoint (m t)) t)
    (hmN : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (hD : ∀ t ∈ Icc 0 t₀, HasDerivAt u_history (amplitudeRhs (M t) (m t) (u_history t)) t)
    (hTan : ∀ t ∈ Icc 0 t₀, ⟪m t,u_history t⟫_ℝ = 0) :
    ∃ u : ℝ → Space, EqOn u u_history (Icc 0 t₀) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
      ∀ t ∈ Icc 0 T, ⟪m t,u t⟫_ℝ = 0 := by
  obtain ⟨u,hu,hD',hTan'⟩ := exists_transverse_amplitude ht₀ hM hm hmN (hTan _ ⟨ht₀.1,le_rfl⟩)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  let L : ℝ≥0 := ⟨max K 0,le_max_right _ _⟩
  let f (t : ℝ) := amplitudeRhs (M t) (m t)
  have hSub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hPast : EqOn u u_history (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_left (v := f) (s := fun _ => (univ : Set Space))
      (K := L) (fun t ht => (amplitudeRhs_lipschitz _ _
        ((hK t (hSub (Ioc_subset_Icc_self ht))).trans (le_max_left _ _))).lipschitzOnWith)
      (fun t ht => (hD' t (hSub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hD' t (hSub (Ioc_subset_Icc_self ht))).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _) hu
  refine ⟨u,hPast,hD',fun t ht => ?_⟩
  rcases le_total t t₀ with h | h
  · have hp : t ∈ Icc 0 t₀ := ⟨ht.1,h⟩
    rw [hPast hp]
    exact hTan t hp
  · exact hTan' t ⟨h,ht.2⟩

end ChaplyginBlowup.Ray
