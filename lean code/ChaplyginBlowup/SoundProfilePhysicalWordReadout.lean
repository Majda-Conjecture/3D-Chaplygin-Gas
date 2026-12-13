import ChaplyginBlowup.SoundProfileTransverseSpatialBudget
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! Read a scalar-indexed spatial-angle word from the finite jet of the
same closed time slice. For the word, the weighted cylinder measure is
equivalent to putting the original radial weight inside the norm. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap Function
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem profileCylinder_eLpNorm_weight_smul_two {a R : ℝ} {f : Space × ℝ → E}
    (hf : Continuous f) :
    let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let w (x : Space × ℝ) := conjugatingWeight a R x.1
    eLpNorm (fun x => w x • f x) 2 μ = eLpNorm f 2 (profileCylinderMeasure a R) := by
  intro μ w
  have hy (x : Space × ℝ) : 0 ≤ w x := (conjugatingWeight_pos a R x.1).le
  have hρ : Measurable (fun x : Space => ENNReal.ofReal ((conjugatingWeight a R x)^2)) :=
    ENNReal.measurable_ofReal.comp ((conjugatingWeight_contDiff a R).continuous.pow 2).measurable
  have hρμ : Measurable (fun x : Space × ℝ => ENNReal.ofReal ((w x)^2)) := hρ.comp measurable_fst
  have hμ : profileCylinderMeasure a R = μ.withDensity (fun x => ENNReal.ofReal ((w x)^2)) := by
    dsimp only [μ,w,profileCylinderMeasure,densityMeasure]
    rw [restrict_Ico_eq_restrict_Ioc,prod_withDensity_left hρ]
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat,ENNReal.rpow_two]
  apply congrArg (fun n : ℝ≥0∞ => n^(1/(2:ℝ)))
  rw [hμ,lintegral_withDensity_eq_lintegral_mul μ hρμ (hf.enorm.measurable.pow_const (2:ℕ))]
  apply lintegral_congr
  intro x
  simp only [enorm_smul,Real.enorm_of_nonneg (hy x),mul_pow,Pi.mul_apply,ENNReal.ofReal_pow (hy x)]

theorem profileCylinder_memLp_weight_smul_two {a R : ℝ} {f : Space × ℝ → E}
    (hf : Continuous f) (h : MemLp f 2 (profileCylinderMeasure a R)) :
    let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let w (x : Space × ℝ) := conjugatingWeight a R x.1
    MemLp (fun x => w x • f x) 2 μ ∧
      lpNorm (fun x => w x • f x) 2 μ = lpNorm f 2 (profileCylinderMeasure a R) := by
  intro μ w
  have hw : Continuous w := (conjugatingWeight_contDiff a R).continuous.comp continuous_fst
  have he := profileCylinder_eLpNorm_weight_smul_two (a := a) (R := R) hf
  have hMeas : AEStronglyMeasurable (fun x => w x • f x) μ := (hw.smul hf).aestronglyMeasurable
  exact ⟨⟨hMeas,he.trans_lt h.eLpNorm_lt_top⟩,by rw [← toReal_eLpNorm hMeas,← toReal_eLpNorm h.1,he]⟩

private theorem orderedDerivative_preserves_translation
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

theorem profile_physicalWord_le_cylinderJet {T a R : ℝ} (hT : 0 < T)
    (F : ℝ × (Space × ℝ) → E) (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (hPer : ∀ (u : Icc (0:ℝ) T) (x : Space), Periodic (fun θ => F (u,(x,θ))) (2*Real.pi))
    (t : Icc (0:ℝ) T) (k m : ℕ) (q : ℝ) (v : Fin m → Fin 4) (H₂ H₀ : ℝ) :
    let d := transverseLabelAngleAxis
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let J := profileSlabTimeWordJet d q F k t m
    let f (x : Space × ℝ) := q • orderedDerivative (List.ofFn (d ∘ v)) (profileSlabTimeSlice T F k t) x
    let weighted (x : Space × ℝ) := conjugatingWeight a R x.1 • f x
    MemLp J 2 (profileCylinderMeasure a R) → lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂ →
    MemLp J ∞ (profileCylinderMeasure 0 R) → lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀ →
    (∀ x θ, ‖f (x,θ)‖ ≤ H₀) ∧
      MemLp weighted 2 ν ∧ lpNorm weighted 2 ν ≤ H₂ := by
  intro d ν J f weighted hJ₂ h₂ hJ₀ h₀
  have hJ : Continuous J := continuous_orderedWordJet_smul d q (profileSlabTimeSlice_contDiff hT hF k t) m
  let ev : FiniteL2Array (Fin m → Fin 4) E →L[ℝ] E := PiLp.proj 2 (fun _ : Fin m → Fin 4 => E) v
  have hf : Continuous f := ev.continuous.comp hJ
  have hLe (x : Space × ℝ) : ‖f x‖ ≤ ‖J x‖ := PiLp.norm_apply_le (J x) v
  have hMem : MemLp f 2 (profileCylinderMeasure a R) := hJ₂.mono hf.aestronglyMeasurable (.of_forall hLe)
  have hCap : lpNorm f 2 (profileCylinderMeasure a R) ≤ H₂ := by
    have h := lpNorm_mono_real hJ₂.norm hLe
    rw [lpNorm_norm hJ₂.1] at h
    exact h.trans h₂
  obtain ⟨hLp,hEq⟩ := profileCylinder_memLp_weight_smul_two hf hMem
  refine ⟨?_,hLp,hEq.le.trans hCap⟩
  intro x θ
  let P := 2*Real.pi
  have hP : 0 < P := by dsimp only [P]; positivity
  have hSlice (y : Space × ℝ) :
      profileSlabTimeSlice T F k t (y+(0,P)) = profileSlabTimeSlice T F k t y := by
    rcases y with ⟨y,φ⟩
    apply iteratedDerivWithin_congr _ t.property
    intro u hu
    simpa only [Prod.mk_add_mk,add_zero,P] using hPer ⟨u,hu⟩ y φ
  have hPeriodic : Periodic (fun θ => f (x,θ)) P := by
    intro β
    have h := orderedDerivative_preserves_translation (profileSlabTimeSlice T F k t) P hSlice
      (List.ofFn (d ∘ v)) (x,β)
    exact congrArg (q • ·) (by simpa only [Prod.mk_add_mk,add_zero] using h)
  rw [← hPeriodic.sub_zsmul_eq (x := θ) (toIcoDiv hP 0 θ)]
  have hθ : θ-toIcoDiv hP 0 θ • P ∈ Icc 0 P := Ico_subset_Icc_self (toIcoMod_mem_Ico' hP θ)
  exact (hLe _).trans (profileCylinder_pointwise_le_of_lpNorm_top hJ hJ₀ h₀ x _ hθ)

end ChaplyginBlowup.Acoustic
