import ChaplyginBlowup.SoundProfileAngularWordPermutation
import ChaplyginBlowup.SoundProfilePhysicalWordReadout

/-! Assemble the same scalar mixed words into the finite arrays used by
the next recursion step, keeping the normalized amplitude and measure. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

private theorem finite_array_lpNorm_le_of_entries {I D E : Type*} [Fintype I] [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure D} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (J : D → FiniteL2Array I E) (hJ : AEStronglyMeasurable J μ) (B : ℝ)
    (h : ∀ i, MemLp (fun y => J y i) p μ ∧ lpNorm (fun y => J y i) p μ ≤ B) :
    MemLp J p μ ∧ lpNorm J p μ ≤ (Fintype.card I:ℝ)*B := by
  classical
  let E₀ (x : D) (i : I) : FiniteL2Array I E := PiLp.single 2 i (J x i)
  let F (i : I) (x : D) := ‖J x i‖
  have hEntry (x : D) : J x = ∑ i : I, E₀ x i := by
    apply PiLp.ext
    intro i
    change J x i = (PiLp.proj 2 (fun _ : I => E) (𝕜 := ℝ) i) (∑ j : I, E₀ x j)
    rw [map_sum,Finset.sum_eq_single i]
    · change J x i = E₀ x i i
      simp [E₀]
    · intro j _ hj
      change E₀ x j i = 0
      simp [E₀,Ne.symm hj]
    · simp
  have hDom (x : D) : ‖J x‖ ≤ (∑ i : I, F i) x := by
    rw [hEntry x,Finset.sum_apply]
    simpa only [E₀,F,PiLp.norm_single] using norm_sum_le univ (E₀ x)
  have hF : MemLp (∑ i : I, F i) p μ := memLp_finsetSum' _ fun i _ => (h i).1.norm
  refine ⟨hF.mono hJ (Filter.Eventually.of_forall fun x => (hDom x).trans (le_abs_self _)),?_⟩
  refine (lpNorm_mono_real hF hDom).trans ((lpNorm_sum_le (fun i _ => (h i).1.norm) hp).trans ?_)
  calc
    _ ≤ ∑ _i : I, B := sum_le_sum fun i _ => by
      rw [lpNorm_norm (h i).1.aestronglyMeasurable]
      exact (h i).2
    _ = _ := by simp

set_option maxHeartbeats 11000000 in
theorem closedProfile_physical_array_bounds_of_closed_words {T a R H₂ H₀ : ℝ}
    (hT : 0 < T) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀) (P : SoundProfile)
    (t : Icc (0:ℝ) T) (k m : ℕ) (q : ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let J := profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre P) k t m
    let C := (4:ℝ)^m*‖soundFibreEquiv.toContinuousLinearMap‖
    ContDiffOn ℝ ∞ P Ω →
    (∀ h j (l : Fin h → Fin 3), h+j = m →
      let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
      let V (y : Space × ℝ) := q • closedProfileAngleWord t dirs j P y
      (∀ y, ‖V y‖ ≤ H₀) ∧
      eLpNorm (fun y : Space × ℝ => conjugatingWeight a R y.1 • V y) 2 ν ≤ ENNReal.ofReal H₂) →
    MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ C*H₂ ∧
    MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ C*H₀ := by
  intro Ω ν J C hP hInput
  let L := soundFibreEquiv.toContinuousLinearMap
  have hJ : Continuous J := continuous_orderedWordJet_smul transverseLabelAngleAxis q
    (profileSlabTimeSlice_contDiff hT (profileSoundFibre_contDiffOn hP) k t) m
  have hEntry (w : Fin m → Fin 4) :
      (MemLp (fun y => J y w) 2 (profileCylinderMeasure a R) ∧ lpNorm (fun y => J y w) 2 (profileCylinderMeasure a R) ≤ ‖L‖*H₂) ∧
      (MemLp (fun y => J y w) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (fun y => J y w) ∞ (profileCylinderMeasure 0 R) ≤ ‖L‖*H₀) := by
    obtain ⟨h,j,l,hm,he⟩ := profileSlabTimeWordJet_entry_eq_closedProfileAngleWord hT P t k m q w hP
    let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
    let V (y : Space × ℝ) := q • closedProfileAngleWord t dirs j P y
    let K (y : Space × ℝ) := J y w
    have hK : Continuous K := (PiLp.proj 2 (fun _ : Fin m → Fin 4 => AcousticFibre) (𝕜 := ℝ) w).continuous.comp hJ
    have hRead (y : Space × ℝ) : K y = L (V y) := (he y).trans (L.map_smul q _).symm
    obtain ⟨hSup,hNorm⟩ := hInput h j l hm
    have hDom : ∀ᵐ y ∂ν, ‖conjugatingWeight a R y.1 • K y‖ ≤ ‖L‖*‖conjugatingWeight a R y.1 • V y‖ :=
      Filter.Eventually.of_forall fun y => by rw [hRead,← map_smul]; exact L.le_opNorm _
    have hB₂ := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hDom 2).trans (mul_le_mul_right hNorm _)
    rw [profileCylinder_eLpNorm_weight_smul_two (a := a) (R := R) hK,← ENNReal.ofReal_mul (norm_nonneg L)] at hB₂
    have hM₂ : MemLp K 2 (profileCylinderMeasure a R) := ⟨hK.aestronglyMeasurable,hB₂.trans_lt ENNReal.ofReal_lt_top⟩
    have hB₀ : ∀ᵐ y ∂profileCylinderMeasure 0 R, ‖K y‖ ≤ ‖L‖*H₀ :=
      Filter.Eventually.of_forall fun y => by
        rw [hRead]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hSup y) (norm_nonneg L))
    have hM₀ := memLp_top_of_bound hK.aestronglyMeasurable _ hB₀
    refine ⟨⟨hM₂,?_⟩,⟨hM₀,?_⟩⟩
    · rw [← toReal_eLpNorm hM₂.1]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB₂).trans_eq (ENNReal.toReal_ofReal (by positivity))
    · rw [← toReal_eLpNorm hM₀.1,eLpNorm_exponent_top]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hB₀)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
  have hBulk := finite_array_lpNorm_le_of_entries (by norm_num : (1:ℝ≥0∞) ≤ 2) J hJ.aestronglyMeasurable
    (‖L‖*H₂) (fun w => (hEntry w).1)
  have hTop := finite_array_lpNorm_le_of_entries (le_top : (1:ℝ≥0∞) ≤ ⊤) J hJ.aestronglyMeasurable
    (‖L‖*H₀) (fun w => (hEntry w).2)
  have hCard : (Fintype.card (Fin m → Fin 4):ℝ) = (4:ℝ)^m := by simp
  simpa only [hCard,C,L,mul_assoc] using And.intro hBulk.1 (And.intro hBulk.2 hTop)

/-- Normalize at the selected time after taking the physical derivative. -/
theorem closedProfile_normalized_array_bounds_of_longitudinal_words {T a R amp H₂ H₀ : ℝ}
    (hT : 0 < T) (hamp : 0 < amp) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀) (P : SoundProfile)
    (t : Icc (0:ℝ) T) (k m : ℕ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let J := profileSlabTimeWordJet transverseLabelAngleAxis amp⁻¹ (profileSoundFibre P) k t m
    let C := (4:ℝ)^m*‖soundFibreEquiv.toContinuousLinearMap‖
    ContDiffOn ℝ ∞ P Ω →
    (∀ h j (l : Fin h → Fin 3), h+j = m →
      let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
      let V := closedProfileAngleWord t dirs j P
      (∀ y, ‖V y‖/amp ≤ H₀) ∧
      eLpNorm (fun y : Space × ℝ => conjugatingWeight a R y.1 • V y) 2 ν ≤ ENNReal.ofReal (amp*H₂)) →
    MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ C*H₂ ∧
    MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ C*H₀ := by
  intro Ω ν J C hP hIn
  apply closedProfile_physical_array_bounds_of_closed_words hT h₂ h₀ P t k m amp⁻¹ hP
  intro h j l hj dirs V
  obtain ⟨hSup,hNorm⟩ := hIn h j l hj
  refine ⟨fun y => ?_,?_⟩
  · change ‖amp⁻¹ • closedProfileAngleWord t dirs j P y‖ ≤ H₀
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hamp),div_eq_mul_inv,mul_comm] using hSup y
  · let G (y : Space × ℝ) := conjugatingWeight a R y.1 • closedProfileAngleWord t dirs j P y
    have hEq : (fun y : Space × ℝ => conjugatingWeight a R y.1 • V y) = amp⁻¹ • G := by
      funext y
      exact smul_comm (conjugatingWeight a R y.1) amp⁻¹ _
    rw [hEq,eLpNorm_const_smul,Real.enorm_of_nonneg (inv_pos.mpr hamp).le]
    refine (mul_le_mul_right hNorm _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hamp).le,← mul_assoc,inv_mul_cancel₀ hamp.ne',one_mul]

end ChaplyginBlowup.Acoustic
