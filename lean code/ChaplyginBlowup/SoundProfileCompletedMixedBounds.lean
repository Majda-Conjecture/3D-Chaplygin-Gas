import ChaplyginBlowup.SoundProfileInductivePointwise
import ChaplyginBlowup.SoundProfileFiniteResidualWordSum

/-! Combine the actual full-space mean with the normalized oscillatory
part of a completed level. The same unnormalized profile supplies both
the measurable arrays and the pointwise coefficients of the next step. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 9000000 in
theorem profile_completed_mixedNorms_le_of_split {T A r a R amp peak M₂ M₀ U₂ U₀ : ℝ}
    (hT : 0 < T) (ha : 0 < amp) (hAmp : amp ≤ peak) (hr : 0 ≤ r)
    (hU₂ : 0 ≤ U₂) (hU₀ : 0 ≤ U₀) (M : SpaceTime → SoundState) (U : SoundProfile)
    (t : Icc (0:ℝ) T) (k m : ℕ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (z : SpaceTime × ℝ) := M z.1+U z
    let d := transverseLabelAngleAxis
    let D (q : ℝ) (V : SoundProfile) := profileSlabTimeWordJet d q (profileSoundFibre V) k t m
    let Jm := D 1 (M ∘ Prod.fst)
    let Ju := D amp⁻¹ U
    let J := D 1 V
    let wgt := weight (m+k) A r
    ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ U Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => U (z,θ)) (2*Real.pi)) →
    (MemLp Jm 2 (profileCylinderMeasure a R) ∧ lpNorm Jm 2 (profileCylinderMeasure a R) ≤ M₂*wgt ∧
      MemLp Jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Jm ∞ (profileCylinderMeasure 0 R) ≤ M₀*wgt) →
    (MemLp Ju 2 (profileCylinderMeasure a R) ∧ lpNorm Ju 2 (profileCylinderMeasure a R) ≤ U₂*wgt ∧
      MemLp Ju ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Ju ∞ (profileCylinderMeasure 0 R) ≤ U₀*wgt) →
    ContDiffOn ℝ ∞ V Ω ∧ (∀ z ∈ S, Function.Periodic (fun θ => V (z,θ)) (2*Real.pi)) ∧
    MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ (M₂+peak*U₂)*wgt ∧
    MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ (M₀+peak*U₀)*wgt ∧
    ∀ y, ‖J y‖ ≤ (M₀+peak*U₀)*wgt := by
  intro S Ω V d D Jm Ju J wgt hM hU hPer hMb hUb
  have hwgt : 0 ≤ wgt := by dsimp only [wgt]; unfold weight; positivity
  have hM' : ContDiffOn ℝ ∞ (M ∘ Prod.fst) Ω := hM.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hV : ContDiffOn ℝ ∞ V Ω := hM'.add hU
  have hpV (z : SpaceTime) (hz : z ∈ S) : Function.Periodic (fun θ => V (z,θ)) (2*Real.pi) :=
    fun θ => congrArg (M z + ·) (hPer z hz θ)
  let G : Fin 2 → ℝ × (Space × ℝ) → AcousticFibre := ![profileSoundFibre (M ∘ Prod.fst),profileSoundFibre U]
  have hG (i : Fin 2) : ContDiffOn ℝ ∞ (G i) (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) := by
    fin_cases i
    · exact profileSoundFibre_contDiffOn hM'
    · exact profileSoundFibre_contDiffOn hU
  have he : profileSoundFibre V = fun z => ∑ i : Fin 2, G i z := by
    funext z
    change soundFibreEquiv (M (z.1,z.2.1)+U ((z.1,z.2.1),z.2.2)) = ∑ i : Fin 2, G i z
    rw [Fin.sum_univ_two]
    exact soundFibreEquiv.map_add _ _
  have hAdd : J = Jm+D 1 U := by
    change profileSlabTimeWordJet d 1 (profileSoundFibre V) k t m = _
    rw [he,profileSlabTimeWordJet_fun_sum hT Finset.univ d 1 G (fun i _ => hG i) k t m,Fin.sum_univ_two]
    rfl
  have hCancel : D 1 U = amp • Ju := by
    funext y
    change (1:ℝ) • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre U) k t) y m =
      amp • (amp⁻¹ • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre U) k t) y m)
    rw [smul_smul,mul_inv_cancel₀ ha.ne']
  have hSum {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure (Space × ℝ)} {CM CU : ℝ} (hCU : 0 ≤ CU)
      (hm : MemLp Jm p μ ∧ lpNorm Jm p μ ≤ CM*wgt) (hu : MemLp Ju p μ ∧ lpNorm Ju p μ ≤ CU*wgt) :
      MemLp J p μ ∧ lpNorm J p μ ≤ (CM+peak*CU)*wgt := by
    have hU' : MemLp (amp • Ju) p μ := hu.1.const_smul amp
    rw [hAdd,hCancel]
    refine ⟨hm.1.add hU',(lpNorm_add_le hm.1 hp).trans ?_⟩
    have hScaled : lpNorm (amp • Ju) p μ ≤ (peak*CU)*wgt := by
      rw [lpNorm_const_smul]
      change ‖amp‖*lpNorm Ju p μ ≤ _
      rw [Real.norm_of_nonneg ha.le]
      exact ((mul_le_mul_of_nonneg_left hu.2 ha.le).trans
        (mul_le_mul_of_nonneg_right hAmp (mul_nonneg hCU hwgt))).trans_eq (mul_assoc _ _ _).symm
    exact (add_le_add hm.2 hScaled).trans_eq (add_mul _ _ _).symm
  have h₂ := hSum (by norm_num : (1:ℝ≥0∞) ≤ 2) hU₂ ⟨hMb.1,hMb.2.1⟩ ⟨hUb.1,hUb.2.1⟩
  have h₀ := hSum (le_top : (1:ℝ≥0∞) ≤ ⊤) hU₀ hMb.2.2 hUb.2.2
  refine ⟨hV,hpV,h₂.1,h₂.2,h₀.1,h₀.2,?_⟩
  exact norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT (profileSoundFibre V)
    (profileSoundFibre_contDiffOn hV)
    (fun t' x θ => congrArg soundFibreEquiv (hpV (t',x) ⟨t'.property,mem_univ _⟩ θ)) t k m 1 h₀.1 h₀.2

end ChaplyginBlowup.Acoustic
