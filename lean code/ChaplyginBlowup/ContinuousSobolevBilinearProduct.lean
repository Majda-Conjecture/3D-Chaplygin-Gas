import ChaplyginBlowup.SoundWeightedRateTame
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The actual product has a continuous Sobolev trace. A vanishing
factor, including the low-order zero case, keeps the bound homogeneous. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K L : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

set_option maxHeartbeats 24000000 in
theorem exists_continuousSobolevBilinearProduct_tame :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T)
      (a : Icc (0:ℝ) T → Space → K) (A : List Space → Trace T (HilbertSpatialL2 K))
      (U : List Space → Trace T (HilbertSpatialL2 L)),
      (∀ t, ContDiff ℝ ∞ (a t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => A w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ t, (A [] t : Space → K) =ᵐ[volume] a t) →
      ∀ (P : K →L[ℝ] L →L[ℝ] L), ∃ W : List Space → Trace T (HilbertSpatialL2 L),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
        (∀ t, (W [] t : Space → L) =ᵐ[volume] fun x => P (a t x) (U [] t x)) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^(2*n)*C*‖P‖*
            max (‖spatialSobolevTraceSize A n‖*‖spatialSobolevTraceSize U b‖)
              (‖spatialSobolevTraceSize A b‖*‖spatialSobolevTraceSize U n‖) := by
  obtain ⟨C,hC,hProduct⟩ := exists_continuousSobolevBilinear_tame_bound (K := K) (L := L)
  refine ⟨C,hC,?_⟩
  intro T hT a A U ha hA hU hA₀ P
  let c (t : Icc (0:ℝ) T) (x : Space) := P (a t x)
  have hc (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (c t) := P.contDiff.comp (ha t)
  have hcW (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n c :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (Nat.le_refl (n+2))
      A a ha (hA (n+2)) hA₀).map P ha
  obtain ⟨W,hW₀,hW⟩ := exists_spatialMultiplierTraceProduct_of_boundedWords hT c hc hcW U hU
  refine ⟨W,hW,hW₀,?_⟩
  intro b n hb hbn
  let Alo := ‖spatialSobolevTraceSize A b‖
  let Ulo := ‖spatialSobolevTraceSize U b‖
  let Ahi := ‖spatialSobolevTraceSize A n‖
  let Uhi := ‖spatialSobolevTraceSize U n‖
  let H := (2:ℝ)^(2*n)*C*‖P‖
  let bound (ε : ℝ) := H*max (Ahi*(Ulo+ε)) ((Alo+ε)*Uhi)
  have hCont : Continuous bound := by
    unfold bound
    fun_prop
  have hLim : Tendsto bound (𝓝[Ioi (0:ℝ)] 0) (𝓝 (bound 0)) :=
    hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hE : ∀ᶠ ε : ℝ in 𝓝[Ioi (0:ℝ)] 0, ‖spatialSobolevTraceSize W n‖ ≤ bound ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    have hAlo : 0 < Alo+ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hp
    have hUlo : 0 < Ulo+ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hp
    have hAb (t : Icc (0:ℝ) T) (k : ℕ) (hk : k ≤ b) :
        spatialWordMaximum (fun w => A w t) k ≤ Alo+ε :=
      (spatialWordMaximum_traceSlice_le hk A t).trans (le_add_of_nonneg_right hp.le)
    have hUb (t : Icc (0:ℝ) T) (k : ℕ) (hk : k ≤ b) :
        spatialWordMaximum (fun w => U w t) k ≤ Ulo+ε :=
      (spatialWordMaximum_traceSlice_le hk U t).trans (le_add_of_nonneg_right hp.le)
    exact hProduct hT (n := n) (b := b) (mA := n) (mU := n) hb hbn le_rfl
      [] [] (by simp) a A U W ha (hA n) (hU n) (hW n) hA₀ hAlo hUlo hAb hUb
      (fun t k hk => spatialWordMaximum_traceSlice_le hk A t)
      (fun t k hk => spatialWordMaximum_traceSlice_le hk U t) P (hcW n) hW₀
  simpa only [bound,add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hLim hE

end ChaplyginBlowup.Acoustic
