import ChaplyginBlowup.AcousticFamilyCutoffSources
import ChaplyginBlowup.AcousticSourceContinuity

/-! Estimate each part of the source in the joint norm of the family. Sum componentwise only when bounding errors that tend to zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A X E : Type*} [Fintype A] [NormedAddCommGroup E]

theorem norm_le_componentNorm (u : A → X → E) (a : A) (x : X) :
    ‖u a x‖ ≤ componentNorm u x := by
  apply Real.le_sqrt_of_sq_le
  classical
  exact Finset.single_le_sum (fun b _ => sq_nonneg ‖u b x‖) (Finset.mem_univ a)

theorem eLpNorm_componentNorm_le_sum [MeasurableSpace X] (μ : Measure X) (u : A → X → E)
    (hm : ∀ a, AEStronglyMeasurable (u a) μ) :
    eLpNorm (componentNorm u) 2 μ ≤ ∑ a, eLpNorm (u a) 2 μ := by
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
  rw [componentNorm_l2_sq μ u hm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => bot_le)

variable {ι : Type*} [MeasurableSpace ι]

theorem ordinaryNorm_le_componentNorm (τ : Measure ι) (u : A → ι × Space → E) (a : A) :
    ordinaryNorm τ (u a) ≤ ordinaryNorm τ (componentNorm u) :=
  lintegral_mono (fun t => eLpNorm_mono_real (fun x => norm_le_componentNorm u a (t,x)))

theorem sourceNorm_le_componentNorm (τ : Measure ι) (u : A → ι × Space → E) (a : A) :
    sourceNorm τ (u a) ≤ sourceNorm τ (componentNorm u) :=
  ENNReal.tsum_le_tsum fun _j => mul_le_mul_right (eLpNorm_mono_real (norm_le_componentNorm u a)) _

theorem ordinaryNorm_componentNorm_le_sum (τ : Measure ι) [SFinite τ] (u : A → ι × Space → E)
    (hm : ∀ a, AEStronglyMeasurable (u a) (τ.prod volume)) :
    ordinaryNorm τ (componentNorm u) ≤ ∑ a, ordinaryNorm τ (u a) := by
  unfold ordinaryNorm
  rw [← lintegral_finsetSum' Finset.univ (fun a _ => aemeasurable_slice_l2 (hm a))]
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.2 (fun a => (hm a).prodMk_left)] with t ht
  exact eLpNorm_componentNorm_le_sum volume (fun a x => u a (t,x)) ht

theorem sourceNorm_componentNorm_le_sum (τ : Measure ι) (u : A → ι × Space → E)
    (hm : ∀ a, AEStronglyMeasurable (u a) (τ.prod volume)) :
    sourceNorm τ (componentNorm u) ≤ ∑ a, sourceNorm τ (u a) := by
  unfold sourceNorm
  calc
    _ ≤ ∑' j : ℤ, ∑ a, weight j * shellL2 τ (u a) j := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (eLpNorm_componentNorm_le_sum _ u (fun a => (hm a).restrict)) _
    _ = _ := by
      have h (j : ℤ) : (∑ a, weight j * shellL2 τ (u a) j) = ∑' a, weight j * shellL2 τ (u a) j :=
        by rw [tsum_fintype]
      simp_rw [h]
      rw [ENNReal.tsum_comm, tsum_fintype]

/-- The pointwise Euclidean norm of the full acoustic energy vector. -/
abbrev familyKinetic (U : A → Variables ℝ) : SpaceTime → ℝ :=
  componentNorm (fun a => (U a).kinetic)

theorem family_kinetic_add_le (U V : A → Variables ℝ) (z : SpaceTime) :
    ‖familyKinetic (fun a => U a+V a) z‖ ≤ (familyKinetic U + familyKinetic V) z := by
  rw [Real.norm_of_nonneg (componentNorm_nonneg _ _)]
  exact (componentNorm_mono (fun a => ((U a).kinetic_add_le (V a) z).trans (le_abs_self _))).trans
    (componentNorm_add_le (fun a => (U a).kinetic) (fun a => (V a).kinetic) z)

theorem ordinary_familyKinetic_add_le {τ : Measure ℝ} [SFinite τ] (U V : A → Variables ℝ)
    (hU : AEStronglyMeasurable (familyKinetic U) (τ.prod volume))
    (hV : AEStronglyMeasurable (familyKinetic V) (τ.prod volume)) :
    ordinaryNorm τ (familyKinetic (fun a => U a+V a)) ≤
      ordinaryNorm τ (familyKinetic U) + ordinaryNorm τ (familyKinetic V) := by
  exact (lintegral_mono (fun t => eLpNorm_mono_real (fun x => family_kinetic_add_le U V (t,x)))).trans
    (ordinaryNorm_add_le hU hV)

theorem weighted_familyKinetic_add_le {τ : Measure ℝ} (U V : A → Variables ℝ)
    (hU : AEStronglyMeasurable (familyKinetic U) (τ.prod volume))
    (hV : AEStronglyMeasurable (familyKinetic V) (τ.prod volume)) :
    sourceNorm τ (familyKinetic (fun a => U a+V a)) ≤
      sourceNorm τ (familyKinetic U) + sourceNorm τ (familyKinetic V) := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_add]
  exact mul_le_mul_right ((eLpNorm_mono_real (family_kinetic_add_le U V)).trans
    (eLpNorm_add_le hU.restrict hV.restrict (by norm_num))) _

theorem mollified_family_source_costs_le {I : Set ℝ} (hI : MeasurableSet I) {F Z : A → Variables ℝ}
    (hF : ∀ a, (F a).Sobolev (volume.restrict I)) (hZ : ∀ a, (Z a).Sobolev (volume.restrict I))
    (iF : ∀ a, ((F a).extend I).Mollifiable) (iZ : ∀ a, ((Z a).extend I).Mollifiable) (n : ℕ) :
    let τ := (volume : Measure ℝ).restrict I
    ordinaryNorm τ (familyKinetic (fun a => ((F a).extend I).mollified n)) ≤
      ordinaryNorm τ (familyKinetic F) + ∑ a, ordinaryNorm τ (sourceError I n (F a)).kinetic ∧
    sourceNorm τ (familyKinetic (fun a => ((Z a).extend I).mollified n)) ≤
      sourceNorm τ (familyKinetic Z) + ∑ a, sourceNorm τ (sourceError I n (Z a)).kinetic := by
  intro τ
  have eqF : (fun a => ((F a).extend I).mollified n) = fun a => F a+sourceError I n (F a) :=
    funext (fun a => mollified_eq_add_sourceError (iF a) n)
  have eqZ : (fun a => ((Z a).extend I).mollified n) = fun a => Z a+sourceError I n (Z a) :=
    funext (fun a => mollified_eq_add_sourceError (iZ a) n)
  rw [eqF,eqZ]
  have mF (a : A) := sourceError_kinetic_meas hI (hF a) (iF a) n
  have mZ (a : A) := sourceError_kinetic_meas hI (hZ a) (iZ a) n
  exact ⟨(ordinary_familyKinetic_add_le F _ (componentNorm_meas fun a => (hF a).kinetic_meas)
      (componentNorm_meas mF)).trans (add_le_add_right (ordinaryNorm_componentNorm_le_sum τ _ mF) _),
    (weighted_familyKinetic_add_le Z _ (componentNorm_meas fun a => (hZ a).kinetic_meas)
      (componentNorm_meas mZ)).trans (add_le_add_right (sourceNorm_componentNorm_le_sum τ _ mZ) _)⟩

end ChaplyginBlowup.Acoustic
