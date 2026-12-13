import ChaplyginBlowup.AcousticSpatialMollifiedSourceLimit
import ChaplyginBlowup.AcousticFamilySourceDifferences
import ChaplyginBlowup.AcousticDifference

/-! Spatial convolution and the actual flux error preserve the joint source costs. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 4000000 in
/-- Once the spatial cutoff is fixed, take the pure spatial approximation of
its original sources and add the actual commutator to the ordinary source.
The ordinary and weighted bounds retain the original array norms. -/
theorem eventually_family_spatiallyMollify_source_costs {A : Type*} [Fintype A]
    {I : Set ℝ} (hI : MeasurableSet I)
    {F W : A → Variables ℝ} {E : ℕ → A → Variables ℝ} {S : Set Space} (hS : IsCompact S) :
    let τ := (volume : Measure ℝ).restrict I
    (∀ a, (F a).Sobolev τ) → (∀ a, (W a).Sobolev τ) → (∀ n a, (E n a).Sobolev τ) →
    (∀ a, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → (F a).potential (t,x) = 0) →
    (∀ a, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → (W a).potential (t,x) = 0) →
    ordinaryNorm τ (familyKinetic F) ≠ ⊤ → sourceNorm τ (familyKinetic W) ≠ ⊤ →
    (∀ a, Tendsto (fun n => ordinaryNorm τ (E n a).kinetic) atTop (𝓝 0)) →
    ∀ δ : ℝ≥0∞, 0 < δ →
      let J (n : ℕ) (U : Variables ℝ) : Variables ℝ :=
        ⟨spatiallyMollify n U.p,spatiallyMollify n U.q,spatiallyMollify n U.potential⟩
      ∀ᶠ n in atTop,
        ordinaryNorm τ (familyKinetic fun a => J n (F a)+E n a) ≤ ordinaryNorm τ (familyKinetic F)+δ ∧
        sourceNorm τ (familyKinetic fun a => J n (W a)) ≤ sourceNorm τ (familyKinetic W)+δ := by
  intro τ hF hW hE hFS hWS hFO hWA hEL δ hδ J
  have hFJ (n : ℕ) (a : A) : (J n (F a)).Sobolev τ :=
    (hF a).spatiallyMollify_compact_potential hS (hFS a) n
  have hWJ (n : ℕ) (a : A) : (J n (W a)).Sobolev τ :=
    (hW a).spatiallyMollify_compact_potential hS (hWS a) n
  have hSize (U : Variables ℝ) (z : SpaceTime) : ‖U.kinetic z‖ ≤ U.size z := by
    rw [Real.norm_of_nonneg (show 0 ≤ U.kinetic z from Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine eventually_family_source_costs_of_difference F W
    (fun n a => J n (F a)+E n a) (fun n a => J n (W a)) hF hW
    (fun n a => (hFJ n a).add (hE n a)) hWJ ?_ ?_ hδ
  · intro a
    have hf : ordinaryNorm τ (F a).kinetic ≠ ⊤ := ne_top_of_le_ne_top hFO
      (ordinaryNorm_le_componentNorm τ (fun a => (F a).kinetic) a)
    have hL₁ : Tendsto (fun n => ordinaryNorm τ (J n (F a)-F a).size) atTop (𝓝 0) :=
      (hF a).spatiallyMollify_ordinary_size_zero hS (hFS a) hf
    have hL : Tendsto (fun n => ordinaryNorm τ (J n (F a)-F a).size + ordinaryNorm τ (E n a).kinetic)
        atTop (𝓝 0) := by simpa only [add_zero] using hL₁.add (hEL a)
    have hDom (n : ℕ) : ordinaryNorm τ (J n (F a)+E n a-F a).kinetic ≤
        ordinaryNorm τ (J n (F a)-F a).size + ordinaryNorm τ (E n a).kinetic := by
      let U := J n (F a)
      let V := E n a
      let X := F a
      let D := U-X
      have hPair : (U+V-X).kinetic = (D+V).kinetic := by
        funext z
        rw [← (U+V-X).kineticPair_norm z,← (D+V).kineticPair_norm z,
          Variables.kineticPair_sub (U+V) X,Pi.sub_apply,Variables.kineticPair_add U V z,
          Variables.kineticPair_add D V z]
        change ‖U.kineticPair z + V.kineticPair z - X.kineticPair z‖ =
          ‖(U-X).kineticPair z + V.kineticPair z‖
        rw [Variables.kineticPair_sub U X,Pi.sub_apply,add_comm (U.kineticPair z) (V.kineticPair z),
          add_sub_assoc,add_comm (V.kineticPair z)]
      change ordinaryNorm τ (U+V-X).kinetic ≤ ordinaryNorm τ D.size + ordinaryNorm τ V.kinetic
      rw [hPair]
      have h₁ := D.ordinary_kinetic_add_le V ((hFJ n a).sub (hF a)).kinetic_meas (hE n a).kinetic_meas
      have h₂ : ordinaryNorm τ D.kinetic ≤ ordinaryNorm τ D.size :=
        lintegral_mono fun t => eLpNorm_mono_real (fun x => hSize D (t,x))
      exact h₁.trans (add_le_add_left h₂ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞))) hL
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hDom)
  · intro a
    have hw : sourceNorm τ (W a).kinetic ≠ ⊤ := ne_top_of_le_ne_top hWA
      (sourceNorm_le_componentNorm τ (fun a => (W a).kinetic) a)
    have hL : Tendsto (fun n => sourceNorm τ (J n (W a)-W a).size) atTop (𝓝 0) :=
      (hW a).spatiallyMollify_weighted_size_zero hI hS (hWS a) hw
    have hDom (n : ℕ) : sourceNorm τ (J n (W a)-W a).kinetic ≤ sourceNorm τ (J n (W a)-W a).size :=
      ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (eLpNorm_mono_real (hSize (J n (W a)-W a))) _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞))) hL
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hDom)

end ChaplyginBlowup.Acoustic
