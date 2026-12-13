import ChaplyginBlowup.SoundProjectedTensorBound
import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths

/-! The actual Cartesian jets define the smooth time field used by the
OpenAI particle-flow construction. Continuity of the jets suffices for
this step, including at the two endpoints of the seed time slab. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Topology

namespace ChaplyginBlowup.Acoustic

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

private theorem continuous_of_metric_bound {I E : Type*} [TopologicalSpace I] [PseudoMetricSpace E]
    (f : I → E) (g : I → I → ℝ) (hG : ∀ s, Continuous (g s))
    (h₀ : ∀ s, g s s = 0) (h : ∀ s t, dist (f t) (f s) ≤ g s t) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro s
  change Tendsto f (𝓝 s) (𝓝 (f s))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (h s)
  have ht : Tendsto (g s) (𝓝 s) (𝓝 (g s s)) := (hG s).continuousAt.tendsto
  rwa [h₀ s] at ht

set_option maxHeartbeats 10500000 in
theorem exists_projected_smoothTimeField_of_acoustic_jets {I E : Type}
    [TopologicalSpace I] [CompactSpace I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : List (Fin 3) → C(I,Cᵇ)) (P : AcousticFibre →L[ℝ] E)
    (hZ : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x) :
    ∃ A : SmoothTimeField I Space E, ∀ t x, A.field t x = P (Z [] t x) := by
  let V (t : I) := P ∘ (Z [] t : Space → AcousticFibre)
  have hV (t : I) : ContDiff ℝ ∞ (V t) :=
    P.contDiff.comp (soundSpatialJets_contDiff (fun l x => Z l t x) (fun l x => hZ l t x) [])
  let v (t : I) : Space →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup (V t)
    (hV t).continuous (‖P‖*‖Z [] t‖) (fun x => (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((Z [] t).norm_coe_le_norm x) (norm_nonneg _)))
  let b (n : ℕ) (t : I) := ‖P‖*∑ w : Fin n → Fin 3, ‖Z (List.ofFn w) t‖
  have hb (n : ℕ) (t : I) (x : Space) : ‖iteratedFDeriv ℝ n (V t) x‖ ≤ b n t :=
    (sound_projected_tensor_norm_le P (fun l y => Z l t y) (fun l y => hZ l t y) n x).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => (Z (List.ofFn w) t).norm_coe_le_norm x)
        (norm_nonneg _))
  let f (n : ℕ) (t : I) : Space →ᵇ (Space [×n]→L[ℝ] E) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ n (V t))
      ((hV t).continuous_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) (b n t) (hb n t)
  have hv : Continuous v := by
    apply continuous_of_metric_bound v (fun s t => ‖P‖*dist (Z [] t) (Z [] s))
    · intro s
      exact ((Z []).continuous.dist continuous_const).const_mul ‖P‖
    · intro s
      simp
    · intro s t
      apply ((BoundedContinuousFunction.dist_le (mul_nonneg (norm_nonneg _) dist_nonneg))).mpr
      intro x
      change dist (P (Z [] t x)) (P (Z [] s x)) ≤ _
      rw [dist_eq_norm,← map_sub]
      exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.dist_coe_le_dist (f := Z [] t) (g := Z [] s) x) (norm_nonneg _))
  have hf (n : ℕ) : Continuous (f n) := by
    let d (s t : I) := ‖P‖*∑ w : Fin n → Fin 3, dist (Z (List.ofFn w) t) (Z (List.ofFn w) s)
    apply continuous_of_metric_bound (f n) d
    · intro s
      unfold d
      exact (continuous_finsetSum _ fun w _ => (Z (List.ofFn w)).continuous.dist continuous_const).const_mul ‖P‖
    · intro s
      simp [d]
    · intro s t
      have d₀ : 0 ≤ d s t := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => dist_nonneg)
      apply (BoundedContinuousFunction.dist_le d₀).mpr
      intro x
      rw [dist_eq_norm]
      change ‖iteratedFDeriv ℝ n (V t) x-iteratedFDeriv ℝ n (V s) x‖ ≤ d s t
      let W (l : List (Fin 3)) (y : Space) := Z l t y-Z l s y
      have hW (l : List (Fin 3)) (y : Space) :
          HasFDerivAt (W l) (soundSpatialDifferential (fun i => W (i::l) y)) y := by
        have h := (hZ l t y).sub (hZ l s y)
        have he : soundSpatialDifferential (fun i => Z (i::l) t y)-
            soundSpatialDifferential (fun i => Z (i::l) s y) =
            soundSpatialDifferential (fun i => W (i::l) y) :=
          soundSpatialDifferential_eq_of_axes _ _ fun i => by simp only [sub_apply,soundSpatialDifferential_axis,W]
        exact he ▸ h
      have he : V t-V s = P ∘ W [] := funext fun y => (map_sub P _ _).symm
      have hOrder : (n : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
      have hCt : ContDiffAt ℝ n (V t) x := (hV t).contDiffAt.of_le hOrder
      have hCs : ContDiffAt ℝ n (V s) x := (hV s).contDiffAt.of_le hOrder
      rw [← iteratedFDeriv_sub_apply hCt hCs,he]
      refine (sound_projected_tensor_norm_le P W hW n x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact Finset.sum_le_sum fun w _ => by
        change dist (Z (List.ofFn w) t x) (Z (List.ofFn w) s x) ≤ _
        exact BoundedContinuousFunction.dist_coe_le_dist
          (f := Z (List.ofFn w) t) (g := Z (List.ofFn w) s) x
  exact ⟨⟨⟨v,hv⟩,hV,fun n => ⟨f n,hf n⟩,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩

end ChaplyginBlowup.Acoustic
