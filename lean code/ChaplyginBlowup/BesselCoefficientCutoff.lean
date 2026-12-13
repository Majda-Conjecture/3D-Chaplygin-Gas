import ChaplyginBlowup.AcousticBesselRemainderL2
import ChaplyginBlowup.AcousticBesselProductTime
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.SpatialCoefficientStrongLimit
import ChaplyginBlowup.WeightedCutoffJetLimit

/-! Spatial truncation of a smooth coefficient with only finitely many
bounded derivatives. The cutoff products converge strongly on each fixed
physical L² slice, including for the differentiated coefficients. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Sobolev

open Acoustic

private theorem tendsto_scalarCoefficientL2_of_ae {A : ℕ → Space → ℂ} {a : Space → ℂ}
    (hA : ∀ k, MemLp (A k) ⊤ (volume : Measure Space))
    (ha : MemLp a ⊤ (volume : Measure Space)) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ k x, ‖A k x‖ ≤ C) (hb : ∀ x, ‖a x‖ ≤ C)
    (h : ∀ x, Tendsto (fun k => A k x) atTop (𝓝 (a x))) (u : SpatialL2) :
    Tendsto (fun k => scalarCoefficientL2 (hA k) u) atTop (𝓝 (scalarCoefficientL2 ha u)) := by
  let M := ContinuousLinearMap.mul ℝ ℂ
  have hM (f : Space → ℂ) (hf : MemLp f ⊤ (volume : Measure Space))
      (hfC : ∀ x, ‖f x‖ ≤ C) : MemLp (fun x => M (f x)) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound (M.continuous.comp_aestronglyMeasurable hf.1) C
      (Eventually.of_forall fun x => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (f x)).trans (hfC x))
  have he (f : Space → ℂ) (hf : MemLp f ⊤ (volume : Measure Space)) (hfC : ∀ x, ‖f x‖ ≤ C) :
      spatialCoefficientL2 (hM f hf hfC) u = scalarCoefficientL2 hf u := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (hM f hf hfC) u,scalarCoefficientL2_ae hf u] with x h₁ h₂
    rw [h₁,h₂]
    rfl
  have hL := tendsto_spatialCoefficientL2_of_ae (fun k => hM (A k) (hA k) (hB k)) (hM a ha hb) hC
    (fun k => Eventually.of_forall fun x => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (A k x)).trans (hB k x))
    (Eventually.of_forall fun x => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (a x)).trans (hb x))
    (Eventually.of_forall fun x => (M.continuous.tendsto (a x)).comp (h x)) u
  have hSeq : (fun k => spatialCoefficientL2 (hM (A k) (hA k) (hB k)) u) =
      fun k => scalarCoefficientL2 (hA k) u := funext fun k => he (A k) (hA k) (hB k)
  change Tendsto (fun k => spatialCoefficientL2 (hM (A k) (hA k) (hB k)) u)
    atTop (𝓝 (spatialCoefficientL2 (hM a ha hb) u)) at hL
  rw [hSeq,he a ha hb] at hL
  exact hL

/-- The cutoff is precisely the spatial cutoff already used for the
Sobolev and flow estimates. It agrees with the original coefficient on
expanding balls, while each truncated field has compact support. -/
def besselCoefficientCutoff (a : Space → ℂ) (k : ℕ) (x : Space) : ℂ :=
  outerCutoff ((k:ℝ)+1) x • a x

theorem besselCoefficientCutoff_boundedSobolev {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) (k n : ℕ) : boundedSobolevCoefficient n (besselCoefficientCutoff a k) := by
  have hC : ContDiff ℝ ∞ (besselCoefficientCutoff a k) := (outerCutoff_smooth _).smul ha
  have hK : HasCompactSupport (besselCoefficientCutoff a k) :=
    (outerCutoff_compact (show 0 < (k:ℝ)+1 by positivity)).smul_right
  refine boundedSobolevCoefficient_of_uniform_derivatives hC (fun j => ?_) n
  exact (hK.iteratedFDeriv j).exists_bound_of_continuous
    (hC.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))

private theorem besselCoefficientJetCutoff_bounds {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (I : List (Fin 3)) (B : ℕ → ℝ)
    (hB : ∀ j ≤ I.length, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ B j) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ k x, ‖spatialCoefficientJet I (besselCoefficientCutoff a k) x‖ ≤ C) ∧
      (∀ x, ‖spatialCoefficientJet I a x‖ ≤ C) := by
  let m := I.length
  have hUm (k : ℕ) : ContDiff ℝ ∞ (besselCoefficientCutoff a k) := (outerCutoff_smooth _).smul ha
  obtain ⟨K,hK,hCut⟩ := scaledCutoff_jet_bound (E := ℂ) (outerCutoff_smooth 1) (outerCutoff_compact one_pos) m
  let C := (∑ i ∈ Finset.range (m+1), ((m.choose i:ℝ)*K i)*B (m-i))+max (B m) 0
  have hB₀ (j : ℕ) (hj : j ≤ m) : 0 ≤ B j := (norm_nonneg _).trans (hB j hj 0)
  have hNonneg : 0 ≤ ∑ i ∈ Finset.range (m+1), ((m.choose i:ℝ)*K i)*B (m-i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK i)) (hB₀ (m-i) (Nat.sub_le _ _))
  have hCoord {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (x : Space) :
      ‖spatialCoefficientJet I f x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ := by
    rw [spatialCoefficientJet_eq_reverse_ordered]
    change ‖coordinateJet f I.reverse x‖ ≤ _
    have h := norm_coordinateJet_le_iteratedFDeriv hf I.reverse.length I.reverse.get x
    rwa [List.ofFn_get,List.length_reverse] at h
  refine ⟨C,add_nonneg hNonneg (le_max_right _ _),fun k x => (hCoord (hUm k) x).trans ?_,
    fun x => (hCoord ha x).trans ((hB m le_rfl x).trans ((le_max_left _ _).trans (le_add_of_nonneg_left hNonneg)))⟩
  have hEq (r : ℝ) (x : Space) : outerCutoff 1 (r⁻¹ • x) = outerCutoff r x := by
    simp only [outerCutoff,cutoffScale,smul_smul,mul_one,mul_inv_rev]
    rw [mul_comm (4:ℝ)⁻¹ r⁻¹]
  have hh := hCut ha ((k:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg k)) x
  simp only [hEq] at hh
  refine hh.trans ((Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_right (le_max_right _ _)))
  exact mul_le_mul_of_nonneg_left (hB (m-i) (Nat.sub_le _ _) x)
    (mul_nonneg (Nat.cast_nonneg _) (hK i))

theorem finite_bound_besselCoefficientJet_memLp {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (I : List (Fin 3)) (B : ℕ → ℝ)
    (hB : ∀ j ≤ I.length, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ B j) :
    MemLp (spatialCoefficientJet I a) ⊤ (volume : Measure Space) := by
  obtain ⟨C,_,_,hA⟩ := besselCoefficientJetCutoff_bounds ha I B hB
  have hCont : Continuous (spatialCoefficientJet I a) := by
    rw [spatialCoefficientJet_eq_reverse_ordered]
    exact (contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ _ ha.contDiffOn)).continuous
  exact memLp_top_of_bound hCont.aestronglyMeasurable C (Eventually.of_forall hA)

set_option maxHeartbeats 4500000 in
theorem tendsto_besselCoefficientJetCutoff_apply {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (I : List (Fin 3)) (B : ℕ → ℝ)
    (hB : ∀ j ≤ I.length, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ B j) (u : SpatialL2) :
    Tendsto (fun k => scalarCoefficientL2 ((besselCoefficientCutoff_boundedSobolev ha k _ I le_rfl).2) u)
      atTop (𝓝 (scalarCoefficientL2 (finite_bound_besselCoefficientJet_memLp ha I B hB) u)) := by
  obtain ⟨C,hC,hCut,hA⟩ := besselCoefficientJetCutoff_bounds ha I B hB
  apply tendsto_scalarCoefficientL2_of_ae _ _ hC hCut hA _ u
  intro x
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_cutoff_eq_germ a x] with k hk
  change besselCoefficientCutoff a k =ᶠ[𝓝 x] a at hk
  simp only [spatialCoefficientJet_eq_reverse_ordered]
  have h (f : Space → ℂ) (hf : ContDiff ℝ ∞ f) :
      orderedDerivative (I.reverse.map axis) f x =
        iteratedFDeriv ℝ I.reverse.length f x (fun j => axis (I.reverse.get j)) := by
    rw [iteratedFDeriv_apply_axes_eq_coordinateJet hf,List.ofFn_get]
    rfl
  have hsm : ContDiff ℝ ∞ (besselCoefficientCutoff a k) := (outerCutoff_smooth _).smul ha
  rw [h a ha,h (besselCoefficientCutoff a k) hsm,
    (hk.iteratedFDeriv ℝ I.reverse.length).eq_of_nhds]

end ChaplyginBlowup.Sobolev
