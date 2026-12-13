import ChaplyginBlowup.AcousticWeakBalanceC1Test
import ChaplyginBlowup.AcousticWeakFluxCommutator

/-! Pure spatial Leibniz rules against compact first-order tests, with
the actual time-continuous spatial coefficients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

private theorem continuous_directional_of_contDiffOne {φ : SpaceTime → ℝ}
    (hφ : ContDiff ℝ 1 φ) (d : SpaceTime) : Continuous (directional d φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem integrable_against_test {I : Set ℝ} {u φ : SpaceTime → ℝ}
    (hu : LocallyIntegrableOn u (Prod.fst ⁻¹' I) volume) (hφ : Continuous φ)
    (hK : HasCompactSupport φ) (hS : tsupport φ ⊆ Prod.fst ⁻¹' I) :
    Integrable (fun z => u z*φ z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
    ((hu.integrableOn_compact_subset hS hK).mul_continuousOn hφ.continuousOn hK)
  intro z hz
  exact subset_tsupport _ (Function.mem_support.mpr fun he =>
    Function.mem_support.mp hz (by simp [he]))

theorem IsSlabWeakSpatialDerivative.test_eq_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {e : Space} {u u' : SpaceTime → ℝ} (h : IsSlabWeakSpatialDerivative I e u u')
    {φ : SpaceTime → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ Prod.fst ⁻¹' I) :
    (∫ z, u' z*φ z) = -(∫ z, u z*directional (0,e) φ z) := by
  let A (z : SpaceTime) := (-u z) • e
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hA : LocallyIntegrableOn A (Prod.fst ⁻¹' I) volume :=
    L.locallyIntegrableOn_comp h.value_local.neg
  have hFormula {ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ 1 ψ) :
      balanceTest 0 A u' ψ = fun z => u z*directional (0,e) ψ z+u' z*ψ z := by
    funext z
    simp only [balanceTest,A,Pi.zero_apply,zero_mul,zero_sub]
    rw [real_inner_smul_left,
      real_inner_comm (spatialGradient ψ z) e,spatialGradient_inner (hψ.differentiable one_ne_zero z)]
    simp only [neg_mul,neg_neg,directional]
  have hIntegrable {ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ 1 ψ)
      (hKψ : HasCompactSupport ψ) (hSψ : tsupport ψ ⊆ Prod.fst ⁻¹' I) :
      Integrable (fun z => u z*directional (0,e) ψ z) volume ∧
      Integrable (fun z => u' z*ψ z) volume := by
    refine ⟨integrable_against_test h.value_local (continuous_directional_of_contDiffOne hψ (0,e))
      (hKψ.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ ((0,e) : SpaceTime)).trans hSψ),
        integrable_against_test h.derivative_local hψ.continuous hKψ hSψ⟩
  have hW : WeakBalanceOn I 0 A u' := by
    intro ψ hψ hKψ hSψ
    have hc : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    obtain ⟨hL,hR⟩ := hIntegrable hc hKψ hSψ
    rw [hFormula hc]
    refine ⟨hL.add hR,?_⟩
    rw [integral_add hL hR,h.test_eq ψ hψ hKψ hSψ,add_neg_cancel]
  have hW' := (hW.test_contDiffOne hI (fun _ _ => integrableAtFilter_zero) hA
    h.derivative_local hφ hK hS).2
  obtain ⟨hL,hR⟩ := hIntegrable hφ hK hS
  rw [hFormula hφ,integral_add hL hR] at hW'
  exact eq_neg_of_add_eq_zero_right hW'

theorem IsSlabWeakSpatialDerivative.mul_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {e : Space} {u u' a : SpaceTime → ℝ} (hu : IsSlabWeakSpatialDerivative I e u u')
    (ha : ContDiffOn ℝ 1 a (Prod.fst ⁻¹' I)) :
    IsSlabWeakSpatialDerivative I e (fun z => u z*a z)
      (fun z => u' z*a z+u z*directional (0,e) a z) := by
  let O : Set SpaceTime := Prod.fst ⁻¹' I
  let d : SpaceTime := (0,e)
  have hO : IsOpen O := hI.preimage continuous_fst
  have hda : ContinuousOn (directional d a) O :=
    ((ha.fderiv_of_isOpen hO (m := 0) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hValue := hu.value_local.mul_continuousOn ha.continuousOn hO.isLocallyClosed
  have hL := hu.derivative_local.mul_continuousOn ha.continuousOn hO.isLocallyClosed
  have hR := hu.value_local.mul_continuousOn hda hO.isLocallyClosed
  refine ⟨hValue,hL.add hR,?_⟩
  intro φ hφ hK hS
  let g (z : SpaceTime) := a z*φ z
  have hgS : tsupport g ⊆ O := tsupport_mul_subset_right.trans hS
  have hgK : HasCompactSupport g := hK.mul_left
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z ∈ O
    · exact (ha.contDiffAt (hO.mem_nhds hz)).mul (hφ.of_le (by simp)).contDiffAt
    · have hn : z ∈ (tsupport φ)ᶜ := fun hz' => hz (hS hz')
      have he : g =ᶠ[𝓝 z] 0 :=
        Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hn) fun y hy => by
          change a y*φ y = 0
          have hy₀ : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [hy₀,mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hRule (z : SpaceTime) : directional d g z =
      a z*directional d φ z+directional d a z*φ z := by
    by_cases hz : z ∈ O
    · have ha' := (ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hφ' := hφ.differentiable (by simp) z
      simp only [g,directional,fderiv_fun_mul ha' hφ',add_apply,smul_apply,smul_eq_mul]
      ring
    · have hn : z ∉ tsupport φ := fun hz' => hz (hS hz')
      have hgn : z ∉ tsupport g := fun hz' => hz (hgS hz')
      simp only [directional,fderiv_of_notMem_tsupport ℝ hn,fderiv_of_notMem_tsupport ℝ hgn,
        zero_apply,image_eq_zero_of_notMem_tsupport hn,mul_zero,add_zero]
  have h₀ := hu.test_eq_contDiffOne hI hg hgK hgS
  have hiL := integrable_against_test hL hφ.continuous hK hS
  have hiR := integrable_against_test hR hφ.continuous hK hS
  have hiV := integrable_against_test hValue (continuous_directional_of_contDiffOne (hφ.of_le (by simp)) d)
    (hK.fderiv_apply ℝ d) ((tsupport_fderiv_apply_subset ℝ d).trans hS)
  have heL : (fun z => u' z*g z) = (fun z => u' z*a z*φ z) :=
    funext fun z => (mul_assoc ..).symm
  have heR : (fun z => u z*directional d g z) =
      (fun z => (u z*a z)*directional d φ z+(u z*directional d a z)*φ z) := by
    funext z
    rw [hRule,mul_add,mul_assoc,mul_assoc]
  rw [heL,heR,integral_add hiV hiR] at h₀
  simp_rw [add_mul]
  rw [integral_add hiL hiR]
  linarith only [h₀]

theorem weakSpatialProductWord_derivative_contDiffOne_le {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} {l : List Space}
    (ha : ∀ k : List Space, k.length ≤ l.length → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} {e : Space}
    (hu : ∀ j : List Space, j.length ≤ l.length → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    IsSlabWeakSpatialDerivative I e (weakSpatialProductWord a u l)
      (weakSpatialProductWord a u (e::l)) := by
  let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
  let P (p : List Space × List Space) : SpaceTime → ℝ := fun z => u p.2 z*A p.1 z
  let P₁ (p : List Space × List Space) := P (e::p.1,p.2)
  let P₂ (p : List Space × List Space) := P (p.1,e::p.2)
  have hTerm (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
      IsSlabWeakSpatialDerivative I e (P p) (P₁ p+P₂ p) := by
    have hLen := derivativePartitions_length hp
    have hProduct := (hu p.2 (by omega)).mul_contDiffOne hI (ha p.1 (by omega))
    change IsSlabWeakSpatialDerivative I e (P p) (fun z => P₂ p z+P₁ p z) at hProduct
    rw [show P₁ p+P₂ p = (fun z => P₂ p z+P₁ p z) from funext fun z => add_comm _ _]
    exact hProduct
  have hNext : weakSpatialProductWord a u (e::l) =
      ((derivativePartitions l).map (fun p => P₁ p+P₂ p)).sum := by
    change ((derivativePartitions (e::l)).map P).sum = _
    simp only [derivativePartitions,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    change ((derivativePartitions l).map P₁).sum+((derivativePartitions l).map P₂).sum = _
    rw [List.sum_map_add]
  rw [hNext]
  exact IsSlabWeakSpatialDerivative.listSum (derivativePartitions l) hTerm

theorem weakSpatialProductWord_derivative_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} (ha : ∀ k : List Space, ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} {e : Space} {l : List Space}
    (hu : ∀ j : List Space, j.length ≤ l.length → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    IsSlabWeakSpatialDerivative I e (weakSpatialProductWord a u l)
      (weakSpatialProductWord a u (e::l)) :=
  weakSpatialProductWord_derivative_contDiffOne_le hI (fun k _ => ha k) hu

theorem weakSpatialFluxCommutator_derivative_contDiffOne_le {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} {l : List Space}
    (ha : ∀ k : List Space, k.length ≤ l.length → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} {e : Space}
    (hu : ∀ j : List Space, j.length < l.length → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
    let L := commutatorPartitions l
    IsSlabWeakSpatialDerivative I e (weakSpatialFluxCommutator a u l)
      ((L.map (fun j z => u (e::j.2) z*A j.1 z)).sum+
        (L.map (fun j z => u j.2 z*A (e::j.1) z)).sum) := by
  intro A L
  let P (j : List Space × List Space) : SpaceTime → ℝ := fun z => u (e::j.2) z*A j.1 z
  let Q (j : List Space × List Space) : SpaceTime → ℝ := fun z => u j.2 z*A (e::j.1) z
  change IsSlabWeakSpatialDerivative I e _ ((L.map P).sum+(L.map Q).sum)
  rw [← List.sum_map_add]
  apply IsSlabWeakSpatialDerivative.listSum L
  intro j hj
  have hLen := derivativePartitions_length (List.mem_filter.mp (show j ∈
    (derivativePartitions l).filter (fun p => !p.1.isEmpty) from hj)).1
  exact (hu j.2 (commutatorPartitions_right_length hj)).mul_contDiffOne hI (ha j.1 (by omega))

theorem weakSpatialFluxCommutator_derivative_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} (ha : ∀ k : List Space, ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} {e : Space} {l : List Space}
    (hu : ∀ j : List Space, j.length < l.length → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
    let L := commutatorPartitions l
    IsSlabWeakSpatialDerivative I e (weakSpatialFluxCommutator a u l)
      ((L.map (fun j z => u (e::j.2) z*A j.1 z)).sum+
        (L.map (fun j z => u j.2 z*A (e::j.1) z)).sum) :=
  weakSpatialFluxCommutator_derivative_contDiffOne_le hI (fun k _ => ha k) hu

end ChaplyginBlowup.Acoustic
