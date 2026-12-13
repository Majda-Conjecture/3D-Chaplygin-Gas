import ChaplyginBlowup.AcousticWeakOrderedFluxBudget
import ChaplyginBlowup.AcousticRadialMassProjection
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Use constant-density Helmholtz potentials for the top commutators
of weak acoustic jets. The coefficient is differentiated only once. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz

private theorem weakAcousticFluxFirstSlot_meas {I : Set ℝ} (hI : IsOpen I) {τ : Measure ℝ}
    (hτ : ∀ᵐ t ∂τ, t ∈ I) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace ((ℝ × Space) →L[ℝ] E)] [BorelSpace ((ℝ × Space) →L[ℝ] E)]
    [SecondCountableTopology ((ℝ × Space) →L[ℝ] E)]
    {a : SpaceTime → (ℝ × Space) →L[ℝ] E}
    (ha : ContDiffOn ℝ 1 a (I ×ˢ (univ : Set Space))) {n : ℕ} (U : List Space → Variables ℝ)
    (hU : ∀ l : List Space, l.length = n+1 → (U l).Sobolev τ)
    (i : Fin (n+1) → Fin 3) (d : Fin 3) :
    AEStronglyMeasurable (weakAcousticFluxFirstSlot i d a U) (τ.prod volume) := by
  have hO : IsOpen (I ×ˢ (univ : Set Space)) := hI.prod isOpen_univ
  unfold weakAcousticFluxFirstSlot
  apply Finset.aestronglyMeasurable_fun_sum
  intro k _
  let l := axis d::List.ofFn (fun j => axis (k.removeNth i j))
  have hm := hU l (by simp [l])
  have hk := continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ
    (((ha.fderiv_of_isOpen hO (m := 0) (by simp)).clm_apply
      (contDiffOn_const (c := spatialDirection (i k)))).continuousOn)
  exact ((ContinuousLinearMap.apply ℝ E).flip).aestronglyMeasurable_comp₂ hk
    (hm.p_meas.prodMk hm.q_meas)

set_option maxHeartbeats 4000000 in
/-- Project the actual one-derivative flux terms using only the
background time regularity needed for their joint measurability. -/
theorem exists_weak_ordered_acoustic_flux_projected_source_of_contDiffOne {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I)
    (U : List Space → Variables ℝ) (hU : ∀ l : List Space, l.length = n+1 → (U l).Sobolev τ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ} (hB : ∀ r, 0 ≤ B r)
    {b₀ : ℝ} (hB₀ : ∀ r ≥ 0, B r ≤ b₀) {a b : ℝ} (ha : 0 < a) :
    let O := I ×ˢ (univ : Set Space)
    let F := fun z => scalarFluxMap (c z) (v z)
    let J := fun z => vectorFluxMap (c z) (v z)
    let W (i : Fin (n+1) → Fin 3) := U (List.ofFn (fun j => axis (i j)))
    let K (i : Fin (n+1) → Fin 3) := weakAcousticFluxGradientFirst i F U
    let G (i : Fin (n+1) → Fin 3) := weakAcousticFluxDivergenceFirst i J U
    let M := 3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
    ContDiffOn ℝ 1 c O → ContDiffOn ℝ 1 v O →
    (∀ z ∈ O, a ≤ c z ∧ c z ≤ b) →
    (∀ z ∈ O, ‖fderiv ℝ (fun x : Space => c (z.1,x)) z.2‖ ≤ B ‖z.2‖ ∧
      ‖fderiv ℝ (fun x : Space => v (z.1,x)) z.2‖ ≤ B ‖z.2‖) →
    (∀ᵐ t ∂τ, MemLp (fun x => familyKinetic W (t,x)) 2 (volume : Measure Space)) →
    ∃ S : (Fin (n+1) → Fin 3) → Variables ℝ,
      (∀ i, (S i).p = extendTime I (G i) ∧ (S i).Sobolev τ ∧
        IsMassSource τ (fun _ _ => 1) (extendTime I (K i)) (S i) ∧
        IsMassSource τ (fun _ _ => 1) (K i) (S i) ∧
        AEStronglyMeasurable (extendTime I (K i)) (τ.prod volume)) ∧
      (∀ z, componentNorm (fun i => extendTime I (K i)) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      ∀ z, componentNorm (fun i => (S i).p) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖ := by
  intro O F J W K G M hc hv hSpeed hRad hL2
  have hO : IsOpen O := hI.prod isOpen_univ
  have hF : ContDiffOn ℝ 1 F O := scalarFluxMap_contDiffOn hc hv
  have hJ : ContDiffOn ℝ 1 J O := vectorFluxMap_contDiffOn hc
    (fun z hz => (ha.trans_le (hSpeed z hz).1).ne') hv
  have mK (i : Fin (n+1) → Fin 3) : AEStronglyMeasurable (K i) (τ.prod volume) := by
    unfold K weakAcousticFluxGradientFirst
    apply Finset.aestronglyMeasurable_fun_sum
    intro d _
    let P := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis d)
    exact P.continuous.comp_aestronglyMeasurable (weakAcousticFluxFirstSlot_meas hI hτ hF U hU i d)
  have mG (i : Fin (n+1) → Fin 3) : AEStronglyMeasurable (G i) (τ.prod volume) := by
    unfold G weakAcousticFluxDivergenceFirst
    exact Finset.aestronglyMeasurable_fun_sum _ fun d _ =>
      (EuclideanSpace.proj d : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        (weakAcousticFluxFirstSlot_meas hI hτ hJ U hU i d)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hBound (z : SpaceTime) (hz : z ∈ O) :
      componentNorm K z ≤ M*B ‖z.2‖*‖familyKinetic W z‖ ∧
      componentNorm G z ≤ M*B ‖z.2‖*‖familyKinetic W z‖ := by
    let κ : ℝ := (a^2)⁻¹+3*b^2+1
    have he : DifferentiableAt ℝ (fun x : Space => (z.1,x)) z.2 :=
      (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
    have hC : DifferentiableAt ℝ (fun x : Space => c (z.1,x)) z.2 :=
      ((hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)).comp z.2 he
    have hV : DifferentiableAt ℝ (fun x : Space => v (z.1,x)) z.2 :=
      ((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)).comp z.2 he
    obtain ⟨hFc,hJc⟩ := acousticFluxMap_radial_fderiv_bound hC hV ha
      (hSpeed z hz).1 (hSpeed z hz).2 (hRad z hz).1 (hRad z hz).2
    have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
    have hr : 0 ≤ κ*B ‖z.2‖ := mul_nonneg hκ (hB _)
    have h := weak_acoustic_flux_first_radial_bound (n := n) F J U
      ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num))
      ((hJ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)) hr hFc hJc
    have hScale : 3*(((n:ℝ)+1)*(Real.sqrt 3*(κ*B ‖z.2‖))) = M*B ‖z.2‖ := by
      dsimp only [M,κ]
      ring
    simpa only [hScale] using h
  exact exists_time_radial_mass_source hI.measurableSet τ hτ (ρ := fun _ _ => 1)
    (fun _ => zero_lt_one) measurable_const
    (fun _ => Eventually.of_forall fun x => by
      simp [relativeDensity,annularDensityThreshold_pos.le])
    W G K mG mK hM hB hB₀ (fun z hz => (hBound z hz).1) (fun z hz => (hBound z hz).2) hL2


theorem exists_weak_ordered_acoustic_flux_projected_source {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I)
    (U : List Space → Variables ℝ) (hU : ∀ l : List Space, l.length = n+1 → (U l).Sobolev τ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ} (hB : ∀ r, 0 ≤ B r)
    {b₀ : ℝ} (hB₀ : ∀ r ≥ 0, B r ≤ b₀) {a b : ℝ} (ha : 0 < a) :
    let O := I ×ˢ (univ : Set Space)
    let F := fun z => scalarFluxMap (c z) (v z)
    let J := fun z => vectorFluxMap (c z) (v z)
    let W (i : Fin (n+1) → Fin 3) := U (List.ofFn (fun j => axis (i j)))
    let K (i : Fin (n+1) → Fin 3) := weakAcousticFluxGradientFirst i F U
    let G (i : Fin (n+1) → Fin 3) := weakAcousticFluxDivergenceFirst i J U
    let M := 3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    (∀ z ∈ O, a ≤ c z ∧ c z ≤ b) →
    (∀ z ∈ O, ‖fderiv ℝ (fun x : Space => c (z.1,x)) z.2‖ ≤ B ‖z.2‖ ∧
      ‖fderiv ℝ (fun x : Space => v (z.1,x)) z.2‖ ≤ B ‖z.2‖) →
    (∀ᵐ t ∂τ, MemLp (fun x => familyKinetic W (t,x)) 2 (volume : Measure Space)) →
    ∃ S : (Fin (n+1) → Fin 3) → Variables ℝ,
      (∀ i, (S i).p = extendTime I (G i) ∧ (S i).Sobolev τ ∧
        IsMassSource τ (fun _ _ => 1) (extendTime I (K i)) (S i) ∧
        IsMassSource τ (fun _ _ => 1) (K i) (S i) ∧
        AEStronglyMeasurable (extendTime I (K i)) (τ.prod volume)) ∧
      (∀ z, componentNorm (fun i => extendTime I (K i)) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      ∀ z, componentNorm (fun i => (S i).p) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖ := by
  intro O F J W K G M hc hv hSpeed hRad hL2
  exact exists_weak_ordered_acoustic_flux_projected_source_of_contDiffOne hI τ hτ U hU hB hB₀ ha
    (hc.of_le (by simp)) (hv.of_le (by simp)) hSpeed hRad hL2

end ChaplyginBlowup.Acoustic
