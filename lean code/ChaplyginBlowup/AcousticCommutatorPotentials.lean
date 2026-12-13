import ChaplyginBlowup.AcousticOrderedCommutators
import ChaplyginBlowup.AcousticMassSourceAlgebra
import ChaplyginBlowup.AcousticMassSourceNorms

/-! Split the constant-density Helmholtz potential of the acoustic commutator.
Compute the potential of the terms with one derivative on a coefficient and subtract it from the original homogeneous Sobolev potential. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Helmholtz

theorem ae_on_time_cylinder {I : Set ℝ} (hI : MeasurableSet I) {τ : Measure ℝ}
    (hτ : ∀ᵐ t ∂τ, t ∈ I) :
    ∀ᵐ z ∂τ.prod (volume : Measure Space), z ∈ I ×ˢ (univ : Set Space) := by
  apply (Measure.ae_prod_iff_ae_ae (hI.prod MeasurableSet.univ)).2
  exact hτ.mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩

theorem continuousOn_time_cylinder_aestronglyMeasurable {I : Set ℝ} (hI : MeasurableSet I)
    {τ : Measure ℝ} (hτ : ∀ᵐ t ∂τ, t ∈ I) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : SpaceTime → E}
    (hF : ContinuousOn F (I ×ˢ (univ : Set Space))) : AEStronglyMeasurable F (τ.prod volume) := by
  classical
  let O := I ×ˢ (univ : Set Space)
  have hm : Measurable (O.piecewise F (fun _ => 0)) :=
    hF.measurable_piecewise continuousOn_const (hI.prod MeasurableSet.univ)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_on_time_cylinder hI hτ] with z hz
  exact piecewise_eq_of_mem O F (fun _ => 0) hz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem orderedCommutatorFirst_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (J : Fin (n+1) → SpaceTime) (d : SpaceTime)
    {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (orderedCommutatorFirst J d a u) O := by
  apply ContDiffOn.sum
  intro i _
  exact (directional_contDiffOn hO (J i) ha).clm_apply
    (directional_contDiffOn hO d (orderedDerivative_contDiffOn hO (List.ofFn (i.removeNth J)) hu))

private theorem orderedGradientFirst_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (J : Fin (n+1) → Fin 3) {a : SpaceTime → E →L[ℝ] ℝ}
    {u : SpaceTime → E} (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (orderedCommutatorGradientFirst J a u) O := by
  apply ContDiffOn.sum
  intro i _
  exact (orderedCommutatorFirst_contDiffOn hO (fun k => spatialDirection (J k))
    (spatialDirection i) ha hu).smul contDiffOn_const

private theorem orderedDivergenceFirst_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (J : Fin (n+1) → Fin 3) {a : SpaceTime → E →L[ℝ] Space}
    {u : SpaceTime → E} (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (orderedCommutatorDivergenceFirst J a u) O := by
  apply ContDiffOn.sum
  intro i _
  exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (orderedCommutatorFirst_contDiffOn hO (fun k => spatialDirection (J k)) (spatialDirection i) ha hu)

set_option maxHeartbeats 1800000 in
/-- Split the actual commutator potential at positive order. The first and
remaining vector fields give true constant-density potentials. Their sum
is the original commutator in its given Sobolev representative. -/
theorem exists_helmholtz_commutator_split {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I) {n : ℕ}
    {a : SpaceTime → E →L[ℝ] ℝ} {b : SpaceTime → E →L[ℝ] Space}
    {u : SpaceTime → E} :
    let O := I ×ˢ (univ : Set Space)
    let ρ : ℝ → Space → ℝ := fun _ _ => 1
    let C (i : Fin (n+1) → Fin 3) := Variables.ofFields
      (spatialDivergence (orderedCommutator (spatialDirections i) b u))
      (orderedCommutator (spatialDirections i) a u)
    let J₁ (i : Fin (n+1) → Fin 3) := orderedCommutatorGradientFirst i a u
    let p₁ (i : Fin (n+1) → Fin 3) := orderedCommutatorDivergenceFirst i b u
    let J₂ (i : Fin (n+1) → Fin 3) (z : SpaceTime) :=
      ∑ j : Fin 3, orderedCommutatorRemainder (spatialDirections i) (spatialDirection j) a u z • axis j
    let p₂ (i : Fin (n+1) → Fin 3) (z : SpaceTime) :=
      ∑ j : Fin 3, orderedCommutatorRemainder (spatialDirections i) (spatialDirection j) b u z j
    ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ b O → ContDiffOn ℝ ∞ u O →
    (∀ i, (C i).Sobolev τ) →
    (∀ i, ∀ᵐ t ∂τ, MemLp (fun x => J₁ i (t,x)) 2 volume) →
    ∃ V L : (Fin (n+1) → Fin 3) → Variables ℝ, ∀ i,
      (V i).p = p₁ i ∧ EqOn (L i).p (p₂ i) O ∧
      (V i).Sobolev τ ∧ (L i).Sobolev τ ∧
      IsMassSource τ ρ (J₁ i) (V i) ∧ IsMassSource τ ρ (J₂ i) (L i) ∧
      AEStronglyMeasurable (J₂ i) (τ.prod volume) ∧
      L i + V i = C i := by
  intro O ρ C J₁ p₁ J₂ p₂ ha hb hu hC hJ
  have hO : IsOpen O := hI.prod isOpen_univ
  have h₀ (t : ℝ) : 0 < ρ t 0 := zero_lt_one
  have hm : Measurable (Function.uncurry ρ) := measurable_const
  have hd (t : ℝ) : ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold := by
    exact Eventually.of_forall fun x => by simp [ρ,relativeDensity,annularDensityThreshold_pos.le]
  have hh (t : ℝ) : ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hd t).mono fun _ h => h.trans annularDensityThreshold_le_half
  have mJ (i : Fin (n+1) → Fin 3) : AEStronglyMeasurable (J₁ i) (τ.prod volume) :=
    continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ
      (orderedGradientFirst_contDiffOn hO i ha hu).continuousOn
  have mp (i : Fin (n+1) → Fin 3) : AEStronglyMeasurable (p₁ i) (τ.prod volume) :=
    continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ
      (orderedDivergenceFirst_contDiffOn hO i hb hu).continuousOn
  obtain ⟨V,hV⟩ := exists_family_mass_source τ h₀ hm hd p₁ J₁ mp mJ hJ
  refine ⟨V, (fun i => C i - V i), ?_⟩
  intro i
  obtain ⟨ep,hVS,hVM⟩ := hV i
  have hQ : (C i).q - J₁ i =ᵐ[τ.prod volume] J₂ i := by
    filter_upwards [ae_on_time_cylinder hI.measurableSet hτ] with z hz
    obtain ⟨t,x⟩ := z
    have hCs := orderedCommutator_contDiffOn hO (spatialDirections i) ha hu
    have hs := spatialGradient_slice ((hCs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    change gradient (fun y => orderedCommutator (spatialDirections i) a u (t,y)) x - J₁ i (t,x) = _
    rw [← hs, spatialGradient_orderedCommutator_split hO i ha hu hz]
    change J₁ i (t,x) + J₂ i (t,x) - J₁ i (t,x) = _
    abel
  refine ⟨ep,?_,hVS,(hC i).sub hVS,hVM,?_,?_,Variables.sub_add_cancel ..⟩
  · intro z hz
    change (C i).p z - (V i).p z = p₂ i z
    rw [ep]
    change spatialDivergence (orderedCommutator (spatialDirections i) b u) z - p₁ i z = _
    rw [spatialDivergence_orderedCommutator_split hO i hb hu hz]
    change p₁ i z + p₂ i z - p₁ i z = _
    ring
  · exact ((IsMassSource.of_canonical_gradient (ρ := ρ) (hC i)).sub h₀
      (fun _ => aemeasurable_const) hh hVM).congr_raw hQ
  · exact ((hC i).q_meas.sub (mJ i)).congr hQ

end ChaplyginBlowup.Acoustic
