import ChaplyginBlowup.AcousticWeakOrderedFluxProjection
import ChaplyginBlowup.AcousticRadialPressureJets
import ChaplyginBlowup.AcousticConjugatingSources
import ChaplyginBlowup.AcousticCombinedRadialSplit

/-! The exact three same-order source pieces in the differentiated
weighted acoustic equations. The two pressure potentials use their
own densities. The spatial-weight part has the ordinary source bound
on every subinterval with the same chosen potential. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz Dyadic

set_option maxHeartbeats 5800000 in
/-- Build the exact three physical same-order sources from a C¹
background and split their ordinary and annular costs on each prefix. -/
theorem exists_weak_ordered_acoustic_sources_of_contDiffOne {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I)
    (U : List Space → Variables ℝ) (hU : ∀ l : List Space, l.length = n+1 → (U l).Sobolev τ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {γ : SpaceTime → ℝ} {B : ℝ → ℝ}
    (hB : ∀ r, 0 ≤ B r) {b₀ : ℝ} (hB₀ : ∀ r ≥ 0, B r ≤ b₀)
    {a b α R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (mc : Measurable c) (hOrigin : ∀ t, 0 < c (t,0))
    (mB : Measurable B) (hBmono : AntitoneOn B (Ioi 0))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ annularDensityThreshold) :
    let O := I ×ˢ (univ : Set Space)
    let W (i : Fin (n+1) → Fin 3) := U (List.ofFn (fun j => axis (i j)))
    let K (i : Fin (n+1) → Fin 3) :=
      weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U
    let G (i : Fin (n+1) → Fin 3) :=
      weakAcousticFluxDivergenceFirst i (fun z => vectorFluxMap (c z) (v z)) U
    let J (i : Fin (n+1) → Fin 3) (z : SpaceTime) := -(velocitySkew v z) ((W i).q z)
    let p (i : Fin (n+1) → Fin 3) (z : SpaceTime) := 2*γ z*(W i).p z
    let g (z : SpaceTime) := gradient (fun y => Real.log (conjugatingWeight α R y)) z.2
    let L i z := conjugatingPressureSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)
    let f i z := conjugatingScalarSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)
    let M := 2+3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
    let C := (b+a⁻¹+massEstimateConstant*(b+b^3))*(|α|/2)
    ContDiffOn ℝ 1 c O → ContDiffOn ℝ 1 v O → ContinuousOn γ O →
    (∀ z ∈ O, a ≤ c z ∧ c z ≤ b ∧ ‖v z‖ ≤ b) →
    (∀ z ∈ O, ‖fderiv ℝ (fun x : Space => c (z.1,x)) z.2‖ ≤ B ‖z.2‖ ∧
      ‖fderiv ℝ (fun x : Space => v (z.1,x)) z.2‖ ≤ B ‖z.2‖ ∧ ‖γ z‖ ≤ B ‖z.2‖) →
    (∀ᵐ t ∂τ, MemLp (fun x => familyKinetic W (t,x)) 2 (volume : Measure Space)) →
    ∃ S V A : (Fin (n+1) → Fin 3) → Variables ℝ,
      (∀ i, (S i).Sobolev τ ∧ (V i).Sobolev τ ∧ (A i).Sobolev τ ∧
        (S i).p = extendTime I (G i) ∧ (V i).p = extendTime I (p i) ∧ (A i).p = f i ∧
        IsMassSource τ (fun _ _ => 1) (extendTime I (K i)) (S i) ∧
        IsMassSource τ (fun t x => (c (t,x))⁻¹) (extendTime I (J i)) (V i) ∧
        IsMassSource τ (fun t x => (c (t,x))⁻¹) (L i) (A i) ∧
        AEStronglyMeasurable (extendTime I (K i)) (τ.prod volume) ∧
        AEStronglyMeasurable (extendTime I (J i)) (τ.prod volume)) ∧
      (∀ z, componentNorm (fun i => extendTime I (K i)) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ z, componentNorm (fun i => extendTime I (J i)) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ z, componentNorm (fun i => (S i).p) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ z, componentNorm (fun i => (V i).p) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ (σ : Measure ℝ) [SFinite σ], σ ≤ τ →
        ordinaryNorm σ (familyKinetic A) ≤ ENNReal.ofReal (C/R)*ordinaryNorm σ (familyKinetic W)) ∧
      ∀ (σ : Measure ℝ) [SFinite σ], σ ≤ τ → ∀ k : ℝ, 0 ≤ k →
        ∃ P Q : (Fin (n+1) → Fin 3) → Variables ℝ,
          (∀ i, (P i).Sobolev σ ∧ (Q i).Sobolev σ ∧
            (S i+V i+A i).p = (P i).p+(Q i).p ∧
            (S i+V i+A i).potential =ᵐ[σ.prod volume] (P i).potential+(Q i).potential) ∧
          ordinaryNorm σ (familyKinetic P) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            (ENNReal.ofReal (M*k+C/R)*ordinaryNorm σ (familyKinetic W)) ∧
          sourceNorm σ (familyKinetic Q) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            ((2*ENNReal.ofReal M*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy σ (familyKinetic W)) := by
  intro O W K G J p g L f M C hc hv hγ hcoef hRad hKin
  let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
  let M₁ := 3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hm₁ : M₁ ≤ M := by dsimp only [M]; change M₁ ≤ 2+M₁; linarith
  have hm₂ : 2 ≤ M := by dsimp only [M]; change 2 ≤ 2+M₁; linarith
  have hW (i : Fin (n+1) → Fin 3) : (W i).Sobolev τ := hU _ (by simp [W])
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hOrigin t)
  have mρ : Measurable (Function.uncurry ρ) := mc.inv
  have mv : AEStronglyMeasurable v (τ.prod volume) :=
    continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ hv.continuousOn
  have hc' : ∀ᵐ z ∂τ.prod volume, a ≤ c z ∧ c z ≤ b ∧ ‖v z‖ ≤ b :=
    (ae_on_time_cylinder hI.measurableSet hτ).mono hcoef
  have hJac (z : SpaceTime) (hz : z ∈ O) : ‖velocityJacobian v z‖ ≤ B ‖z.2‖ ∧ ‖γ z‖ ≤ B ‖z.2‖ :=
    ⟨(hRad z hz).2.1,(hRad z hz).2.2⟩
  have hKin' (i : Fin (n+1) → Fin 3) :
      ∀ᵐ t ∂τ, MemLp (fun x => (W i).kinetic (t,x)) 2 (volume : Measure Space) := by
    filter_upwards [hKin,(hW i).kinetic_meas.prodMk_left] with t ht hm
    refine ht.mono' hm (Eventually.of_forall fun x => ?_)
    exact norm_le_componentNorm (fun j => (W j).kinetic) i (t,x)
  obtain ⟨S,hS,hK,hpS⟩ := exists_weak_ordered_acoustic_flux_projected_source_of_contDiffOne hI τ hτ U hU hB hB₀ ha
    (b := b) hc hv (fun z hz => ⟨(hcoef z hz).1,(hcoef z hz).2.1⟩)
    (fun z hz => ⟨(hRad z hz).1,(hRad z hz).2.1⟩) hKin
  obtain ⟨V,hV,hJ,hpV⟩ :=
    exists_radial_acoustic_pressure_jets_of_contDiffOne hI τ hτ hρ₀ mρ hρ W hW hKin hB hB₀ hv hγ hJac
  obtain ⟨A,hA,hBound⟩ := exists_conjugating_acoustic_mass_source τ α hR ha hab mc mv hOrigin hc' hρ W hW hKin'
  have hScale (z : SpaceTime) {m : ℝ} (hm : m ≤ M) :
      m*B ‖z.2‖*‖familyKinetic W z‖ ≤ M*B ‖z.2‖*‖familyKinetic W z‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (hB _)) (norm_nonneg _)
  refine ⟨S,V,A,?_,fun z => (hK z).trans (hScale z hm₁),fun z => (hJ z).trans (hScale z hm₂),
    fun z => (hpS z).trans (hScale z hm₁),fun z => (hpV z).trans (hScale z hm₂),hBound,?_⟩
  · intro i
    obtain ⟨hsp,hs,hsK,_,ms⟩ := hS i
    obtain ⟨hvp,hv',hvJ,_,mv'⟩ := hV i
    obtain ⟨haP,ha',haL⟩ := hA i
    exact ⟨hs,hv',ha',hsp,hvp,haP,hsK,hvJ,haL,ms,mv'⟩
  · intro σ _ hστ k hk
    have hProd := Measure.prod_mono hστ (le_refl (volume : Measure Space))
    have hRate : 0 ≤ C/R := by
      have hb : 0 ≤ b := (ha.trans_le hab).le
      have hMass : 0 ≤ massEstimateConstant := massEstimateConstant_pos.le
      dsimp only [C]
      positivity
    apply acoustic_combined_projected_radial_split σ hρ₀ mρ hρ hk
      (zero_le_two.trans hm₂) hRate hB hBmono (mB.comp measurable_snd.norm) (familyKinetic W)
      S V A (fun i => extendTime I (K i)) (fun i => extendTime I (J i))
      (fun i => sobolev_measure_mono hστ (hS i).2.1)
      (fun i => sobolev_measure_mono hστ (hV i).2.1)
      (fun i => sobolev_measure_mono hστ (hA i).2.1)
      (fun i => (hS i).2.2.1.mono hστ) (fun i => (hV i).2.2.1.mono hστ)
      (fun i => (hS i).2.2.2.2.mono_measure hProd) (fun i => (hV i).2.2.2.2.mono_measure hProd)
      (fun z => (hK z).trans (hScale z hm₁)) (fun z => (hJ z).trans (hScale z hm₂))
      (fun z => (hpS z).trans (hScale z hm₁)) (fun z => (hpV z).trans (hScale z hm₂))
      (hBound σ hστ)


theorem exists_weak_ordered_acoustic_sources {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I)
    (U : List Space → Variables ℝ) (hU : ∀ l : List Space, l.length = n+1 → (U l).Sobolev τ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {γ : SpaceTime → ℝ} {B : ℝ → ℝ}
    (hB : ∀ r, 0 ≤ B r) {b₀ : ℝ} (hB₀ : ∀ r ≥ 0, B r ≤ b₀)
    {a b α R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (mc : Measurable c) (hOrigin : ∀ t, 0 < c (t,0))
    (mB : Measurable B) (hBmono : AntitoneOn B (Ioi 0))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ annularDensityThreshold) :
    let O := I ×ˢ (univ : Set Space)
    let W (i : Fin (n+1) → Fin 3) := U (List.ofFn (fun j => axis (i j)))
    let K (i : Fin (n+1) → Fin 3) :=
      weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U
    let G (i : Fin (n+1) → Fin 3) :=
      weakAcousticFluxDivergenceFirst i (fun z => vectorFluxMap (c z) (v z)) U
    let J (i : Fin (n+1) → Fin 3) (z : SpaceTime) := -(velocitySkew v z) ((W i).q z)
    let p (i : Fin (n+1) → Fin 3) (z : SpaceTime) := 2*γ z*(W i).p z
    let g (z : SpaceTime) := gradient (fun y => Real.log (conjugatingWeight α R y)) z.2
    let L i z := conjugatingPressureSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)
    let f i z := conjugatingScalarSource (c z) ((W i).p z) (v z) ((W i).q z) (g z)
    let M := 2+3*Real.sqrt 3*((a^2)⁻¹+3*b^2+1)*((n:ℝ)+1)
    let C := (b+a⁻¹+massEstimateConstant*(b+b^3))*(|α|/2)
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O → ContinuousOn γ O →
    (∀ z ∈ O, a ≤ c z ∧ c z ≤ b ∧ ‖v z‖ ≤ b) →
    (∀ z ∈ O, ‖fderiv ℝ (fun x : Space => c (z.1,x)) z.2‖ ≤ B ‖z.2‖ ∧
      ‖fderiv ℝ (fun x : Space => v (z.1,x)) z.2‖ ≤ B ‖z.2‖ ∧ ‖γ z‖ ≤ B ‖z.2‖) →
    (∀ᵐ t ∂τ, MemLp (fun x => familyKinetic W (t,x)) 2 (volume : Measure Space)) →
    ∃ S V A : (Fin (n+1) → Fin 3) → Variables ℝ,
      (∀ i, (S i).Sobolev τ ∧ (V i).Sobolev τ ∧ (A i).Sobolev τ ∧
        (S i).p = extendTime I (G i) ∧ (V i).p = extendTime I (p i) ∧ (A i).p = f i ∧
        IsMassSource τ (fun _ _ => 1) (extendTime I (K i)) (S i) ∧
        IsMassSource τ (fun t x => (c (t,x))⁻¹) (extendTime I (J i)) (V i) ∧
        IsMassSource τ (fun t x => (c (t,x))⁻¹) (L i) (A i) ∧
        AEStronglyMeasurable (extendTime I (K i)) (τ.prod volume) ∧
        AEStronglyMeasurable (extendTime I (J i)) (τ.prod volume)) ∧
      (∀ z, componentNorm (fun i => extendTime I (K i)) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ z, componentNorm (fun i => extendTime I (J i)) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ z, componentNorm (fun i => (S i).p) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ z, componentNorm (fun i => (V i).p) z ≤ M*B ‖z.2‖*‖familyKinetic W z‖) ∧
      (∀ (σ : Measure ℝ) [SFinite σ], σ ≤ τ →
        ordinaryNorm σ (familyKinetic A) ≤ ENNReal.ofReal (C/R)*ordinaryNorm σ (familyKinetic W)) ∧
      ∀ (σ : Measure ℝ) [SFinite σ], σ ≤ τ → ∀ k : ℝ, 0 ≤ k →
        ∃ P Q : (Fin (n+1) → Fin 3) → Variables ℝ,
          (∀ i, (P i).Sobolev σ ∧ (Q i).Sobolev σ ∧
            (S i+V i+A i).p = (P i).p+(Q i).p ∧
            (S i+V i+A i).potential =ᵐ[σ.prod volume] (P i).potential+(Q i).potential) ∧
          ordinaryNorm σ (familyKinetic P) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            (ENNReal.ofReal (M*k+C/R)*ordinaryNorm σ (familyKinetic W)) ∧
          sourceNorm σ (familyKinetic Q) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            ((2*ENNReal.ofReal M*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy σ (familyKinetic W)) := by
  intro O W K G J p g L f M C hc hv hγ hcoef hRad hKin
  exact exists_weak_ordered_acoustic_sources_of_contDiffOne hI τ hτ U hU hB hB₀ ha hab hR mc hOrigin
    mB hBmono hρ (hc.of_le (by simp)) (hv.of_le (by simp)) hγ hcoef hRad hKin

end ChaplyginBlowup.Acoustic
