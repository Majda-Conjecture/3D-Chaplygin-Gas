import ChaplyginBlowup.AcousticFinitePressureProjection
import ChaplyginBlowup.AcousticPressureSpatialJets
import ChaplyginBlowup.SlabSpatialWeakDerivative

/-! Finite spatial derivatives of the original pressure potential and gradient.
The only density multipliers required are those through the target order. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev

/-- Pressure derivatives for a fixed physical mass equation, with finite
coefficient assumptions. The zeroth potential is the original pressure. -/
structure AcousticFinitePressureSpatialData (T : ℝ) (n : ℕ) (κ : ℝ)
    (ρ : ℝ → Space → ℝ) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hA : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
    (S : Variables ℝ) (F : spaceFirstL2 T) where
  potential : List Space → Variables ℝ
  raw : List Space → spaceFirstL2 T
  gradient : List Space → spaceFirstL2 T
  potential_base : potential [] = S
  raw_base : raw [] = F
  raw_spatial : HasSpatialWeakDerivativesTo n raw
  gradient_spatial : HasSpatialWeakDerivativesTo n gradient
  sobolev : ∀ l : List Space, l.length ≤ n → (potential l).Sobolev (timeMeasure T)
  gradient_integrable : ∀ l, MemLp (potential l).q 2 (labelSlabMeasure T)
  gradient_represents : ∀ l, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
    (slabSpatialSlices T).symm (gradient l) t x = (potential l).q (t,x)
  potential_spatial : ∀ l e, l.length < n →
    IsSlabWeakSpatialDerivative (Ioo 0 T) e (potential l).potential (potential (e::l)).potential
  density_equation : ∀ l : List Space, l.length ≤ n →
    let L := (slabSpatialSlices T).symm
    let B := piolaSlabMultiplierTo n hA
    let C := B [] (raw l)+spatialWeakCommutator B (fun j => raw j-gradient j) l
    κ*‖gradient l‖ ≤ ‖C‖ ∧
    ∀ᵐ t ∂timeMeasure T,
      let G := gradientSpace (volume : Measure Space)
      let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
      G.starProjection (M (L (gradient l) t)) = G.starProjection (L C t)

set_option maxHeartbeats 5000000 in
/-- The given mass equation and finite raw-source derivatives construct
finite derivatives of that same pressure, including its original potential. -/
theorem exists_finitePressureSpatialData_of_massEquation {T κ : ℝ} (n : ℕ) (hκ : 0 < κ)
    {ρ : ℝ → Space → ℝ} {H : SpaceTime → Space} {S : Variables ℝ}
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hLo : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (hEquation : IsMassSource (timeMeasure T) ρ H S)
    (hS : S.Sobolev (timeMeasure T)) (hSq : MemLp S.q 2 (labelSlabMeasure T))
    (raw : List Space → spaceFirstL2 T) (hRaw : HasSpatialWeakDerivativesTo n raw)
    (hH : ∀ᵐ t ∂timeMeasure T, (fun x => H (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (raw []) t) :
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)),
      (∀ l : List Space, l.length ≤ n → StronglyMeasurable (D l)) →
      (∀ l : List Space, l.length < n → ∃ C : ℝ≥0,
        ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x : Space => D l (t,x))) →
      ∃ Y : AcousticFinitePressureSpatialData T n κ ρ hρ hD S (raw []), Y.raw = raw := by
  intro D hD hDm hLip
  let τ := timeMeasure T
  let I := slabSpatialSlices T
  let Y := productL2Slices (E := Space) (μ := τ) (ν := (volume : Measure Space)) (hSq.toLp S.q)
  have hY : ∀ᵐ t ∂τ, (fun x => S.q (t,x)) =ᵐ[volume] Y t := by
    filter_upwards [productL2Slices_ae (hSq.toLp S.q),Measure.ae_ae_eq_curry_of_prod hSq.coeFn_toLp]
      with t ht hs
    filter_upwards [ht,hs] with x hx hy
    change Y t x = hSq.toLp S.q (t,x) at hx
    change hSq.toLp S.q (t,x) = S.q (t,x) at hy
    exact (hx.trans hy).symm
  have hEq := massSource_slabProjected_slices hEquation hρ (I.symm (raw [])) Y hH hY
  obtain ⟨U,hU₀,hU,hWeak⟩ :=
    exists_physicalProjectedGradient_finite_slabJets n hκ hρ hLo raw hRaw Y hEq hD hDm hLip
  let A (l : List Space) := I.symm (U l)
  have hA : HasTimeL2SpatialWeakDerivativesTo n A := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [A,I,LinearIsometryEquiv.apply_symm_apply] using hU l e hl
  have hA₀ : A [] = Y := by
    change I.symm (U []) = Y
    rw [hU₀,I.symm_apply_apply]
  have hBase : ∀ᵐ t ∂τ, (A [] t : Space → Space) =ᵐ[volume] fun x => S.q (t,x) := by
    rw [hA₀]
    exact hY.mono fun _ ht => ht.symm
  obtain ⟨V,hV₀,hVS,hVI,hVR,hVD⟩ := exists_pressurePotential_spatialJets n S hS hSq A hA hBase
  refine ⟨{
    potential := V
    raw := raw
    gradient := U
    potential_base := hV₀
    raw_base := rfl
    raw_spatial := hRaw
    gradient_spatial := hU
    sobolev := hVS
    gradient_integrable := hVI
    gradient_represents := hVR
    potential_spatial := hVD
    density_equation := ?_
  }, rfl⟩
  intro l hl
  have h := hWeak l hl
  exact ⟨h.1.trans (Submodule.norm_starProjection_apply_le _ _),h.2.2.2⟩

end ChaplyginBlowup.Acoustic
