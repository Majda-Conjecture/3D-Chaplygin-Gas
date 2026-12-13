import ChaplyginBlowup.AcousticFiniteRawPressure
import ChaplyginBlowup.AcousticOriginalPressureTrace
import ChaplyginBlowup.AcousticFinitePressureOrderedSource
import ChaplyginBlowup.AcousticMassRawLeibniz

/-! Read the actual ordered pressure potentials and mass equation on the
same original linear solution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 20000000 in
/-- On every retained order the original mass equation, differentiated
against the same raw forcing, gives the gradient already present in the
finite acoustic equation. -/
theorem FiniteAcousticSlabSolution.exists_original_pressureSpatialData
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R κ : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m) (hκ : 0 < κ)
    {c γ f' : SpaceTime → ℝ} {v u F J₀ : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J₀)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hc₀ : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hSame : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(X.spatialTrace [] t x).fst,(X.spatialTrace [] t x).snd))
    (hE : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (E [] t x).snd = weightedPressureBase a R v u F γ (t,x)) :
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let J (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
      (hPressure : IsMassSource (timeMeasure T) ρ J Y.source)
      (hD : ∀ l, l.length ≤ m → MemLp (D l) ∞ (labelSlabMeasure T)),
    (∀ l, l.length ≤ m → StronglyMeasurable (D l)) →
    (∀ l, l.length < m → ∃ C : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x => D l (t,x))) →
    ∃ (H : List Space → spaceFirstL2 T)
      (P : AcousticFinitePressureSpatialData T m κ ρ hρ hD Y.source (H [])),
      (∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (H []) t) ∧
      P.raw = H ∧ ∀ l, l.length ≤ m →
      (slabSpatialSlices T).symm (P.gradient l) =
        acousticVectorL2.compLpL 2 (timeMeasure T) ((X.external+X.feedback) l) := by
  intro ρ J D hρ hPos hPressure hD hDm hLip
  let τ := timeMeasure T
  let L := slabSpatialSlices T
  let M := acousticVectorL2.compLpL 2 τ
  let Q (l : List Space) := M ((X.external+X.feedback) l)
  obtain ⟨A,_,hA,hH⟩ := X.exists_rawPressureSpatialJets basis hT hR hm hc hv G hG hG₀
  let H (l : List Space) := L (M ((X.rawExternal+A) l))
  have hBase := X.rawPressure_rep_original hT Y hc₀ hSame hE (A []) hA
  have hRaw : ∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] L.symm (H []) t := by
    change ∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] L.symm (L (M ((X.rawExternal+A) []))) t
    rw [L.symm_apply_apply]
    exact hBase
  have hY : MemLp Y.source.q 2 (labelSlabMeasure T) :=
    (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.sndL 2 ℝ ℝ Space).map_zero Y.source_l2
  obtain ⟨P,hP⟩ := exists_finitePressureSpatialData_of_massEquation m hκ hρ hPos hPressure
    Y.source_sobolev hY H hH hRaw hD hDm hLip
  have hQ₀ := X.projectedPressure_rep_original hT hκ Y hc₀ hSame hρ hPos hE hPressure
  have he : L.symm (P.gradient []) = Q [] := by
    apply Lp.ext
    filter_upwards [P.gradient_represents [],hQ₀] with t hp hq
    apply Lp.ext
    filter_upwards [hp,hq] with x hx hy
    rw [P.potential_base] at hx
    exact hx.trans hy.symm
  have hGrad : HasTimeL2SpatialWeakDerivativesTo m (fun l => L.symm (P.gradient l)) := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [L,LinearIsometryEquiv.apply_symm_apply] using P.gradient_spatial l e hl
  exact ⟨H,P,hRaw,hP,fun l hl => hGrad.eq_of_base X.projectedPressure_derivatives he l hl hl⟩

end ChaplyginBlowup.Acoustic
