import ChaplyginBlowup.AcousticOriginalPressureSpatialData
import ChaplyginBlowup.AcousticFinitePressureDensityTransfer
import ChaplyginBlowup.AcousticFiniteDensityCoefficients

/-! The actual pressure readout needs only spatial regularity on the
closed time slab. Its density extension is immaterial to the fields. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 14000000 in
/-- Construct the actual pressure jets from the identified finite acoustic
field using only closed-slab derivatives of the sound speed. The output
uses the original density and retains the finite projected gradient. -/
private theorem FiniteAcousticSlabSolution.exists_original_pressureSpatialData_on_closedSlab_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c γ f' : SpaceTime → ℝ} {v u F J₀ : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J₀)
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hSame : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(X.spatialTrace [] t x).fst,(X.spatialTrace [] t x).snd))
    (hE : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (E [] t x).snd = weightedPressureBase a R v u F γ (t,x))
    (hMode : 5 ≤ m ∨ ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t)) :
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let J (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    ∀ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)),
    IsMassSource (timeMeasure T) ρ J Y.source →
    ∃ (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m cMax⁻¹ ρ hρ A Y.source H),
      (∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (D.raw []) t) ∧
      ∀ l, l.length ≤ m → (slabSpatialSlices T).symm (D.gradient l) =
        acousticVectorL2.compLpL 2 (timeMeasure T) ((X.external+X.feedback) l) := by
  intro ρ J hρ hPressure
  let τ := timeMeasure T
  let I := Icc (0:ℝ) T
  let L := slabSpatialSlices T
  let ρ' (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
  let D' (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ' z.1)) z.2
  have hcm (s : I) (x : Space) : 0 < c (s,x) := hMin.trans_le (hLower s x)
  obtain ⟨hAgree,_,hρ',_,hρLo,hDM,hDmeas,hDLip⟩ :=
    soundDensity_finite_spatial_coefficients_on_closedSlab (m-1) hT.le hMin hMax
      hContinuous hc hLower hUpper hv G (fun t l e hl => hG t l e (by omega)) hG₀
  have hEq : ρ' =ᵐ[τ] ρ := by
    filter_upwards [ae_timeInterior T] with t ht
    exact funext (hAgree t (Ioo_subset_Icc_self ht))
  have hPressure' : IsMassSource τ ρ' J Y.source := by
    filter_upwards [hPressure,hEq] with t ht he
    change ∃ H : VelocityL2, ∃ g : gradientSpace (volume : Measure Space),
      SolvesMassEquation (ρ' t) H (potentialOf g,g.val) ∧
        (fun x => J (t,x)) =ᵐ[volume] H ∧
        (fun x => Y.source.q (t,x)) =ᵐ[volume] g.val ∧
        (fun x => Y.source.potential (t,x)) =ᵐ[volume] potentialOf g
    rw [he]
    exact ht
  have hPos' : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), cMax⁻¹ ≤ ρ' t x :=
    Eventually.of_forall fun t => Eventually.of_forall (hρLo t)
  have hPos : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), cMax⁻¹ ≤ ρ t x := by
    filter_upwards [hPos',hEq] with t ht he
    rwa [he] at ht
  let A' (l : List Space) (hl : l.length ≤ m) : MemLp (D' l) ∞ (labelSlabMeasure T) := hDM l (by omega)
  obtain ⟨V,_,hV,hH⟩ := hMode.elim
    (fun h => X.exists_rawPressureSpatialJets basis hT hR h hc hv G hG hG₀)
    (fun h => X.exists_fixedRawPressureSpatialJets basis hT hR hm hc hv G h hG₀)
  let B (l : List Space) := L (acousticVectorL2.compLpL 2 τ ((X.rawExternal+V) l))
  have hNonzero (s : I) (x : Space) : c (s,x) ≠ 0 := (hcm s x).ne'
  have hJ : ∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] L.symm (B []) t := by
    change ∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume]
      L.symm (L (acousticVectorL2.compLpL 2 τ ((X.rawExternal+V) []))) t
    rw [L.symm_apply_apply]
    exact X.rawPressure_rep_original hT Y hNonzero hSame hE (V []) hV
  have hY : MemLp Y.source.q 2 (labelSlabMeasure T) :=
    (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.sndL 2 ℝ ℝ Space).map_zero Y.source_l2
  obtain ⟨D₁,hD₁⟩ := exists_finitePressureSpatialData_of_massEquation m (inv_pos.mpr hMax) hρ' hPos'
    hPressure' Y.source_sobolev hY B hH hJ A' (fun l hl => hDmeas l)
      (fun l hl => hDLip l (by omega))
  obtain ⟨A,D,hDpot,hD₀,hDgrad⟩ := D₁.exists_of_ae_eq_density hEq hρ
  have hRaw : D.raw = B := hD₀.trans hD₁
  have hSlice := X.projectedPressure_rep_original hT (inv_pos.mpr hMax) Y hNonzero hSame hρ hPos hE hPressure
  have hG₀' : L.symm (D.gradient []) = acousticVectorL2.compLpL 2 τ ((X.external+X.feedback) []) := by
    apply Lp.ext
    filter_upwards [D.gradient_represents [],hSlice] with t ht hs
    apply Lp.ext
    filter_upwards [ht,hs] with x hx hs'
    rw [D.potential_base] at hx
    exact hx.trans hs'.symm
  have hGrad : HasTimeL2SpatialWeakDerivativesTo m (fun l => L.symm (D.gradient l)) := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [L,LinearIsometryEquiv.apply_symm_apply] using D.gradient_spatial l e hl
  refine ⟨A,B [],D,?_,fun l hl => hGrad.eq_of_base X.projectedPressure_derivatives hG₀' l hl hl⟩
  rw [hRaw]
  exact hJ

set_option maxHeartbeats 14000000 in
/-- Construct the actual pressure jets from the identified finite acoustic
field using only closed-slab derivatives of the sound speed. The output
uses the original density and retains the finite projected gradient. -/
theorem FiniteAcousticSlabSolution.exists_original_pressureSpatialData_on_closedSlab
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c γ f' : SpaceTime → ℝ} {v u F J₀ : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J₀)
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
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
    ∀ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)),
    IsMassSource (timeMeasure T) ρ J Y.source →
    ∃ (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m cMax⁻¹ ρ hρ A Y.source H),
      (∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (D.raw []) t) ∧
      ∀ l, l.length ≤ m → (slabSpatialSlices T).symm (D.gradient l) =
        acousticVectorL2.compLpL 2 (timeMeasure T) ((X.external+X.feedback) l) := by
  exact FiniteAcousticSlabSolution.exists_original_pressureSpatialData_on_closedSlab_aux basis hT hR (by omega) hMin hMax X Y hContinuous
    hc hv hLower hUpper G hG hG₀ hSame hE (Or.inl hm)

set_option maxHeartbeats 14000000 in
/-- Construct the actual pressure jets from the identified finite acoustic
field using only closed-slab derivatives of the sound speed. The output
uses the original density and retains the finite projected gradient. -/
theorem FiniteAcousticSlabSolution.exists_original_fixedPressureSpatialData_on_closedSlab
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c γ f' : SpaceTime → ℝ} {v u F J₀ : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J₀)
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hSame : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(X.spatialTrace [] t x).fst,(X.spatialTrace [] t x).snd))
    (hE : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (E [] t x).snd = weightedPressureBase a R v u F γ (t,x)) :
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let J (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    ∀ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)),
    IsMassSource (timeMeasure T) ρ J Y.source →
    ∃ (A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (H : spaceFirstL2 T) (D : AcousticFinitePressureSpatialData T m cMax⁻¹ ρ hρ A Y.source H),
      (∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (D.raw []) t) ∧
      ∀ l, l.length ≤ m → (slabSpatialSlices T).symm (D.gradient l) =
        acousticVectorL2.compLpL 2 (timeMeasure T) ((X.external+X.feedback) l) := by
  exact FiniteAcousticSlabSolution.exists_original_pressureSpatialData_on_closedSlab_aux basis hT hR hm hMin hMax X Y hContinuous
    hc hv hLower hUpper G (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) hG₀ hSame hE (Or.inr hG)

end ChaplyginBlowup.Acoustic
