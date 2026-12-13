import ChaplyginBlowup.AcousticFinitePressureOrderedSource
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! The current acoustic pressure and its predecessor construction use
one original pressure potential and one raw source. Their retained weak
derivatives agree, even when their coefficient packages use different
extensions. The current density remainder can therefore use only the
predecessor fields. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev

variable {T κ₁ κ₂ : ℝ} {n m : ℕ}
    {ρ₁ ρ₂ : ℝ → Space → ℝ}
    {hρ₁ : ∀ t, MemLp (ρ₁ t) ∞ (volume : Measure Space)}
    {hρ₂ : ∀ t, MemLp (ρ₂ t) ∞ (volume : Measure Space)}
    {A₁ : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ₁ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {A₂ : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ₂ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F₁ F₂ : spaceFirstL2 T}
    (Y : AcousticFinitePressureSpatialData T n κ₁ ρ₁ hρ₁ A₁ S F₁)
    (Z : AcousticFinitePressureSpatialData T m κ₂ ρ₂ hρ₂ A₂ S F₂)

/-- Weak derivative uniqueness identifies the same original pressure
at every order present in both constructions. -/
theorem AcousticFinitePressureSpatialData.gradient_eq_of_same_potential
    (l : List Space) (hn : l.length ≤ n) (hm : l.length ≤ m) :
    Y.gradient l = Z.gradient l := by
  apply Y.gradient_spatial.eq_of_base Z.gradient_spatial _ l hn hm
  apply (slabSpatialSlices T).symm.injective
  apply Lp.ext
  filter_upwards [Y.gradient_represents [],Z.gradient_represents []] with t hy hz
  apply Lp.ext
  filter_upwards [hy,hz] with x hxy hxz
  rw [Y.potential_base] at hxy
  rw [Z.potential_base] at hxz
  exact hxy.trans hxz.symm


/-- The two finite constructions have the same original raw forcing. -/
theorem AcousticFinitePressureSpatialData.raw_eq_of_same_source
    {H : SpaceTime → Space}
    (hY : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (Y.raw []) t x = H (t,x))
    (hZ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (Z.raw []) t x = H (t,x))
    (l : List Space) (hn : l.length ≤ n) (hm : l.length ≤ m) :
    Y.raw l = Z.raw l := by
  apply Y.raw_spatial.eq_of_base Z.raw_spatial _ l hn hm
  apply (slabSpatialSlices T).symm.injective
  apply Lp.ext
  filter_upwards [hY,hZ] with t hy hz
  apply Lp.ext
  filter_upwards [hy,hz] with x hxy hxz
  exact hxy.trans hxz.symm

/-- Any retained predecessor Sobolev pressure bound transfers exactly,
even if the two coefficient packages use different extensions or bounds. -/
theorem AcousticFinitePressureSpatialData.gradient_sobolevNorm_eq_of_same_potential
    (k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m) :
    labelTimeSobolevNorm Y.gradient k = labelTimeSobolevNorm Z.gradient k := by
  unfold labelTimeSobolevNorm
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg ((k.choose j:ℝ) * ·)
  apply Finset.sum_congr rfl
  intro i _
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hl : ((List.ofFn i).map axis).length = j := by simp only [List.length_map,List.length_ofFn]
  rw [Y.gradient_eq_of_same_potential Z _ (hl.symm ▸ hjk.trans hkn) (hl.symm ▸ hjk.trans hkm)]

/-- The order of the second pressure construction may stop at the
predecessor: every commutator summand differentiates the coefficient. -/
theorem AcousticFinitePressureSpatialData.commutator_eq_of_predecessor
    (hRaw : Y.raw [] = Z.raw [])
    (B : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
    (l : List Space) (hn : l.length ≤ n) (hm : l.length ≤ m+1) :
    spatialWeakCommutator B (fun j => Y.raw j-Y.gradient j) l =
      spatialWeakCommutator B (fun j => Z.raw j-Z.gradient j) l := by
  apply spatialWeakCommutator_congr
  intro j hj
  rw [Y.raw_spatial.eq_of_base Z.raw_spatial hRaw j (by omega) (by omega),
    Y.gradient_eq_of_same_potential Z j (by omega) (by omega)]

/-- In the original differentiated mass equation the density remainder
can be formed entirely from the predecessor pressure data. The leading
raw source and the current pressure potential remain those of `Y`. -/
theorem AcousticFinitePressureSpatialData.orderedMassSource_of_predecessor
    (hRaw : Y.raw [] = Z.raw [])
    (hPos : ∀ᵐ z ∂labelSlabMeasure T, ρ₁ z.1 z.2 ≠ 0)
    (l : List Space) (hn : l.length ≤ n) (hm : l.length ≤ m+1) :
    let C (z : SpaceTime) := densityOperator (fun x => (ρ₁ z.1 x)⁻¹) z.2
    ∀ (hC : MemLp C ∞ (labelSlabMeasure T)),
    let B := piolaSlabMultiplierTo n A₁
    let E := spatialWeakCommutator B (fun j => Z.raw j-Z.gradient j) l
    let L := (slabSpatialSlices T).symm
    let J := (spaceFirstSlabEquiv T).symm (Y.raw l+spaceFirstSlabMultiplier hC E)
    IsMassSource (timeMeasure T) ρ₁ (J : SpaceTime → Space) (Y.potential l) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J (t,x) = L (Y.raw l) t x+(ρ₁ t x)⁻¹ • L E t x := by
  intro C hC B E L J
  have hEq := Y.commutator_eq_of_predecessor Z hRaw B l hn hm
  dsimp only [B] at hEq
  simpa only [hEq] using Y.orderedMassSource hPos l hn hC

end ChaplyginBlowup.Acoustic
