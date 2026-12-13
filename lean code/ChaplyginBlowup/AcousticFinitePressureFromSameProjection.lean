import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticPressureOrderedSource
import ChaplyginBlowup.MassProjectionSoundSlab
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! At the preceding order the pressure in the acoustic equation is the gradient
part of the projection in (3.69). The weak density equation identifies that
projection on the very same time slices as the acoustic pressure. -/

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 5300000 in
/-- Identify the actual pressure with the mass projection of its own raw source. -/
theorem AcousticFinitePressureSpatialData.base_mass_projection {T κ : ℝ} {n : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {D : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ D S F)
    {k K : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hrange : ∀ᵐ t ∂timeMeasure T, Continuous (ρ t) ∧ ∀ x, ρ t x ∈ Icc k K) :
    IsPhysicalSlabProjection (fun z => ρ z.1 z.2) true
      ((slabSpatialSlices T).symm (Y.raw [])) ((slabSpatialSlices T).symm (Y.gradient [])) := by
  let L := (slabSpatialSlices T).symm
  let W := gradientSpace (volume : Measure Space)
  let M (t : ℝ) := spatialCoefficientL2 (densityOperator_memLp (hρ t))
  have heq : ∀ᵐ t ∂timeMeasure T, W.starProjection (M t (L (Y.gradient []) t)) =
      W.starProjection (L (spaceFirstSlabMultiplier (D [] (Nat.zero_le n)) (Y.raw [])) t) := by
    simpa only [piolaSlabMultiplierTo,List.length_nil,dif_pos (Nat.zero_le n),
      spatialWeakCommutator_nil,add_zero] using (Y.density_equation [] (Nat.zero_le n)).2
  have hact : ∀ᵐ t ∂timeMeasure T, L (spaceFirstSlabMultiplier (D [] (Nat.zero_le n)) (Y.raw [])) t =
      M t (L (Y.raw []) t) := by
    filter_upwards [spaceFirstSlabMultiplier_slices_ae (D [] (Nat.zero_le n)) (Y.raw [])] with t ht
    apply Lp.ext
    filter_upwards [ht,spatialCoefficientL2_ae (densityOperator_memLp (hρ t)) (L (Y.raw []) t)]
      with x hx hy
    exact hx.trans hy.symm
  filter_upwards [hrange,heq,hact,Y.gradient_represents [],(Y.sobolev [] (Nat.zero_le n)).slices]
    with t ht hEq hAct hRep hGrad
  obtain ⟨g,hg,_⟩ := hGrad
  have hg' : L (Y.gradient []) t = g.val := by
    apply Lp.ext
    filter_upwards [hRep,hg] with x hx hy
    exact hx.trans hy
  rw [hAct,hg'] at hEq
  have hSol := solvesMassEquation_of_densityProjectedEquation (hρ t) (g := g) (H := L (Y.raw []) t) hEq
  obtain ⟨J,_,hJ,hProj⟩ := exists_massProjection_fixedComparison ht.1 hk hK
    (fun x => (ht.2 x).1) (fun x => (ht.2 x).2)
  refine ⟨J,hJ,?_⟩
  change J (L (Y.gradient []) t) = projection (massMeasure (ρ t)) (J (L (Y.raw []) t))
  rw [hg']
  apply hProj _ _ g.property
  intro φ
  let H := L (Y.raw []) t
  calc
    (∫ x, ρ t x*⟪g.val x-H x,_root_.gradient φ x⟫) =
        ∫ x, -(ρ t x*⟪H x-g.val x,_root_.gradient φ x⟫) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ρ t x * ⟪g.val x-H x,_root_.gradient φ x⟫ =
          -(ρ t x * ⟪H x-g.val x,_root_.gradient φ x⟫)
        simp only [inner_sub_left]
        ring
    _ = 0 := by rw [integral_neg,hSol.2 φ,neg_zero]

set_option maxHeartbeats 6000000 in
/-- Apply the fixed-order estimate to the pressure already used to construct
the regular Jacobi source. The term with high background multiplies only the
fixed-order raw forcing. -/
theorem exists_finitePressure_gradient_from_raw_cubic (b a₀ : ℕ) (hb : 2 ≤ b) :
    ∃ a : ℕ, ∀ {T P κ : ℝ}, 0 < T → 2 ≤ P → ∀ n : ℕ, b ≤ n →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂volume, U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {D : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ D S F),
    ρ =ᵐ[timeMeasure T] (fun t x => (c (t,x))⁻¹) →
    labelTimeSobolevNorm Y.gradient b ≤ P^a*labelTimeSobolevNorm Y.raw b ∧
    labelTimeSobolevNorm Y.gradient n ≤ P^(a*(n+1))*Real.exp (11*((n:ℝ)+1)^3*Real.log ((n:ℝ)+2))*
      (labelTimeSobolevNorm Y.raw n+B n*labelTimeSobolevNorm Y.raw b) := by
  obtain ⟨a,hEstimate⟩ := exists_massProjection_slab_of_sound_background b a₀ hb
  refine ⟨a,?_⟩
  intro T P κ hT hP n hbn c γ v I hRange U G E hU hG hU₀ hG₀ hv hc hγ B hBudget ρ hρ D S F Y hρeq
  have hPpos := zero_lt_two.trans_le hP
  have hρrange : ∀ᵐ t ∂timeMeasure T, Continuous (ρ t) ∧ ∀ x, ρ t x ∈ Icc P⁻¹ P := by
    filter_upwards [ae_timeInterior T,hρeq] with t ht he
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hpos (x : Space) : 0 < c (t,x) := (inv_pos.mpr hPpos).trans_le (hRange t₀ x).1
    rw [he]
    refine ⟨(hc t₀).continuous.inv₀ (fun x => (hpos x).ne'),?_⟩
    intro x
    exact ⟨(inv_le_inv₀ hPpos (hpos x)).mpr (hRange t₀ x).2,
      by simpa only [inv_inv] using
        (inv_le_inv₀ (hpos x) (inv_pos.mpr hPpos)).mpr (hRange t₀ x).1⟩
  have hProj := Y.base_mass_projection (inv_pos.mpr hPpos) hPpos.le hρrange
  have hActual : IsPhysicalSlabProjection (fun z => (c z)⁻¹) true
      ((slabSpatialSlices T).symm (Y.raw [])) ((slabSpatialSlices T).symm (Y.gradient [])) := by
    let C (t : ℝ) (r : Space → ℝ) : Prop :=
      let μ := massMeasure r
      ∃ J : SpatialL2 →L[ℝ] Fields μ, (∀ v : SpatialL2, (J v : Space → Space) =ᵐ[μ] v) ∧
        J ((slabSpatialSlices T).symm (Y.gradient []) t) =
          projection μ (J ((slabSpatialSlices T).symm (Y.raw []) t))
    filter_upwards [hProj,hρeq] with t ht he
    change C t (ρ t) at ht
    change C t (fun x => (c (t,x))⁻¹)
    exact (congrArg (C t) he).mp ht
  obtain ⟨V,hV₀,hV,hLo,hHi⟩ := hEstimate hT hP n hbn c γ v hRange U G E hU hG
    hU₀ hG₀ hv hc hγ hBudget Y.raw Y.raw_spatial _ true hActual
  have hBase : V [] = Y.gradient [] := hV₀.trans ((slabSpatialSlices T).apply_symm_apply _)
  have hNorm (k : ℕ) (hk : k ≤ n) : labelTimeSobolevNorm V k = labelTimeSobolevNorm Y.gradient k := by
    unfold labelTimeSobolevNorm
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro j hj
    apply congrArg ((k.choose j:ℝ) * ·)
    apply sum_congr rfl
    intro i _
    have hl : ((List.ofFn i).map axis).length ≤ n := by
      simpa only [List.length_map,List.length_ofFn] using (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
    rw [hV.eq_of_base Y.gradient_spatial hBase _ hl hl]
  constructor
  · exact (le_of_eq (hNorm b hbn).symm).trans hLo
  · exact (le_of_eq (hNorm n le_rfl).symm).trans hHi

end ChaplyginBlowup.Acoustic
