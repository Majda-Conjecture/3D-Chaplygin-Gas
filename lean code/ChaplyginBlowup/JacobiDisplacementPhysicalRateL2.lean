import ChaplyginBlowup.CorrectedMaterialMatrixTame
import ChaplyginBlowup.AcousticPressureCommutatorIdentity
import ChaplyginBlowup.JacobiEulerianMaterialDerivative
import ChaplyginBlowup.MassProjectionSoundSlab
import ChaplyginBlowup.JacobiRadialForcing

/-! Physical material rate before taking the velocity time trace. The
representatives of u and ξ need only be square integrable in time. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

set_option maxHeartbeats 1800000 in
theorem OrdinaryJacobiSolution.exists_physicalRate_L2_from_velocity_displacement
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ m, b ≤ m →
    ∀ {X v : SpaceTime → Space} {β : SpaceTime → ℝ} (c : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    ∀ {g : MassSlabL2 T ρ} (sol : OrdinaryJacobiSolution X v ρ β g),
    (∀ᵐ y ∂slabVolume T, P⁻¹ ≤ ρ y) →
    MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ) → MemLp γ ⊤ (slabMassMeasure T ρ) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (V Z : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m V → HasSpatialWeakDerivativesTo m Z →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = sol.velocity (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Z []) t x = sol.kinematics.ξ (t,x)) →
    ∃ R : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m R ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (R []) t x =
        sol.kinematics.Dξ (t,x)-γ (t,x) • sol.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm R b ≤ (2:ℝ)^b*(labelTimeSobolevNorm V b+P^d*labelTimeSobolevNorm Z b) ∧
      labelTimeSobolevNorm R m ≤ (2:ℝ)^m*(labelTimeSobolevNorm V m+
        (P^d*(correctedMatrixOrder m)^2)*(labelTimeSobolevNorm Z m+B m*labelTimeSobolevNorm Z b)) := by
  obtain ⟨d,hProd⟩ := exists_correctedMaterial_matrix_tame_bound b a₀ hb
  refine ⟨d,?_⟩
  intro T P hP m hbm X v β c I ρ γ g sol hρ hv hγ U G E hU hG hUr hGr hvS hcS hγS B hBase V Z hV hZ hV₀ hZ₀
  let Q : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  let A (y : SpaceTime) := velocityJacobian v y-γ y • (1:Space →L[ℝ] Space)
  have hM : MemLp A ⊤ (slabMassMeasure T ρ) := hv.sub (Q.comp_memLp' hγ)
  have hLower := slabVolume_le_massMeasure (inv_pos.mpr (zero_lt_two.trans_le hP)) hρ
  have hf := (Measure.absolutelyContinuous_of_le_smul hLower).ae_le sol.kinematics.velocity_ae
  rw [slabVolume_eq_prod] at hLower hf
  have hA : MemLp A ⊤ (labelSlabMeasure T) := (hM.smul_measure ENNReal.ofReal_ne_top).mono_measure hLower
  let e := slabSpatialSlices T
  let v₀ := e.symm (V [])
  let x₀ := e.symm (Z [])
  let Y := e.symm (spaceFirstSlabMultiplier hA (Z []))
  have hy := spaceFirstSlabMultiplier_slices_ae hA (Z [])
  have hX : HasSlabSobolevBounds b m x₀ (labelTimeSobolevNorm Z b) (labelTimeSobolevNorm Z m) :=
    ⟨Z,(e.apply_symm_apply _).symm,hZ,le_rfl,le_rfl⟩
  have hVel : HasSlabSobolevBounds b m v₀ (labelTimeSobolevNorm V b) (labelTimeSobolevNorm V m) :=
    ⟨V,(e.apply_symm_apply _).symm,hV,le_rfl,le_rfl⟩
  have hY := hProd (a := 0) (R := 1) hP (by norm_num) le_rfl m hbm v c γ U G E hU hG hUr hGr hvS hcS hγS
    hBase .massResidual x₀ Y hX hy
  obtain ⟨R,hR₀,hR,hlo,hhi⟩ := hVel.add hY
  refine ⟨R,hR,?_,hlo,hhi⟩
  change R [] = e (v₀+Y) at hR₀
  rw [hR₀,e.symm_apply_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod hf,hV₀,hZ₀,hy,Lp.coeFn_add v₀ Y] with t ht hu hx hy' ha
  change (v₀+Y) t = v₀ t+Y t at ha
  rw [ha]
  filter_upwards [ht,hu,hx,hy',Lp.coeFn_add (v₀ t) (Y t)] with x hkin huv hξ hcoef hadd
  change (v₀ t+Y t) x = v₀ t x+Y t x at hadd
  change v₀ t x = _ at huv
  change x₀ t x = _ at hξ
  change Y t x = A (t,x) (x₀ t x) at hcoef
  rw [hadd,hcoef,huv,hξ,hkin]
  simp only [A,sub_apply,smul_apply,one_apply_eq_self]
  abel

end ChaplyginBlowup.Acoustic
