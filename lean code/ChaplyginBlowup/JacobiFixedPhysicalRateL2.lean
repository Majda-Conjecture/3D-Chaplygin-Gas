import ChaplyginBlowup.PiolaFixedSlabProduct
import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.CorrectedMaterialSobolevSum
import ChaplyginBlowup.JacobiRadialForcing

/-! Recover the material rate Dξ from the same velocity and displacement
through the fixed base orders. The rate stored in the energy graph is
(D+γ)ξ, so the actual coefficient in the product is Dv−γI. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 8000000 in
theorem OrdinaryJacobiSolution.exists_fixed_physicalRate_L2
    {T B c : ℝ} {m N : ℕ} (hN : 4 ≤ N) (hm : m+2 ≤ N)
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (sol : OrdinaryJacobiSolution X v ρ β G)
    (hc : 0 < c) (hρ : ∀ᵐ z ∂slabVolume T, c ≤ ρ z)
    (A : List Space → SpaceTime → Space →L[ℝ] Space) (hA : FinitePiolaSpatialCoefficients T N A)
    (hB : 0 ≤ B)
    (hCap : ∀ I : List (Fin 3), I.length ≤ m → ∀ᵐ z ∂labelSlabMeasure T, ‖A (I.map axis) z‖ ≤ B) :
    let γ := relativeMassResidual ρ v
    let S := slabSpatialSlices T
    let τ := timeMeasure T
    (∀ z ∈ (slabInterior T : Set SpaceTime),
      A [] z = velocityJacobian v z-γ z • (1 : Space →L[ℝ] Space)) →
    ∀ (V Z : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m V →
    HasSpatialWeakDerivativesTo m Z →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (V []) t x = sol.velocity (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (Z []) t x = sol.kinematics.ξ (t,x)) →
    ∃ R : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m R ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (R []) t x =
        sol.kinematics.Dξ (t,x)-γ (t,x) • sol.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm R m ≤ (2:ℝ)^m*(labelTimeSobolevNorm V m+
        (2:ℝ)^m*(1+(2:ℝ)^m)*B*labelTimeSobolevNorm Z m) := by
  intro γ S τ hEq V Z hV hZ hV₀ hZ₀
  let W := piolaOrderedProduct A Z
  obtain ⟨hW,hW₀,hWbound⟩ := hA.fixedSlabProduct hN hm hB hCap Z hZ
  let Y := S.symm (W [])
  let u := S.symm (V [])
  let F := labelTimeSobolevNorm V m
  let H := (2:ℝ)^m*(1+(2:ℝ)^m)*B*labelTimeSobolevNorm Z m
  have hu : HasSlabSobolevBounds m m u F F := ⟨V,(S.apply_symm_apply _).symm,hV,le_rfl,le_rfl⟩
  have hY : HasSlabSobolevBounds m m Y H H := ⟨W,(S.apply_symm_apply _).symm,hW,hWbound,hWbound⟩
  obtain ⟨R,hRbase,hR,_,hRnorm⟩ := hu.add hY
  refine ⟨R,hR,?_,hRnorm⟩
  have hLower := slabVolume_le_massMeasure hc hρ
  have hf := (Measure.absolutelyContinuous_of_le_smul hLower).ae_le sol.kinematics.velocity_ae
  rw [slabVolume_eq_prod] at hf
  rw [hRbase,S.symm_apply_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod hf,hV₀,hZ₀,hW₀,Lp.coeFn_add u Y,ae_timeInterior T]
    with t hVel hu hξ hY hAdd ht
  change (u+Y) t = u t+Y t at hAdd
  rw [hAdd]
  filter_upwards [hVel,hu,hξ,hY,Lp.coeFn_add (u t) (Y t)] with x hkin hU hx hy ha
  change (u t+Y t) x = u t x+Y t x at ha
  change u t x = _ at hU
  change Y t x = A [] (t,x) (S.symm (Z []) t x) at hy
  rw [ha,hy,hU,hx,hEq (t,x) ⟨ht,mem_univ x⟩,hkin]
  simp only [sub_apply,smul_apply,one_apply_eq_self]
  abel

end ChaplyginBlowup.Acoustic
