import ChaplyginBlowup.NormalisedSlabCoefficient
import ChaplyginBlowup.PhysicalMassProjection
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Returning the ordinary-source momentum balance to the physical mass space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1400000 in
/-- The algebraic velocity and pressure equation in labels is the same
equation in the mass Hilbert space. -/
theorem physicalMomentum_of_normalised_balance {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {A : SpaceTime → Space →L[ℝ] Space} {J : SlabEndomorphism T}
    (hA : MemLp A ∞ (slabMassMeasure T ρ)) (hJ : ActsAsSlabCoefficient J (A ∘ flowLift X))
    {d u π G : MassSlabL2 T ρ} (hEq : L d + J (L u) + L π = L G) :
    ∀ᵐ y ∂slabMassMeasure T ρ, d y + A y (u y) + π y = G y := by
  let μ := slabMassMeasure T ρ
  let B := operatorFieldOnL2 μ (hA.toLp A)
  have hIntertwine := normalisedSlab_coefficient_apply hpres hwm hwp L hL hA hJ u
  have hm : d + B u + π = G := by
    apply L.injective
    rw [map_add,map_add]
    change L d + L (operatorFieldOnL2 μ (hA.toLp A) u) + L π = L G
    exact (congrArg (fun x : TimeL2 T SpatialL2 => L d + x + L π) hIntertwine).trans hEq
  have ha : ∀ᵐ y ∂μ, B u y = A y (u y) := by
    filter_upwards [operatorFieldOnL2_ae μ (hA.toLp A) u,hA.coeFn_toLp] with y hy hAy
    exact hy.trans (congrArg (fun C : Space →L[ℝ] Space => C (u y)) hAy)
  filter_upwards [Lp.coeFn_add (d + B u) π, Lp.coeFn_add d (B u), ha] with y h₁ h₂ h₃
  change (d + B u + π) y = (d + B u) y + π y at h₁
  change (d + B u) y = d y + B u y at h₂
  rw [hm,h₂,h₃] at h₁
  exact h₁.symm

set_option maxHeartbeats 1800000 in
/-- Restoring the full continuity residual in weak material differentiation
gives the original ordinary-source momentum equation. -/
theorem weakMomentum_of_halfResidual_balance {T : ℝ} {ρ γ : SpaceTime → ℝ}
    {v : SpaceTime → Space} {A : SpaceTime → Space →L[ℝ] Space}
    {d u π G : MassSlabL2 T ρ}
    (hEq : ∀ᵐ y ∂slabMassMeasure T ρ, d y + A y (u y) + π y = G y)
    (hγ : MemLp (fun y => γ y / 2) ∞ (slabMassMeasure T ρ))
    (ψ : 𝓓(slabInterior T, Space))
    (hψ : MemLp (ψ : SpaceTime → Space) 2 (slabMassMeasure T ρ))
    (hψd : MemLp (fun y => materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y)
      2 (slabMassMeasure T ρ))
    (hWeak : (∫ y, ⟪u y,materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y⟫
      ∂slabMassMeasure T ρ) + (∫ y, ⟪d y,ψ y⟫ ∂slabMassMeasure T ρ) = 0) :
    (∫ y, ⟪u y,materialDerivative v (ψ : SpaceTime → Space) y + γ y • ψ y⟫ ∂slabMassMeasure T ρ) =
      ∫ y, ⟪(A y + (γ y / 2) • 1) (u y) + π y - G y,ψ y⟫ ∂slabMassMeasure T ρ := by
  let μ := slabMassMeasure T ρ
  let z (y : SpaceTime) := (γ y / 2) • u y
  let f (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
  let : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  have hu : MemLp (u : SpaceTime → Space) 2 μ := Lp.memLp u
  have hγ' : MemLp (fun y => γ y / 2) ∞ μ := hγ
  have hz : MemLp z 2 μ := by
    change MemLp ((fun y => γ y / 2) • (u : SpaceTime → Space)) 2 μ
    exact hu.smul (r := 2) hγ'
  have hFirst := integrable_inner_of_memLp (Lp.memLp u) hψd
  have hZ := integrable_inner_of_memLp hz hψ
  have hD := integrable_inner_of_memLp (Lp.memLp d) hψ
  have hDy : (fun y => ⟪u y,materialDerivative v (ψ : SpaceTime → Space) y + γ y • ψ y⟫)
      = fun y => ⟪u y,f y⟫ + ⟪z y,ψ y⟫ := by
    funext y
    simp only [f,z,inner_add_right,real_inner_smul_right,real_inner_smul_left]
    ring
  have hFy :
      (fun y => ⟪(A y + (γ y / 2) • 1) (u y) + π y - G y,ψ y⟫)
      =ᵐ[μ] fun y => ⟪z y,ψ y⟫ - ⟪d y,ψ y⟫ := by
    filter_upwards [hEq] with y hy
    rw [← hy]
    simp only [z,add_apply,smul_apply,one_apply_eq_self,inner_add_left,inner_sub_left]
    ring
  rw [hDy, integral_add hFirst hZ, integral_congr_ae hFy, integral_sub hZ hD]
  linarith only [hWeak]

end ChaplyginBlowup.Acoustic
