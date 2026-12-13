import ChaplyginBlowup.LagrangianChangeOfVariables
import ChaplyginBlowup.L2DensityScale
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The time trace of the velocity remainder carries the weight √w₀, whereas the displacement carries the weight w₀. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

/-- Pulling back a smooth velocity remainder with the square-root mass
turns `D + γ / 2` into its ordinary Lagrangian time derivative. -/
theorem sqrtMassVelocity_hasDerivAt_of_contDiffTwo {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    {r : SpaceTime → Space} (hr : ContDiffOn ℝ 1 r U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) (hw : 0 < lagrangianMass X ρ (t, a)) :
    let y := flowLift X (t, a)
    HasDerivAt (fun s => Real.sqrt (lagrangianMass X ρ (s, a)) • r (flowLift X (s, a)))
      (Real.sqrt (lagrangianMass X ρ (t, a)) • (materialDerivative v r y + (γ y / 2) • r y)) t := by
  intro y
  let w := lagrangianMass X ρ (t, a)
  have hd := (lagrangianMass_hasDerivAt_of_contDiffTwo hO hU hX hv hρ hmap hflow hMass ht).sqrt hw.ne'
  have hX' := (hX.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hR' := (hr.contDiffAt (hU.mem_nhds (hmap ht))).differentiableAt (by norm_num)
  have hr' := hasDerivAt_timeSlice (z := (t,a))
    (hR'.comp (t,a) (flowLift_hasFDerivAt hX').differentiableAt)
  rw [directional_flowLift_time hX' hR' (hflow ht)] at hr'
  have hweight : γ y * w / (2 * Real.sqrt w) = (γ y / 2) * Real.sqrt w := by
    have hpos : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
    apply (div_eq_iff (mul_ne_zero two_ne_zero hpos.ne')).2
    calc
      γ y * w = γ y * Real.sqrt w ^ 2 := by rw [Real.sq_sqrt hw.le]
      _ = _ := by ring
  have hd' : HasDerivAt (fun s => Real.sqrt (lagrangianMass X ρ (s, a)))
      ((γ y / 2) * Real.sqrt w) t := by
    rw [← hweight]
    exact hd
  have h := hd'.smul hr'
  change HasDerivAt _ (Real.sqrt w • (materialDerivative v r y + (γ y / 2) • r y)) t
  rw [smul_add, smul_smul, mul_comm (Real.sqrt w) (γ y / 2)]
  exact h

theorem sqrtMassVelocity_hasDerivAt {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    {r : SpaceTime → Space} (hr : ContDiffOn ℝ ∞ r U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) (hw : 0 < lagrangianMass X ρ (t, a)) :
    let y := flowLift X (t, a)
    HasDerivAt (fun s => Real.sqrt (lagrangianMass X ρ (s, a)) • r (flowLift X (s, a)))
      (Real.sqrt (lagrangianMass X ρ (t, a)) • (materialDerivative v r y + (γ y / 2) • r y)) t :=
  sqrtMassVelocity_hasDerivAt_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) (hρ.of_le (by simp)) hmap hflow hMass (hr.of_le (by simp)) ht hw

/-- The normalised velocity pullback has exactly the Eulerian mass energy. -/
theorem sqrtMassVelocity_energy {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {r : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) :
    MemLp (fun z => Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z)) 2 (slabVolume T) ∧
      (∫ z, ‖Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z)‖ ^ 2 ∂slabVolume T) =
        ∫ y, ‖r y‖ ^ 2 ∂slabMassMeasure T ρ := by
  have hPull : MemLp (r ∘ flowLift X) 2 (slabMassMeasure T (lagrangianMass X ρ)) :=
    hr.comp_measurePreserving hpres
  have h := memLp_sqrt_density_energy hwm hwp hPull
  have hi : Integrable (fun y => ‖r y‖ ^ 2) (slabMassMeasure T ρ) :=
    (memLp_two_iff_integrable_sq_norm hr.1).mp hr
  have hm : AEStronglyMeasurable (fun y => ‖r y‖ ^ 2)
      (Measure.map (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))) :=
    hpres.map_eq.symm ▸ hi.aestronglyMeasurable
  have he := MeasureTheory.integral_map hpres.measurable.aemeasurable hm
  rw [hpres.map_eq] at he
  exact ⟨h.1, h.2.trans he.symm⟩

end ChaplyginBlowup.Acoustic
