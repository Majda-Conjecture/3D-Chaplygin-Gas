import ChaplyginBlowup.LagrangianFlow
import ChaplyginBlowup.LagrangianMassWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Time derivatives of the Lagrangian mass weight and displacement in the presence of a residual in the continuity equation. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval Matrix

namespace ChaplyginBlowup.Acoustic

/-- The relative residual of the background continuity equation. -/
def relativeMassResidual (ρ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  (materialDerivative v ρ z + ρ z * spatialDivergence v z) / ρ z

theorem materialDerivative_eq_of_relativeMassResidual {ρ : SpaceTime → ℝ}
    {v : SpaceTime → Space} {z : SpaceTime} (hρ : ρ z ≠ 0) :
    materialDerivative v ρ z =
      (relativeMassResidual ρ v z - spatialDivergence v z) * ρ z := by
  rw [sub_mul, relativeMassResidual, div_mul_cancel₀ _ hρ]
  ring

theorem relativeMassResidual_contDiffOn {U : Set SpaceTime} (hU : IsOpen U)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hv : ContDiffOn ℝ ∞ v U) (hρne : ∀ z ∈ U, ρ z ≠ 0) :
    ContDiffOn ℝ ∞ (relativeMassResidual ρ v) U :=
  ((materialDerivative_contDiffOn hU hv hρ).add
    (hρ.mul (spatialDivergence_contDiffOn hU hv))).div hρ hρne

theorem relativeMassResidual_contDiffOn_one_of_two {U : Set SpaceTime} (hU : IsOpen U)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hρ : ContDiffOn ℝ 2 ρ U)
    (hv : ContDiffOn ℝ 2 v U) (hρne : ∀ z ∈ U, ρ z ≠ 0) :
    ContDiffOn ℝ 1 (relativeMassResidual ρ v) U :=
  ((materialDerivative_contDiffOn_one_of_two hU (hv.of_le (by norm_num)) hρ).add
    ((hρ.of_le (by norm_num)).mul (spatialDivergence_contDiffOn_one_of_two hU hv))).div
      (hρ.of_le (by norm_num)) hρne

/-- The density pulled back by the flow, multiplied by its spatial determinant. -/
def lagrangianMass (X : SpaceTime → Space) (ρ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  ρ (flowLift X z) * (Piola.jacobian (fun b => X (z.1, b)) z.2).det

/-- The actual mass along the flow obeys the same scalar ODE on a
finite-time-regular background. -/
theorem lagrangianMass_hasDerivAt_of_contDiffTwo {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z-spatialDivergence v z)*ρ z) U)
    {t : ℝ} {a : Space} (ht : (t,a) ∈ O) :
    HasDerivAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) t := by
  have hXd := (hX.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hρd := (hρ.contDiffAt (hU.mem_nhds (hmap ht))).differentiableAt (by norm_num)
  have h := hasDerivAt_timeSlice (z := (t,a))
    (hρd.comp (t,a) (flowLift_hasFDerivAt hXd).differentiableAt)
  rw [directional_flowLift_time hXd hρd (hflow ht),hMass (hmap ht)] at h
  have hDet := flowDeterminant_hasDerivAt_of_contDiffTwo hO hU hX hv hmap hflow ht
  have hProd := h.mul hDet
  convert hProd using 1 <;> try rfl
  simp only [lagrangianMass,Function.comp_apply]
  ring

section Slab

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
  {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
  (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
  (hρ : ContDiffOn ℝ ∞ ρ U) (hmap : MapsTo (flowLift X) O U)
  (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)

include hO hU hX hmap hflow in
theorem hasDerivAt_flowLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => f (flowLift X (s, a))) (materialDerivative v f (flowLift X (t, a))) t := by
  have hXd := (hX.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp)
  have hfd := (hf.contDiffAt (hU.mem_nhds (hmap ht))).differentiableAt (by simp)
  have h := hasDerivAt_timeSlice (z := (t, a))
    (hfd.comp (t, a) (flowLift_hasFDerivAt hXd).differentiableAt)
  rwa [directional_flowLift_time hXd hfd (hflow ht)] at h

include hO hU hX hv hρ hmap hflow in
theorem lagrangianMass_hasDerivAt {γ : SpaceTime → ℝ}
    (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z) * ρ z) U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => lagrangianMass X ρ (s, a))
      (γ (flowLift X (t, a)) * lagrangianMass X ρ (t, a)) t := by
  exact lagrangianMass_hasDerivAt_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) (hρ.of_le (by simp)) hmap hflow hMass ht

include hO hU hX hv hρ hmap hflow in
/-- The time derivative of the mass-scaled displacement is the mass-scaled pullback
of `(D + γ) ξ`. -/
theorem lagrangianDisplacement_hasDerivAt {γ : SpaceTime → ℝ}
    (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z) * ρ z) U)
    {ξ : SpaceTime → Space} (hξ : ContDiffOn ℝ ∞ ξ U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => lagrangianMass X ρ (s, a) • ξ (flowLift X (s, a)))
      (lagrangianMass X ρ (t, a) •
        (materialDerivative v ξ (flowLift X (t, a)) + γ (flowLift X (t, a)) • ξ (flowLift X (t, a)))) t := by
  have h := (lagrangianMass_hasDerivAt hO hU hX hv hρ hmap hflow hMass ht).smul
    (hasDerivAt_flowLift hO hU hX hmap hflow hξ ht)
  let z := flowLift X (t, a)
  let w := lagrangianMass X ρ (t, a)
  change HasDerivAt _ (w • (materialDerivative v ξ z + γ z • ξ z)) t
  rw [smul_add, smul_smul, mul_comm w (γ z)]
  exact h

end Slab

private theorem eq_mul_exp_accumulated {T : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hsub : Icc 0 T ⊆ I) {w γ : ℝ → ℝ} (hγ : ContinuousOn γ I)
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (γ t * w t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = w 0 * Real.exp (accumulatedMassResidual γ t) := by
  let e (s : ℝ) := Real.exp (-(accumulatedMassResidual γ s))
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt e (-γ s * e s) s := by
    have hi : IntervalIntegrable γ volume 0 s :=
      (hγ.mono ((Icc_subset_Icc le_rfl hs.2).trans hsub)).intervalIntegrable_of_Icc hs.1
    have hprim : HasDerivAt (accumulatedMassResidual γ) (γ s) s :=
      intervalIntegral.integral_hasDerivAt_right hi (hγ.stronglyMeasurableAtFilter hI s (hsub hs))
        (hγ.continuousAt (hI.mem_nhds (hsub hs)))
    simpa [e, mul_comm] using hprim.neg.exp
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (fun u => w u * e u) 0 s := by
    convert (hw s hs).mul (he s hs) using 1 <;> try rfl
    ring
  have hvalue : w t * e t = w 0 := by
    refine eq_of_has_deriv_right_eq
      (fun s hs => (hz s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
      (fun s _ => (hasDerivAt_const s (w 0)).hasDerivWithinAt)
      (fun s hs => (hz s hs).continuousAt.continuousWithinAt) continuousOn_const ?_ t ht
    simp [e, accumulatedMassResidual]
  calc
    w t = (w t * e t) * Real.exp (accumulatedMassResidual γ t) := by
      dsimp only [e]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = _ := by rw [hvalue]

/-- The exact mass weight along a flow starting at the identity, with the residual
computed from the actual background fields. -/
theorem lagrangianMass_eq_initial_mul_exp_of_contDiffTwo {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρne : ∀ z ∈ U, ρ z ≠ 0) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ b, X (0, b) = b)
    {T t : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (ht : t ∈ Icc 0 T) :
    lagrangianMass X ρ (t, a) =
      ρ (0, a) * Real.exp (accumulatedMassResidual
        (fun s => relativeMassResidual ρ v (flowLift X (s, a))) t) := by
  let I := (fun s : ℝ => (s, a)) ⁻¹' O
  have hI : IsOpen I := hO.preimage (continuous_id.prodMk continuous_const)
  have hXl : ContinuousOn (flowLift X) O := continuous_fst.continuousOn.prodMk hX.continuousOn
  have hγ : ContinuousOn (fun s => relativeMassResidual ρ v (flowLift X (s, a))) I :=
    ((relativeMassResidual_contDiffOn_one_of_two hU hρ hv hρne).continuousOn.comp hXl hmap).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => hs)
  have hMass : EqOn (materialDerivative v ρ)
      (fun z => (relativeMassResidual ρ v z - spatialDivergence v z) * ρ z) U :=
    fun z hz => materialDerivative_eq_of_relativeMassResidual (hρne z hz)
  have hw := eq_mul_exp_accumulated hI hSlab hγ
    (fun s hs => lagrangianMass_hasDerivAt_of_contDiffTwo hO hU hX (hv.of_le (by norm_num))
      (hρ.of_le (by norm_num)) hmap hflow hMass (hSlab s hs)) ht
  have hj : (Piola.jacobian (fun b : Space => b) a).det = 1 := by
    change (Piola.jacobian (id : Space → Space) a).det = 1
    rw [Piola.jacobian_eq_matrix differentiableAt_id, fderiv_id]
    change (LinearMap.toMatrix _ _ (LinearMap.id : Space →ₗ[ℝ] Space)).det = 1
    rw [LinearMap.toMatrix_id, Matrix.det_one]
  simpa [lagrangianMass, flowLift, funext hinit, hinit, hj] using hw

theorem lagrangianMass_eq_initial_mul_exp {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρne : ∀ z ∈ U, ρ z ≠ 0) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ b, X (0, b) = b)
    {T t : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (ht : t ∈ Icc 0 T) :
    lagrangianMass X ρ (t, a) =
      ρ (0, a) * Real.exp (accumulatedMassResidual
        (fun s => relativeMassResidual ρ v (flowLift X (s, a))) t) :=
  lagrangianMass_eq_initial_mul_exp_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hρne hmap hflow hinit hSlab ht

end ChaplyginBlowup.Acoustic
