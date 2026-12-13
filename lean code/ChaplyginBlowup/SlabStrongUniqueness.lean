import ChaplyginBlowup.SymmetricSlabEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniqueness for the actual unprojected strong linear evolution.
The comparison applies to the same one-sided time derivatives at the
ends of the sound slab and uses true spatial weak derivatives. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 5500000 in
theorem trace_eq_of_sameStrongData {T : ℝ} (hT : 0 ≤ T) (S : SymmetricSlabCoefficients T K)
    (U V : Trace T L²) (P Q : Fin 3 → Trace T L²) (F : Trace T L²)
    (h₀ : U (leftEndpoint hT) = V (leftEndpoint hT))
    (hP : ∀ t i, IsSpatialWeakDerivative (axis i) (U t) (P i t))
    (hQ : ∀ t i, IsSpatialWeakDerivative (axis i) (V t) (Q i t))
    (hU : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT U)
      ((∑ i, S.principalOperator t i (P i t)) + S.lower t (U t) + F t) (Icc 0 T) t)
    (hV : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT V)
      ((∑ i, S.principalOperator t i (Q i t)) + S.lower t (V t) + F t) (Icc 0 T) t) :
    U = V := by
  let I := Icc (0:ℝ) T
  let t₀ := leftEndpoint hT
  let rate := 2*S.energyGrowth+1
  let z (s : ℝ) := traceExtension hT U s-traceExtension hT V s
  let E (s : ℝ) := Real.exp (-(rate*s))*‖z s‖^2
  have hZ (t : I) : z t = U t-V t := by
    simp only [z,traceExtension,projIcc_of_mem hT t.property,Subtype.eta]
  have hec : Continuous E := by
    have hz : Continuous z := (U.continuous.comp continuous_projIcc).sub (V.continuous.comp continuous_projIcc)
    have ha : Continuous (fun s : ℝ => -(rate*s)) :=
      (continuous_const.mul continuous_id).neg
    exact (Real.continuous_exp.comp ha).mul (hz.norm.pow 2)
  have hd (t : ℝ) (ht : t ∈ interior I) : HasDerivAt E
      (Real.exp (-(rate*t))*
        (2*⟪z t,(∑ i, S.principalOperator t i (P i ⟨t,interior_subset ht⟩-Q i ⟨t,interior_subset ht⟩)) +
          S.lower t (z t)⟫-rate*‖z t‖^2)) t := by
    let s : I := ⟨t,interior_subset ht⟩
    have hD := ((hU s).sub (hV s)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    have hPde : HasDerivAt z
        ((∑ i, S.principalOperator t i (P i s-Q i s)) + S.lower t (z t)) t := by
      apply hD.congr_deriv
      change _ = (∑ i, S.principalOperator t i (P i s-Q i s)) + S.lower t (z s)
      simp only [hZ,map_sub,Finset.sum_sub_distrib]
      abel
    have hExp : HasDerivAt (fun r : ℝ => Real.exp (-(rate*r))) (-rate*Real.exp (-(rate*t))) t := by
      apply ((hasDerivAt_const_mul (x := t) rate).neg.exp).congr_deriv
      change Real.exp (-(rate*t))*(-rate) = -rate*Real.exp (-(rate*t))
      ring
    apply (hExp.mul hPde.norm_sq).congr_deriv
    ring
  have hRate (t : ℝ) (ht : t ∈ interior I) : deriv E t ≤ 0 := by
    rw [(hd t ht).deriv]
    let s : I := ⟨t,interior_subset ht⟩
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    apply sub_nonpos.mpr
    have h := S.projected_energy_rate (⊤ : Submodule ℝ L²) s.property
      (Submodule.mem_top : U s-V s ∈ (⊤ : Submodule ℝ L²)) (fun i => P i s-Q i s)
      (fun i => (hP s i).sub (hQ s i)) 0
    rw [show z t = U s-V s from hZ s]
    simpa only [rate,Submodule.starProjection_top,id_apply,add_zero,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)] using h
  have hAnti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) T) hec.continuousOn
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) hRate
  have hE₀ : E 0 = 0 := by
    have hz₀ : z (t₀:ℝ) = 0 := (hZ t₀).trans (sub_eq_zero.mpr (show U t₀ = V t₀ from h₀))
    change E (t₀:ℝ) = 0
    unfold E
    rw [hz₀,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  apply ContinuousMap.ext
  intro t
  have h := hAnti t₀.property t.property t.property.1
  change E t ≤ E 0 at h
  rw [hE₀] at h
  have hz : ‖z t‖^2 ≤ 0 := nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  have he : z t = 0 := norm_eq_zero.mp ((sq_nonpos_iff _).mp hz)
  exact sub_eq_zero.mp ((hZ t).symm.trans he)

end ChaplyginBlowup.SymmetricSlabCoefficients
