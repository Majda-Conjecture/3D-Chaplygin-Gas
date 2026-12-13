import ChaplyginBlowup.SeedPreparedFirstAcousticCoefficients
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! The time derivative of the physical velocity Jacobian of the prepared
base is the spatial Jacobian of the velocity component of its actual time
trace. Both closed time faces are included. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev
local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 10000000 in
theorem exists_preparedTrace_velocityJacobian_timeGrade (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
        (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
        (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPhysicalRHS l (fun j => Z j t x)) →
        (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
          ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
        (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
          gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
        ∀ v : SpaceTime → Space, ContDiffOn ℝ ∞ v S →
          (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
          ∀ t : I, SpatialGevreySup (fun x => fderivWithin ℝ (velocityJacobian v) S (t,x) (1,0))
            (C*μ^2) R := by
  obtain ⟨_,E,_,R,_,hE,_,hR,hSlab⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  let P := WithLp.sndL 2 ℝ ℝ Space
  let K := 12*R*(‖P‖*E)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨1+K,4*R,by linarith,by positivity,?_⟩
  intro T μ hT hμ I S Z V D hSpace hV hD hTime hSize v hv hvZ t
  obtain ⟨U,_,_,hUt,hUg,_,_,_⟩ := hSlab hT hμ Z V D hSpace hV hD hTime hSize
  let f (z : SpaceTime) := traceExtension hT.le (Z []) z.1 z.2
  let d := (U [] t : Space → AcousticFibre)
  have hEq : EqOn v (P ∘ f) S := by
    rintro ⟨s,x⟩ hs
    let u : I := ⟨s,hs.1⟩
    change v (s,x) = P (Z [] (projIcc 0 T hT.le s) x)
    rw [show projIcc 0 T hT.le s = u from projIcc_of_mem hT.le hs.1]
    exact hvZ u x
  have hRead := soundMean_trace_contDiffOn_one hT Z U hSpace hUt []
  have hds : ContDiff ℝ ∞ d := soundSpatialJets_contDiff _
    (fun l x => hasFDerivAt_soundTimeJet_spatial hT Z (fun i s => U i s) hSpace hUt l t x) []
  have hPG := ((hUg t).2.postcomp hds P).of_fderiv (P.contDiff.comp hds) (by positivity) hR.le
  have he : (fun x => fderivWithin ℝ v S (t,x) (1,0)) = P ∘ d := by
    funext x
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hf := (hRead.1.differentiableOn one_ne_zero _ hz).hasFDerivWithinAt
    have hPf := (P.hasFDerivAt.comp_hasFDerivWithinAt ((t:ℝ),x) hf).fderivWithin
      (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hz)
    rw [← fderivWithin_congr hEq.symm ((hEq hz).symm),hPf]
    exact congrArg P (hRead.2 t x).1
  have hj := (closedSlab_spatialJacobian_time_derivative hT hv).2
  have heJ : (fun x => fderivWithin ℝ (velocityJacobian v) S (t,x) (1,0)) = fderiv ℝ (P ∘ d) := by
    funext x
    exact (hj (t,x) ⟨t.property,mem_univ x⟩).trans (congrArg (fun g => fderiv ℝ g x) he)
  rw [heJ]
  apply spatialGevreySup_mono (by positivity) (by positivity) _ le_rfl hPG
  simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) : K ≤ 1+K) (sq_nonneg μ)

end ChaplyginBlowup.Seed
