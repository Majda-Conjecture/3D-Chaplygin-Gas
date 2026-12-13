import ChaplyginBlowup.SeedPreparedFirstAcousticCoefficients
import ChaplyginBlowup.SeedReciprocalSoundSlabRate

/-! Read reciprocal sound speed and its first slow time rate directly from the scalar component of the actual prepared trace. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev
local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 10000000 in
theorem exists_preparedTrace_reciprocalSound_timeGrade (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ 1 →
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
        ∀ c : SpaceTime → ℝ, ContDiffOn ℝ ∞ c S →
          (∀ (t : I) x, c (t,x) = 1+(Z [] t x).fst) →
          (∀ z ∈ S, c z ∈ Icc ((2:ℝ)⁻¹) 2) →
          ∀ t : I, SpatialGevreySup (fun x => (c (t,x))⁻¹) C R ∧
            SpatialGevreySup (fun x => fderivWithin ℝ (fun z => (c z)⁻¹) S (t,x) (1,0))
              (C*μ^2) R := by
  obtain ⟨L,E,_,R,hL,hE,_,hR,hSlab⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  let P := WithLp.fstL 2 ℝ ℝ Space
  let A₀ := 1+‖P‖*L
  let D₀ := ‖P‖*E
  let M₀ := -(lsmul ℝ ℝ (E := ℝ))
  let Q := max R ((3*R)*(A₀*(3*2)+2))
  let K := ‖M₀‖*(2:ℝ)^3*D₀
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ : 0 < Q := hR.trans_le (le_max_left _ _)
  refine ⟨2^3+K,2*Q,by positivity,by positivity,?_⟩
  intro T μ hT hμ hμ₁ I S Z V D hSpace hV hD hTime hSize c hc hcZ hRange t
  obtain ⟨U,_,_,hUt,hUg,_,_,_⟩ := hSlab hT hμ Z V D hSpace hV hD hTime hSize
  let f (z : SpaceTime) := traceExtension hT.le (Z []) z.1 z.2
  let g (z : SpaceTime) := 1+P (f z)
  let u := (Z [] t : Space → AcousticFibre)
  let d := (U [] t : Space → AcousticFibre)
  have hus : ContDiff ℝ ∞ u := soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hds : ContDiff ℝ ∞ d := soundSpatialJets_contDiff _
    (fun l x => hasFDerivAt_soundTimeJet_spatial hT Z (fun i s => U i s) hSpace hUt l t x) []
  have hbase := (((hUg t).1.postcomp hus P).add_const (P.contDiff.comp hus) hR.le (1:ℝ))
  have hcG : SpatialGevreySup (fun x => c (t,x)) A₀ R := by
    rw [show (fun x => c (t,x)) = fun x => 1+(P ∘ u) x from funext (hcZ t)]
    apply spatialGevreySup_mono (by positivity) hR.le _ le_rfl hbase
    rw [norm_one]
    have hP : ‖P‖*(L*μ) ≤ ‖P‖*L := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hL.le) hμ₁
    dsimp only [A₀]
    linarith only [hP]
  have hEq : EqOn c g S := by
    rintro ⟨s,x⟩ hs
    let v : I := ⟨s,hs.1⟩
    change c (s,x) = 1+P (Z [] (projIcc 0 T hT.le s) x)
    rw [show projIcc 0 T hT.le s = v from projIcc_of_mem hT.le hs.1]
    exact hcZ v x
  have hRead := soundMean_trace_contDiffOn_one hT Z U hSpace hUt []
  have hDt (x : Space) : fderivWithin ℝ c S (t,x) (1,0) = (P ∘ d) x := by
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hf := (hRead.1.differentiableOn one_ne_zero _ hz).hasFDerivWithinAt
    have hg : HasFDerivWithinAt g (P.comp (fderivWithin ℝ f S (t,x))) S (t,x) :=
      (P.hasFDerivAt.comp_hasFDerivWithinAt ((t:ℝ),x) hf).const_add 1
    rw [← fderivWithin_congr hEq.symm ((hEq hz).symm),hg.fderivWithin (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hz)]
    exact congrArg P (hRead.2 t x).1
  have hDG : SpatialGevreySup (fun x => fderivWithin ℝ c S (t,x) (1,0)) (D₀*μ^2) R := by
    rw [funext hDt]
    simpa only [D₀,mul_assoc] using (hUg t).2.postcomp hds P
  obtain ⟨hi,hRate⟩ := reciprocalSound_closedTime_grade hT t.property hR hA₀ hD₀ hc hRange hcG hDG
  exact ⟨spatialGevreySup_mono (by norm_num) (by positivity) (le_add_of_nonneg_right hK) le_rfl hi,
    spatialGevreySup_mono (mul_nonneg hK (sq_nonneg μ)) (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : 0 ≤ (2:ℝ)^3)) (sq_nonneg μ)) le_rfl hRate⟩
end ChaplyginBlowup.Seed
