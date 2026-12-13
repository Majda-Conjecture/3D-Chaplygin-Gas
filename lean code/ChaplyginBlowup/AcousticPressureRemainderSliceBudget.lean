import ChaplyginBlowup.AcousticFluxRemainderTimeBound
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Turn the actual two feedback commutator slice bounds into an ordinary
pressure source norm. The sum stays tied to its joint representative. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 9000000 in
private theorem pressureCommutator_snd_eLpNorm_le
    {C : Space → AcousticFibre} (hC : MemLp C 2 (volume : Measure Space)) {M : ℝ}
    (hM : lpNorm C 2 volume ≤ M) :
    eLpNorm (fun x => (C x).snd) 2 (volume : Measure Space) ≤ ENNReal.ofReal M := by
  calc
    _ ≤ eLpNorm C 2 volume := eLpNorm_mono_ae (Eventually.of_forall fun x =>
      WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (C x))
    _ = ENNReal.ofReal (lpNorm C 2 volume) := by
      rw [← toReal_eLpNorm hC.1,ENNReal.ofReal_toReal hC.eLpNorm_ne_top]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hM

set_option maxHeartbeats 12000000 in
/-- Estimate a joint pressure remainder whose slices are the actual vector
source plus the vector components of the two physical feedback
commutators. Each commutator needs only its own slice norm bound. -/
theorem ordinaryNorm_pressureRemainder_le_of_feedback_slices
    {T : ℝ} (hT : 0 ≤ T) (Z : SpaceTime → Space)
    (X : TimeL2 T (HilbertSpatialL2 Space)) (g₁ g₂ : TimeL2 T ℝ)
    (C₁ C₂ : ℝ → Space → AcousticFibre) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    MemLp Z 2 μ →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      Z (t,x) = X t x+((C₁ t x).snd+(C₂ t x).snd)) →
    (∀ᵐ t ∂τ, MemLp (C₁ t) 2 (volume : Measure Space) ∧ lpNorm (C₁ t) 2 volume ≤ ‖g₁ t‖) →
    (∀ᵐ t ∂τ, MemLp (C₂ t) 2 (volume : Measure Space) ∧ lpNorm (C₂ t) 2 volume ≤ ‖g₂ t‖) →
    ordinaryNorm τ Z ≤ ENNReal.ofReal (Real.sqrt T*(‖X‖+‖g₁‖+‖g₂‖)) := by
  intro τ μ hZ hEq h₁ h₂
  let E := productL2Slices (E := Space) (μ := τ) (ν := (volume : Measure Space))
  let Y := E.symm X
  have hY : MemLp (Y : SpaceTime → Space) 2 μ := Lp.memLp Y
  let r := Z-(Y : SpaceTime → Space)
  have hr : MemLp r 2 μ := hZ.sub hY
  have hSlice : ∀ᵐ t ∂τ, eLpNorm (fun x => r (t,x)) 2 (volume : Measure Space) ≤
      ENNReal.ofReal (‖g₁ t‖+‖g₂ t‖+0) := by
    filter_upwards [hEq,joint_representative_ae X,h₁,h₂] with t hEqT hYT h₁T h₂T
    let f (x : Space) := (C₁ t x).snd
    let g (x : Space) := (C₂ t x).snd
    have hf : MemLp f 2 (volume : Measure Space) := (WithLp.sndL 2 ℝ ℝ Space).comp_memLp' h₁T.1
    have hg : MemLp g 2 (volume : Measure Space) := (WithLp.sndL 2 ℝ ℝ Space).comp_memLp' h₂T.1
    have he : (fun x => r (t,x)) =ᵐ[volume] f+g := by
      filter_upwards [hEqT,hYT] with x hx hy
      change X t x = Y (t,x) at hy
      change Z (t,x)-Y (t,x) = f x+g x
      rw [hx,← hy]
      change X t x+(f x+g x)-X t x = f x+g x
      abel
    rw [eLpNorm_congr_ae he,add_zero,ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (eLpNorm_add_le hf.1 hg.1 (by norm_num)).trans
      (add_le_add (pressureCommutator_snd_eLpNorm_le h₁T.1 h₁T.2)
        (pressureCommutator_snd_eLpNorm_le h₂T.1 h₂T.2))
  have hComm := ordinaryNorm_le_of_slice_norms (C := 0) hT le_rfl r g₁ g₂ hSlice
  have hYn : lpNorm (Y : SpaceTime → Space) 2 μ = ‖X‖ := by
    rw [← toReal_eLpNorm hY.1]
    exact E.symm.norm_map X
  have hMain := ordinaryNorm_le_sqrtTime_mul_lpNorm hT hY
  rw [hYn] at hMain
  have hSum : Z = (Y : SpaceTime → Space)+r := by
    funext z
    change Z z = Y z+(Z z-Y z)
    abel
  rw [hSum]
  refine (ordinaryNorm_add_le hY.1 hr.1).trans ((add_le_add hMain hComm).trans ?_)
  rw [mul_zero,add_zero,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

end ChaplyginBlowup.Acoustic
