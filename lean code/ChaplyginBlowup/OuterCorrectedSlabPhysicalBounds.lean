import ChaplyginBlowup.WeightedPhysicalSobolevFlowInput
import ChaplyginBlowup.ConjugatingWeightReciprocalTrace

/-! Closed-slab field bounds for the actual updated sound state. They
supply the spatial decay and initial derivatives of an outer layer. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem corrected_slab_fields_of_weighted_trace {T a R : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U : List Space → Trace T EnergySpace) (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hu : ∀ t, Continuous (u t))
    (hRep : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • u t x) :
    (∃ M : ℝ, ∀ t x, conjugatingWeight a R x*(‖(u t x).snd‖+‖(u t x).fst‖) ≤ M) ∧
    ∀ (t : Icc (0:ℝ) T) (l : List (Fin 3)),
      MemLp (orderedDerivative (l.map axis) (fun x => (u t x).snd)) 2 volume ∧
      MemLp (orderedDerivative (l.map axis) (fun x => (u t x).fst)) 2 volume := by
  obtain ⟨B,hB,_⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  constructor
  · refine ⟨2*‖B []‖,?_⟩
    intro t x
    have e : (fun x => conjugatingWeight a R x • u t x) = (B [] t : Space → AcousticFibre) :=
      Measure.eq_of_ae_eq ((hRep t).symm.trans (hB [] t))
        ((conjugatingWeight_contDiff a R).continuous.smul (hu t)) (B [] t).continuous
    have v : conjugatingWeight a R x*‖u t x‖ ≤ ‖B []‖ := calc
      _ = ‖conjugatingWeight a R x • u t x‖ := by rw [norm_smul,Real.norm_of_nonneg (conjugatingWeight_pos a R x).le]
      _ = ‖B [] t x‖ := congrArg norm (congrFun e x)
      _ ≤ ‖B []‖ := ((B [] t).norm_coe_le_norm x).trans ((B []).norm_coe_le_norm t)
    have χ := (conjugatingWeight_pos a R x).le
    have vs := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (u t x)) χ
    have cs := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (u t x)) χ
    rw [mul_add,two_mul]
    exact add_le_add (vs.trans v) (cs.trans v)
  · obtain ⟨D,hD,hDrep,_⟩ := exists_conjugatingWeight_reciprocal_sobolevTrace hT ha ha' hR U hU
    obtain ⟨V,hV,smooth⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives D hD
    intro t l
    have rep : (D [] t : Space → AcousticFibre) =ᵐ[volume] u t := by
      filter_upwards [hDrep t,hRep t] with x hx hx'
      rw [hx,hx',inv_smul_smul₀ (conjugatingWeight_pos a R x).ne']
    have eqv : u t = (V [] t : Space → AcousticFibre) :=
      Measure.eq_of_ae_eq (rep.symm.trans (hV [] t)) (hu t) (V [] t).continuous
    have jet := orderedDerivative_eq_sobolevCoordinateRepresentative (fun w => D w t) (fun n => hD n t)
      (fun w => V w t) (fun w => hV w t) l
    rw [← eqv] at jet
    have mem : MemLp (orderedDerivative (l.map axis) (u t)) 2 volume :=
      (Lp.memLp (D (l.map axis) t)).ae_eq ((hV (l.map axis) t).trans (EventuallyEq.of_eq jet.symm))
    have project {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : AcousticFibre →L[ℝ] F) :
        MemLp (orderedDerivative (l.map axis) (P ∘ u t)) 2 volume := by
      have sm : ContDiff ℝ ∞ (u t) := eqv ▸ smooth [] t
      have e : orderedDerivative (l.map axis) (P ∘ u t) = P ∘ orderedDerivative (l.map axis) (u t) :=
        funext fun x => orderedDerivative_map isOpen_univ (l.map axis) P sm.contDiffOn (mem_univ x)
      rw [e]
      exact P.comp_memLp' mem
    exact ⟨project (WithLp.sndL 2 ℝ ℝ Space),project (WithLp.fstL 2 ℝ ℝ Space)⟩

end ChaplyginBlowup.Acoustic
