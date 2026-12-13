import ChaplyginBlowup.SeedPositiveTimeGevrey
import ChaplyginBlowup.SeedGevreyWordLimit
import ChaplyginBlowup.SoundTimeSpatialJets

/-! Apply the positive-time recurrence to the same physical state and
first time derivative appearing in the prepared Gevrey energy. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

theorem spatialGevreyL2_of_physicalWords (b : ℕ) {r C : ℝ} (hr : 0 < r)
    (f : Space → AcousticFibre) (U : List (Fin 3) → H)
    (hRep : ∀ l, (U l : Space → AcousticFibre) =ᵐ[volume] orderedDerivative (l.map axis) f)
    (hG : ∀ N, gevreyPartialNorm b N r U ≤ C) :
    SpatialGevreyL2 f C r⁻¹ := by
  intro l D
  have hM := (Lp.memLp (U l)).ae_eq (hRep l)
  have he : ‖U l‖ = lpNorm D 2 volume := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep l),toReal_eLpNorm hM.1]
  refine ⟨hM,?_⟩
  rw [← he]
  refine (norm_coordinateJet_le_of_gevreyPartialNorm b l hr U (hG _)).trans_eq ?_
  rw [seedGevreyWeight,div_div_eq_mul_div,div_eq_mul_inv,← inv_pow]
  ring

set_option maxHeartbeats 13500000 in
theorem exists_preparedAcoustic_positiveTimeGevrey (b B : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ 1 →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (Z : List (Fin 3) → Trace T Cᵇ) (V D : List (Fin 3) → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ F : I → Cᵇ,
            (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          let W (z : SpaceTime) := soundRest+Z [] (projIcc 0 T hT.le z.1) z.2
          ∀ k, 0 < k → k ≤ B+1 → ∀ t : I,
            SpatialGevreyL2 (fun x => soundSlabTimeJet S W k (t,x)) (C*μ^2) Q := by
  obtain ⟨C,Q,hC,hQ,hTime⟩ := exists_soundSlab_positiveTimeGevrey B hM hA (inv_pos.mpr hr)
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T μ hT hμ hSmall I S Z V D hSpace hV hD hTimeC hG W
  obtain ⟨hW,hEq⟩ := soundSlab_state_equation_from_jets hT Z hSpace hTimeC
  choose F hF hDer using hTimeC
  have hFs (l : List (Fin 3)) (t : I) (x : Space) :=
    hasFDerivAt_soundTimeJet_spatial hT Z F hSpace hDer l t x
  have hSame (t : I) (x : Space) :
      soundSlabTimeJet S W 1 (t,x) = F [] t x := by
    let B := soundSpatialDifferential (fun i => Z [i] t x)
    have hSpace' : HasFDerivAt (Z [] (projIcc 0 T hT.le t) : Space → AcousticFibre) B x := by
      rw [projIcc_of_mem hT.le t.property]
      exact hSpace [] t x
    have hD₀ := (hasFDerivWithinAt_eval_time_space (hDer [] t) hSpace').const_add soundRest
    have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
    have he : fderivWithin ℝ W S (t,x) =
        (fst ℝ ℝ Space).smulRight (F [] t x)+B.comp (snd ℝ ℝ Space) :=
      hD₀.fderivWithin (hUnique (t,x) ⟨t.property,mem_univ x⟩)
    change fderivWithin ℝ W S (t,x) (1,0) = _
    simp only [he,add_apply,smulRight_apply,comp_apply,coe_fst',coe_snd',one_smul,map_zero,add_zero]
  have hState (t : I) : SpatialGevreyL2 (fun x => W (t,x)-soundRest) M r⁻¹ := by
    have he : (fun x => W (t,x)-soundRest) = (Z [] t : Space → AcousticFibre) := by
      funext x
      simp only [W,projIcc_of_mem hT.le t.property,add_sub_cancel_left] <;> rfl
    rw [he]
    refine spatialGevreyL2_of_physicalWords b hr (Z [] t) (fun l => V l t) ?_ ?_
    · intro l
      refine (hV l t).trans (Eventually.of_forall fun x => ?_)
      exact congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hSpace j t y) l) x
    · intro N
      exact (hG t N).1.trans (mul_le_of_le_one_right hM.le hSmall)
  have hFirst (t : I) : SpatialGevreyL2 (fun x => soundSlabTimeJet S W 1 (t,x)) (A*μ^2) r⁻¹ := by
    rw [show (fun x => soundSlabTimeJet S W 1 (t,x)) = (F [] t : Space → AcousticFibre) from funext (hSame t)]
    refine spatialGevreyL2_of_physicalWords b hr (F [] t) (fun l => D l t) ?_ (fun N => (hG t N).2)
    intro l
    refine (hD l t).trans (Eventually.of_forall fun x =>
      (hF l t x).symm.trans (congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hFs j t y) l) x))
  exact hTime hT (sq_nonneg μ) ((pow_le_pow_left₀ hμ.le hSmall 2).trans_eq (one_pow 2))
    W hW hEq hState hFirst

end ChaplyginBlowup.Seed
