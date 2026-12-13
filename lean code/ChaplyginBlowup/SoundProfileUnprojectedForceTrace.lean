import ChaplyginBlowup.SoundProfileFrameSpatialForcing
import ChaplyginBlowup.ClosedSlabTraceCurrying
import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.ProfileCylinderMeasure
import ChaplyginBlowup.TransversePhysicalForcingMemLp

/-! The forcing in the history and forward estimates is the actual
unprojected spatial expression on the same closed path. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5000000 in
theorem closedProfile_exists_unprojectedForceTrace_of_sameTrajectory
    {T p : ℝ} (hT : 0 < T) {O : Set Space} (hO : IsOpen O)
    (X v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ) (G R : SoundProfile)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (W : Space × ℝ → Trace T E) :
    let I := Icc (0:ℝ) T
    let L := O ×ˢ (univ : Set ℝ)
    let D := I ×ˢ L
    let pull (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,X (z.1,z.2.1)),z.2.2)
    let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G (pull z)
    EqOn (fun z => -phaseTransverse (b (pull z).1) (R (pull z)).fst)
      (fun z => -phaseTransverse (b (pull z).1) (F z)) D →
    (∀ y ∈ O, ∀ t : I, range (Q y t) = {a : Space | ⟪b (t,X (t,y)),a⟫ = 0}) →
    (∀ y ∈ O, ∀ (t : I) θ,
      let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
      let z : SpaceTime := (t,X (t,y))
      HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
        ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (phaseTransverse (b z) (R (z,θ)).fst)) I (t:ℝ)) →
    ContDiffOn ℝ ∞ F D →
    ∃ f : Space × ℝ → Trace T Space, ContDiffOn ℝ ∞ f L ∧
      (∀ x ∈ L, ∀ t : I, f x t = -F (t,x)) ∧
      ∀ x ∈ L, ∀ t : I,
        let P := (Ring.inverse (gramOperator (Q x.1 t))).comp (Q x.1 t).adjoint
        HasDerivWithinAt (traceExtension hT.le (W x))
          ((-(2:ℝ) • P.comp (Q₁ x.1 t)) (W x t)+P (f x t)) I (t:ℝ) := by
  intro I L D pull F hEq hRange hRate hF
  obtain ⟨f,hf,hRead⟩ := exists_smooth_closedTrace_of_joint hT (hO.prod isOpen_univ) (fun z => -F z) hF.neg
  refine ⟨f,hf,hRead,?_⟩
  intro x hx t P
  have h := closedProfile_gramRate_eq_spatialInput hT X v b c ell σ G R Q Q₁ W hEq hRange hRate x.1 hx.1 t x.2
  rw [hRead x hx t, map_neg, ← sub_eq_add_neg]
  exact h

/-- The propagator uses `g` on the closed history and forward window.
Its zeroth time-grade source is the physical normalized jet times the
constant amplitude, with the actual force sign. -/
theorem closedProfile_unprojectedForceTrace_zeroJet_eq {T α : ℝ} (hα : 0 < α)
    {L : Set (Space × ℝ)} (hL : IsOpen L) (g : Trace T ℝ) (f : Space × ℝ → Trace T Space)
    (F : ℝ × (Space × ℝ) → Space) (t : Icc (0:ℝ) T) (hg : 0 < g t)
    (hF : ContDiffOn ℝ ∞ (fun x => F (t,x)) L)
    (hRead : ∀ x ∈ L, f x t = -F (t,x)) (m : ℕ) {x : Space × ℝ} (hx : x ∈ L) :
    (g t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun y => f y t) x m =
      (-α) • profileSlabTimeWordJet transverseLabelAngleAxis (α*g t)⁻¹ F 0 t m x := by
  let d := transverseLabelAngleAxis
  let N := -(ContinuousLinearMap.id ℝ Space)
  have hWord : orderedWordJet d (fun y => f y t) x m = -orderedWordJet d (fun y => F (t,y)) x m := by
    apply PiLp.ext
    intro v
    let w := List.ofFn (d ∘ v)
    have h : EqOn (fun y => f y t) (N ∘ fun y => F (t,y)) L := fun y hy => hRead y hy
    exact (orderedDerivative_congr hL w h hx).trans (orderedDerivative_map hL w N hF hx)
  have hSlice : profileSlabTimeSlice T F 0 t = fun y => F (t,y) := by
    funext y
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  change (g t)⁻¹ • orderedWordJet d (fun y => f y t) x m =
    (-α) • ((α*g t)⁻¹ • orderedWordJet d (profileSlabTimeSlice T F 0 t) x m)
  rw [hWord,hSlice,smul_neg,← neg_smul,smul_smul]
  congr 1
  field_simp [hα.ne', hg.ne']

theorem closedProfile_unprojectedForceTrace_zeroJet_bounds {T α ℓ a R : ℝ} (hα : 0 < α)
    {L : Set (Space × ℝ)} (hL : IsOpen L) (hRegion : transverseLabelAngleRegion ℓ ⊆ L)
    (g : Trace T ℝ) (f : Space × ℝ → Trace T Space) (F : ℝ × (Space × ℝ) → Space)
    (t : Icc (0:ℝ) T) (hg : 0 < g t) (m : ℕ) (C₂ C₀ : ℝ)
    (hF : ContDiffOn ℝ ∞ (fun x => F (t,x)) L) (hRead : ∀ x ∈ L, f x t = -F (t,x)) :
    let ν₂ := transverseWeightedLabelAngleMeasure ℓ a R
    let ν₀ := transverseLabelAngleMeasure ℓ
    let J (x : transverseLabelAngleRegion ℓ) :=
      profileSlabTimeWordJet transverseLabelAngleAxis (α*g t)⁻¹ F 0 t m x.val
    let U (x : transverseLabelAngleRegion ℓ) :=
      (g t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun y => f y t) x.val m
    MemLp J 2 ν₂ → lpNorm J 2 ν₂ ≤ C₂ → MemLp J ∞ ν₀ → lpNorm J ∞ ν₀ ≤ C₀ →
    MemLp U 2 ν₂ ∧ MemLp U ∞ ν₀ ∧ lpNorm U 2 ν₂ + lpNorm U ∞ ν₀ ≤ α*(C₂+C₀) := by
  intro ν₂ ν₀ J U hJ₂ hC₂ hJ₀ hC₀
  have hEq : U = (-α) • J := by
    funext x
    exact closedProfile_unprojectedForceTrace_zeroJet_eq hα hL g f F t hg hF hRead m (hRegion x.property)
  rw [hEq]
  refine ⟨hJ₂.const_smul _,hJ₀.const_smul _,?_⟩
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,norm_neg,Real.norm_of_nonneg hα.le,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hC₂ hC₀) hα.le

end ChaplyginBlowup.Acoustic
