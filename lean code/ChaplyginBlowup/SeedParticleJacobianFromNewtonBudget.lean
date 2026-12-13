import ChaplyginBlowup.SeedFlowDistortion
import ChaplyginBlowup.SeedParticleFlowOnNewtonState
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.ClosedParticleFlowReflection

/-! Identify the smooth particle maps of the exact seed with the bounded
maps supplied by its Newton ball, on the whole closed interval. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal NNReal
namespace ChaplyginBlowup.Seed
open Acoustic

theorem seed_jacobians_of_same_newton_velocity {T aw R B logBound : ℝ} {f : Flow}
    (ha : 0 ≤ aw) (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry f.v) (Icc 0 T ×ˢ (univ : Set Space)))
    (budget : HasSeedFlowDistortion f T logBound) (Φ : ℝ → Space ≃ₜ Space) :
    let I := Icc (0:ℝ) T
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ ∞ Y (I ×ˢ (univ : Set Space)) →
    (∀ x, Φ 0 x = x) →
    (∀ (t : I) x, HasDerivWithinAt (fun r => Φ r x) (f.v t (Φ t x)) I (t:ℝ)) →
    ∃ K : ℝ, 1 ≤ K ∧ Real.log K ≤ logBound ∧
      (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) ∧
      ∀ (t : I) x, ‖fderiv ℝ ((Φ t).symm : Space → Space) x‖ ≤ K := by
  intro I X Y xs ys initial rate
  obtain ⟨K,X₀,Y₀,one,price,initial₀,rate₀,inverse₀,bounds⟩ := budget
  obtain ⟨L,L₁,_,grad⟩ := state.velocity_jacobian ha
  let M : ℝ≥0 := ⟨L,zero_le_one.trans L₁⟩
  have slices {F : SpaceTime → Space}
      (s : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Space))) (t : I) : ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (s.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have lip (t : ℝ) (ht : t ∈ I) : LipschitzWith M (f.v t) := by
    have slice : ContDiff ℝ ∞ (f.v t) := slices (F := Function.uncurry f.v) smooth ⟨t,ht⟩
    exact lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (slice.differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp (grad ⟨t,ht⟩ x))
  have eq := closedParticleFlow_eq_of_same_velocity (Function.uncurry f.v) X₀ X Y₀ Y lip initial₀
    initial rate₀ rate inverse₀ (fun t _ x => (Φ t).symm_apply_apply x)
  have hx (t : I) : eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K := by
    have id : (fun x => X₀ (t,x)) = (Φ t : Space → Space) := (eq t t.property).1
    rw [← id]
    exact (bounds t).1
  have hy (t : I) : eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K := by
    have id : (fun x => Y₀ (t,x)) = ((Φ t).symm : Space → Space) := (eq t t.property).2
    rw [← id]
    exact (bounds t).2
  have both := flowJacobian_bounds_of_forward_inverse_essSup (zero_le_one.trans one) Φ (slices xs) (slices ys) hx hy
  refine ⟨K,one,price,fun t x => both (t,x) ⟨t.property,mem_univ x⟩,?_⟩
  intro t x
  have id := inverseFlowJacobian_eq_fderiv_symm Φ (t:ℝ) ((Φ t).symm x)
    ((slices xs t).differentiable (by simp)) ((slices ys t).differentiable (by simp))
  rw [(Φ t).apply_symm_apply] at id
  exact (congrArg norm id).symm.le.trans (both (t,(Φ t).symm x) ⟨t.property,mem_univ _⟩).2

end ChaplyginBlowup.Seed
