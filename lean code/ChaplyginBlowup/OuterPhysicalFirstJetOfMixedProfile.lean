import ChaplyginBlowup.SeedTransverseCancelledField
import ChaplyginBlowup.SeedSeparatedProfileMixedNorms
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! Read the full Fréchet derivative on the closed physical cylinder from the
time, space and angle words of the manuscript's mixed estimates. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem physical_first_jet_of_mixed_profile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T X ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) (q : ℕ) {f : SpaceTime × ℝ → E} :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    DifferentiableOn ℝ f Ω →
    (∀ (t : I) (i j : ℕ) (l : List (Fin 3)), i+j+l.length ≤ 1 →
      ∀ y, ‖profileMixedJet T f t i j l y‖ ≤ ε*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)) →
    ∀ e ∈ Ω, ‖f e‖ ≤ ε*X^q ∧ ‖fderivWithin ℝ f Ω e‖ ≤ 5*(ε*X^(q*2)) := by
  intro I Ω smooth jets e he
  let t : I := ⟨e.1.1,he.1.1⟩
  let B := ε*X^(q*2)
  let L := fderivWithin ℝ f Ω e
  let J := L.comp ((inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ))
  have b0 : 0 ≤ B := mul_nonneg hε (pow_nonneg (zero_le_one.trans hX) _)
  have up : ε*X^q ≤ B := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega : q ≤ q*2)) hε
  have value := jets t 0 0 [] (by decide) (e.1.2,e.2)
  have rate := jets t 1 0 [] (by decide) (e.1.2,e.2)
  have fast := jets t 0 1 [] (by decide) (e.1.2,e.2)
  have a : ‖L (((1,0):SpaceTime),0)‖ ≤ B := (show ‖L (((1,0):SpaceTime),0)‖ ≤ ε*X^q by
    simpa [L,t,Ω,I,profileMixedJet,orderedDerivativeWithin,orderedDerivative] using rate).trans up
  have c : ‖L (0,1)‖ ≤ B := by
    simpa [L,t,B,Ω,I,profileMixedJet,orderedDerivativeWithin,orderedDerivative] using fast
  have dx := profile_spatial_fderiv_within (I := I) smooth e he
  have v (i : Fin 3) : ‖J (axis i)‖ ≤ B := by
    change ‖(L.comp ((inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ))) (axis i)‖ ≤ B
    rw [← dx]
    have coord := jets t 0 0 [i] (by simp) (e.1.2,e.2)
    simpa [t,B,profileMixedJet,orderedDerivativeWithin,orderedDerivative,directional] using coord
  have s : ‖J‖ ≤ 3*B := (opNorm_le_sum_axis J).trans
    ((Finset.sum_le_sum (fun i _ => v i)).trans_eq (by simp))
  refine ⟨by simpa [t,profileMixedJet,orderedDerivativeWithin,orderedDerivative] using value,?_⟩
  apply opNorm_le_bound _ (mul_nonneg (by norm_num) b0)
  intro y
  have d : y = y.1.1 • (((1,0):SpaceTime),(0:ℝ))+((0,y.1.2),0)+y.2 • (0,(1:ℝ)) := by
    ext <;> simp
  have eq : L y = y.1.1 • L (((1,0):SpaceTime),0)+J y.1.2+y.2 • L (0,1) := by
    conv_lhs => rw [d,map_add,map_add,map_smul,map_smul]
    rfl
  rw [eq]
  have xy : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
  have time : ‖y.1.1‖ ≤ ‖y‖ := (le_max_left _ _).trans xy
  have space : ‖y.1.2‖ ≤ ‖y‖ := (le_max_right _ _).trans xy
  have angle : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
  have slow : ‖y.1.1 • L (((1,0):SpaceTime),0)‖ ≤ ‖y‖*B := by
    rw [norm_smul]
    exact mul_le_mul time a (norm_nonneg _) (norm_nonneg _)
  have ang : ‖y.2 • L (0,1)‖ ≤ ‖y‖*B := by
    rw [norm_smul]
    exact mul_le_mul angle c (norm_nonneg _) (norm_nonneg _)
  have mid : ‖J y.1.2‖ ≤ (3*B)*‖y‖ :=
    (J.le_opNorm _).trans (mul_le_mul s space (norm_nonneg _) (mul_nonneg (by norm_num) b0))
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add slow mid)) ang)).trans_eq (by ring)

end ChaplyginBlowup.Seed
