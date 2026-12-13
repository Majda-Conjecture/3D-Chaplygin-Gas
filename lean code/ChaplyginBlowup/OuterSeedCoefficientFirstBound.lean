import ChaplyginBlowup.SoundProfileClosedCoefficients
import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! A bound on the value and first derivative at the same space-angle
point. The seed residual coefficients use continuous linear maps, two
bilinear maps, and finite sums. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

structure SeedPointFirstBound {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : U → E) (x : U) (A : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  value : ‖f x‖ ≤ A
  derivative : ‖fderiv ℝ f x‖ ≤ A

namespace SeedPointFirstBound
variable {U E F G : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : U → E} {g : U → F} {x : U} {A B : ℝ}

theorem mono (hf : SeedPointFirstBound f x A) (h : A ≤ B) : SeedPointFirstBound f x B :=
  ⟨hf.diff,hf.value.trans h,hf.derivative.trans h⟩

theorem map (hf : SeedPointFirstBound f x A) (L : E →L[ℝ] F) :
    SeedPointFirstBound (L ∘ f) x (‖L‖*A) := by
  refine ⟨L.differentiableAt.comp x hf.diff,(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf.value (norm_nonneg _)),?_⟩
  rw [(L.hasFDerivAt.comp x hf.diff.hasFDerivAt).fderiv]
  exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hf.derivative (norm_nonneg _))

theorem add {u : U → E} (hf : SeedPointFirstBound f x A) (hu : SeedPointFirstBound u x B) :
    SeedPointFirstBound (fun y => f y+u y) x (A+B) :=
  ⟨hf.diff.add hu.diff,(norm_add_le _ _).trans (add_le_add hf.value hu.value),by
    rw [fderiv_fun_add hf.diff hu.diff]
    exact (norm_add_le _ _).trans (add_le_add hf.derivative hu.derivative)⟩

theorem bilinear (hf : SeedPointFirstBound f x A) (hg : SeedPointFirstBound g x B)
    (L : E →L[ℝ] F →L[ℝ] G) : SeedPointFirstBound (fun y => L (f y) (g y)) x (2*‖L‖*A*B) := by
  have der := L.hasFDerivAt_of_bilinear hf.diff.hasFDerivAt hg.diff.hasFDerivAt
  have A₀ := (norm_nonneg _).trans hf.value
  have B₀ := (norm_nonneg _).trans hg.value
  have two : ‖L‖*A*B ≤ 2*‖L‖*A*B := by linarith only [mul_nonneg (mul_nonneg (norm_nonneg L) A₀) B₀]
  refine ⟨der.differentiableAt,(L.le_of_opNorm₂_le_of_le le_rfl hf.value hg.value).trans two,?_⟩
  rw [der.fderiv]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((L.precompR U).le_of_opNorm₂_le_of_le (L.norm_precompR_le U) hf.value hg.derivative)
    ((L.precompL U).le_of_opNorm₂_le_of_le (L.norm_precompL_le U) hf.derivative hg.value)).trans_eq (by ring)

theorem sum_subset {ι : Type*} {J I : Finset ι} (sub : J ⊆ I) {u : ι → U → E}
    (bound : ∀ i ∈ J, SeedPointFirstBound (u i) x A) (hA : 0 ≤ A) :
    SeedPointFirstBound (fun y => ∑ i ∈ J, u i y) x ((I.card:ℝ)*A) := by
  have total {H : ι → ℝ} (h : ∀ i ∈ J, H i ≤ A) : ∑ i ∈ J, H i ≤ (I.card:ℝ)*A :=
    (Finset.sum_le_sum h).trans ((by simp : (∑ _i ∈ J,A) = (J.card:ℝ)*A).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub)) hA))
  refine ⟨DifferentiableAt.fun_sum (fun i hi => (bound i hi).diff),
    (norm_sum_le _ _).trans (total (fun i hi => (bound i hi).value)),?_⟩
  rw [fderiv_fun_sum (fun i hi => (bound i hi).diff)]
  exact (norm_sum_le _ _).trans (total (fun i hi => (bound i hi).derivative))

end SeedPointFirstBound

private def seedBilinearNorm (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) : ℝ := ‖L‖

private theorem seedBilinearNorm_nonneg (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) : 0 ≤ seedBilinearNorm E F G L := by unfold seedBilinearNorm; exact norm_nonneg L

set_option synthInstance.maxSize 512 in
theorem finite_seed_coefficient_first_bound (N q : ℕ) : ∃ k : ℕ,
    ∀ {X μ T : ℝ}, 2 ≤ X → 0 ≤ μ → μ ≤ 1 → ∀ (φ : SpaceTime → ℝ)
      (W : SpaceTime → SoundState) (V : ℕ → SoundProfile) (t : ℝ) (p : Space × ℝ),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let y (p : Space × ℝ) := ((t,p.1),p.2)
    let w (p : Space × ℝ) := W (t,p.1)
    let D (p : Space × ℝ) := fderivWithin ℝ W S (t,p.1)
    let m (p : Space × ℝ) := fderivWithin ℝ φ S (t,p.1)
    SeedPointFirstBound w p (X^q) → SeedPointFirstBound D p (X^q) →
    SeedPointFirstBound m p (X^q) →
    (∀ j ∈ Finset.Icc 1 N, SeedPointFirstBound (V j ∘ y) p (μ*X^q) ∧
      SeedPointFirstBound (fun z => fderivWithin ℝ (V j) Ω (y z)) p (μ*X^q)) →
    ∀ i : ℕ, SeedPointFirstBound (fun z => soundProfileCoefficientWithin S N i W φ V (y z)) p (μ*X^k) := by
  let J := Finset.Icc 1 N
  let pairs := J ×ˢ J
  let S₀ : SoundState →L[ℝ] SoundJet →L[ℝ] SoundState := soundSpaceOperator.toContinuousBilinearMap
  let slow := (compL ℝ SpaceTime (SpaceTime × ℝ) SoundState).flip (inl ℝ SpaceTime ℝ)
  let time := apply ℝ SoundState ((1,0):SpaceTime)
  let angle := apply ℝ SoundState ((0,1):SpaceTime × ℝ)
  let fast : (SpaceTime →L[ℝ] ℝ) →L[ℝ] SoundState →L[ℝ] SoundJet := smulRightL ℝ SpaceTime SoundState
  let op := seedBilinearNorm SoundState SoundJet SoundState S₀
  let right := seedBilinearNorm (SpaceTime →L[ℝ] ℝ) SoundState SoundJet fast
  have op₀ : 0 ≤ op := seedBilinearNorm_nonneg SoundState SoundJet SoundState S₀
  have right₀ : 0 ≤ right := seedBilinearNorm_nonneg (SpaceTime →L[ℝ] ℝ) SoundState SoundJet fast
  let w (X : ℝ) := X^q
  let u (X : ℝ) := ‖slow‖*w X
  let v (X : ℝ) := (2*right*w X)*(‖angle‖*w X)
  let a (X : ℝ) := ‖time‖*u X+2*op*w X*u X+2*op*w X*w X
  let b (X : ℝ) := ‖time‖*v X+2*op*w X*v X
  let c (X : ℝ) := 2*op*w X*u X
  let d (X : ℝ) := 2*op*w X*v X
  let price (X : ℝ) := (J.card:ℝ)*a X+(J.card:ℝ)*b X+(pairs.card:ℝ)*c X+(pairs.card:ℝ)*d X
  have poly : HasSeedScalePowerBound price := by
    dsimp only [price,a,b,c,d,u,v,w]
    repeat' first | apply HasSeedScalePowerBound.add | apply HasSeedScalePowerBound.mul
                  | exact HasSeedScalePowerBound.const _ | exact HasSeedScalePowerBound.coordinate.pow _
  obtain ⟨k,hk⟩ := poly
  refine ⟨k,?_⟩
  intro X μ T hx hm hu φ W V t p S Ω y w₀ D m bg dW mφ profiles i
  have wx : 0 ≤ w X := pow_nonneg (zero_lt_two.trans_le hx).le _
  let U (j : ℕ) := V j ∘ y
  let DV (j : ℕ) (z : Space × ℝ) := fderivWithin ℝ (V j) Ω (y z)
  let A (j : ℕ) (z : Space × ℝ) := slow (DV j z)
  let F (j : ℕ) (z : Space × ℝ) := fast (m z) (angle (DV j z))
  have sl (j : ℕ) (hj : j ∈ J) : SeedPointFirstBound (A j) p (μ*u X) :=
    ((profiles j hj).2.map slow).mono (by dsimp only [u,w]; apply le_of_eq; ring)
  have fa (j : ℕ) (hj : j ∈ J) : SeedPointFirstBound (F j) p (μ*v X) :=
    (mφ.bilinear ((profiles j hj).2.map angle) fast).mono (by dsimp only [v,w,right,seedBilinearNorm]; apply le_of_eq; ring)
  have weak (j : ℕ) (hj : j ∈ J) : SeedPointFirstBound (U j) p (w X) :=
    (profiles j hj).1.mono (mul_le_of_le_one_left wx hu)
  let P (j : ℕ) (z : Space × ℝ) := soundJetResidual (w₀ z) (A j z)+S₀ (U j z) (D z)
  let P' (j : ℕ) (z : Space × ℝ) := time (F j z)+S₀ (w₀ z) (F j z)
  let L (ij : ℕ × ℕ) (z : Space × ℝ) := S₀ (U ij.1 z) (A ij.2 z)
  let H (ij : ℕ × ℕ) (z : Space × ℝ) := S₀ (U ij.1 z) (F ij.2 z)
  have pp (j : ℕ) (hj : j ∈ J) : SeedPointFirstBound (P j) p (μ*a X) :=
    ((((sl j hj).map time).add (bg.bilinear (sl j hj) S₀)).add ((profiles j hj).1.bilinear dW S₀)).mono (by
      dsimp only [a,u,w,op,seedBilinearNorm]; apply le_of_eq; ring)
  have pp' (j : ℕ) (hj : j ∈ J) : SeedPointFirstBound (P' j) p (μ*b X) :=
    (((fa j hj).map time).add (bg.bilinear (fa j hj) S₀)).mono (by dsimp only [b,v,w,op,right,seedBilinearNorm]; apply le_of_eq; ring)
  have ll (ij : ℕ × ℕ) (h : ij ∈ pairs) : SeedPointFirstBound (L ij) p (μ*c X) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    exact ((weak _ h₁).bilinear (sl _ h₂) S₀).mono (by dsimp only [c,u,w,op,seedBilinearNorm]; apply le_of_eq; ring)
  have hh (ij : ℕ × ℕ) (h : ij ∈ pairs) : SeedPointFirstBound (H ij) p (μ*d X) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    exact ((weak _ h₁).bilinear (fa _ h₂) S₀).mono (by dsimp only [d,v,w,op,right,seedBilinearNorm]; apply le_of_eq; ring)
  have A₀ : 0 ≤ μ*a X := by dsimp only [a,u]; positivity
  have B₀ : 0 ≤ μ*b X := by dsimp only [b,v]; positivity
  have C₀ : 0 ≤ μ*c X := by dsimp only [c,u]; positivity
  have D₀ : 0 ≤ μ*d X := by dsimp only [d,v]; positivity
  have sub (j : ℕ) : profileLevelPairs 1 N j ⊆ pairs := Finset.filter_subset ..
  have sums := (((SeedPointFirstBound.sum_subset (Finset.filter_subset (fun j => j=i) J)
    (fun j hj => pp j (Finset.mem_filter.mp hj).1) A₀).add
    (SeedPointFirstBound.sum_subset (Finset.filter_subset (fun j => j-1=i) J)
    (fun j hj => pp' j (Finset.mem_filter.mp hj).1) B₀)).add
    (SeedPointFirstBound.sum_subset (sub i) (fun j hj => ll j (sub i hj)) C₀)).add
    (SeedPointFirstBound.sum_subset (sub (i+1)) (fun j hj => hh j (sub (i+1) hj)) D₀)
  apply sums.mono
  calc
    _ = μ*price X := by dsimp only [price]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hk X hx)) hm

end ChaplyginBlowup.Seed
