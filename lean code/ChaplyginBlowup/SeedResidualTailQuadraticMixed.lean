import ChaplyginBlowup.SeedPeriodicKnownForceMixedSum
import ChaplyginBlowup.SeedPeriodicFastProductMixed
import ChaplyginBlowup.SeedCompletedSourceFactorSlices

/-! The quadratic part of each uncancelled residual coefficient uses
all profiles through the same cutoff. The fast sum includes pairs with
a first profile, including at the very first uncancelled coefficient. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def residualTailQuadraticWithin (S : Set SpaceTime) (N k : ℕ)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) : SoundProfile :=
  fun y =>
    (∑ p ∈ profileLevelPairs 1 N k, ∑ h : Fin 3,
      profileFastProduct (axis h) (V p.1 y)
        (fderiv ℝ (fun x => V p.2 ((y.1.1,x),y.2)) y.1.2 (axis h)))+
    ∑ p ∈ profileLevelPairs 1 N (k+1),
      profileFastProduct (m y.1) (V p.1 y)
        (fderivWithin ℝ (V p.2) (S ×ˢ (univ : Set ℝ)) y (0,1))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
private theorem residual_tail_quadratic_sum {T R : ℝ} (hT : 0 < T)
    (N k : ℕ) (m : SpaceTime → Space) (V : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ)
    (A : ℕ × ℕ → Fin 3 → ℝ) (B : ℕ × ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let I := profileLevelPairs 1 N k
    let H := profileLevelPairs 1 N (k+1)
    let J (a : ℕ) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => V a ((y.1.1,x),y.2)) y.1.2
    let slow (p : ℕ × ℕ) (h : Fin 3) (y : SpaceTime × ℝ) :=
      profileFastProduct (axis h) (V p.1 y) (J p.2 y (axis h))
    let fast (p : ℕ × ℕ) (y : SpaceTime × ℝ) :=
      profileFastProduct (m y.1) (V p.1 y) (fderivWithin ℝ (V p.2) Ω y (0,1))
    ContDiffOn ℝ ∞ m S → (∀ a ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V a) Ω) →
    (∀ p ∈ I, ∀ h, SpatialGevreyL2 (profileTimeAngleSlice T (slow p h) t i j θ) (A p h) R) →
    (∀ p ∈ H, SpatialGevreyL2 (profileTimeAngleSlice T (fast p) t i j θ) (B p) R) →
    ContDiffOn ℝ ∞ (residualTailQuadraticWithin S N k m V) Ω ∧
    SpatialGevreyL2 (profileTimeAngleSlice T (residualTailQuadraticWithin S N k m V) t i j θ)
      ((∑ p ∈ I, ∑ h : Fin 3, A p h)+∑ p ∈ H, B p) R := by
  intro S Ω I H J slow fast sm reg slowBound fastBound
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  have indices {lo d : ℕ} (pos : 1 ≤ lo) {p : ℕ × ℕ} (mem : p ∈ profileLevelPairs lo N d) :
      p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N := by
    obtain ⟨left,right⟩ := Finset.mem_product.mp (Finset.mem_filter.mp mem).1
    obtain ⟨ll,lr⟩ := Finset.mem_Icc.mp left
    obtain ⟨rl,rr⟩ := Finset.mem_Icc.mp right
    exact ⟨Finset.mem_Icc.mpr ⟨pos.trans ll,lr⟩,Finset.mem_Icc.mpr ⟨pos.trans rl,rr⟩⟩
  have product {a : SpaceTime × ℝ → Space} {u v : SoundProfile}
      (sa : ContDiffOn ℝ ∞ a Ω) (su : ContDiffOn ℝ ∞ u Ω) (sv : ContDiffOn ℝ ∞ v Ω) :
      ContDiffOn ℝ ∞ (fun y => profileFastProduct (a y) (u y) (v y)) Ω := by
    change ContDiffOn ℝ ∞ (fun y => (periodicFastProductForm (u y) (v y)) (a y)) Ω
    exact ((periodicFastProductForm.contDiff.comp_contDiffOn su).clm_apply sv).clm_apply sa
  have slowSmooth (p : ℕ × ℕ) (hp : p ∈ I) (h : Fin 3) : ContDiffOn ℝ ∞ (slow p h) Ω := by
    obtain ⟨l,r⟩ := indices (lo := 1) le_rfl hp
    have sJ : ContDiffOn ℝ ∞ (J p.2) Ω :=
      (((reg p.2 r).fderivWithin ho (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
        (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) ((reg p.2 r).differentiableOn (by simp)))
    exact product contDiffOn_const (reg p.1 l) (sJ.clm_apply (contDiffOn_const (c := axis h)))
  have fastSmooth (p : ℕ × ℕ) (hp : p ∈ H) : ContDiffOn ℝ ∞ (fast p) Ω := by
    obtain ⟨l,r⟩ := indices (lo := 1) le_rfl hp
    exact product (sm.comp contDiff_fst.contDiffOn (fun _ hy => hy.1)) (reg p.1 l)
      (((reg p.2 r).fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ))))
  let S₀ (p : ℕ × ℕ) (y : SpaceTime × ℝ) := ∑ h : Fin 3, slow p h y
  have s₀ (p : ℕ × ℕ) (hp : p ∈ I) : ContDiffOn ℝ ∞ (S₀ p) Ω :=
    ContDiffOn.sum (fun h (_ : h ∈ (Finset.univ : Finset (Fin 3))) => slowSmooth p hp h)
  have sBound (p : ℕ × ℕ) (hp : p ∈ I) : SpatialGevreyL2
      (profileTimeAngleSlice T (S₀ p) t i j θ) (∑ h : Fin 3, A p h) R :=
    profileTimeAngleSlice_finset_sum hT Finset.univ (slow p) (A p) t i j θ
      (fun h _ => slowSmooth p hp h) (fun h _ => slowBound p hp h)
  have gs := profileTimeAngleSlice_finset_sum hT I S₀ (fun p => ∑ h : Fin 3, A p h) t i j θ s₀ sBound
  have gf := profileTimeAngleSlice_finset_sum hT H fast B t i j θ fastSmooth fastBound
  refine ⟨(ContDiffOn.sum s₀).add (ContDiffOn.sum fastSmooth),?_⟩
  exact (closed_profile_mixed_add_sub hT t (List.replicate i ((1,0):SpaceTime))
    (List.replicate j ((0,1):SpaceTime × ℝ)) θ (fun y => ∑ p ∈ I, S₀ p y)
    (fun y => ∑ p ∈ H, fast p y) (ContDiffOn.sum s₀) (ContDiffOn.sum fastSmooth) gs gf).1

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem residual_tail_quadratic_mixed {T X μ M Rm : ℝ}
    (hT : 0 < T) (hx : 0 ≤ X) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hM : 0 ≤ M) (hm : 0 ≤ Rm)
    (b q N k : ℕ) (V : ℕ → SoundProfile) (m : SpaceTime → Space)
    (t : Icc (0:ℝ) T) (i : ℕ) (hi : i ≤ b) (j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z := X^q
    let D := 4*(4*Z)
    let R := max D Rm
    let A := (‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖)*Z
    let B := D*A
    let W (k : ℕ) := D^k*(k.factorial:ℝ)^2
    let slow (h : Fin 3) := 3*((2:ℝ)^i*‖profileFastProductAtNormal (axis h)‖*A*B)
    let fast := (2:ℝ)^i*(periodicEvaluationNorm*M*(3*((2:ℝ)^i*periodicFastProductNorm*A*B)))
    let cost := (∑ _p ∈ profileLevelPairs 1 N k, ∑ h : Fin 3, slow h)+
      ∑ _p ∈ profileLevelPairs 1 N (k+1), fast
    ContDiffOn ℝ ∞ m S → (∀ p ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V p) Ω) →
    (∀ p ∈ Finset.Icc 1 N, CompletedProfileMixedGrades T X μ b q (V p)) →
    (∀ k ≤ i, SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate k ((1,0):SpaceTime)) m (t,x)) M Rm) →
    ContDiffOn ℝ ∞ (residualTailQuadraticWithin S N k m V) Ω ∧
    SpatialGevreyL2 (profileTimeAngleSlice T (residualTailQuadraticWithin S N k m V) t i j θ)
      (cost*W j*μ^2) (2*(2*R)) := by
  intro S Ω Z D R A B W slow fast cost sm reg grades normal
  let J (p : ℕ) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => V p ((y.1.1,x),y.2)) y.1.2
  let ang (p : ℕ) (y : SpaceTime × ℝ) := fderivWithin ℝ (V p) Ω y (0,1)
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have ho : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have d₀ : 0 ≤ D := by dsimp only [D]; positivity
  have r₀ : 0 ≤ R := d₀.trans (le_max_left _ _)
  have a₀ : 0 ≤ A := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) z₀
  have b₀ : 0 ≤ B := mul_nonneg d₀ a₀
  have w₀ (l : ℕ) : 0 ≤ W l := mul_nonneg (pow_nonneg d₀ _) (sq_nonneg _)
  have factors (p : ℕ) (hp : p ∈ Finset.Icc 1 N) (k : ℕ) (hk : k ≤ i) (l : ℕ) :=
    (grades p hp).source_factor_slices hT hx hμ hu t k (hk.trans hi) l θ (reg p hp)
  have left (p : ℕ) (hp : p ∈ Finset.Icc 1 N) (l k : ℕ) (hk : k ≤ i) :
      SpatialGevreySup (profileTimeAngleSlice T (V p) t k l θ) ((A*μ)*W l) R :=
    spatialGevreySup_mono (mul_nonneg (mul_nonneg a₀ hμ) (w₀ l)) d₀ le_rfl (le_max_left _ _)
      (factors p hp k hk l).1
  have right {u : Space → SoundState} (l : ℕ) (h : SpatialGevreyL2 u ((B*μ)*W l) D) :
      SpatialGevreyL2 u ((B*μ)*W l) R :=
    spatialGevreyL2_mono (mul_nonneg (mul_nonneg b₀ hμ) (w₀ l)) d₀ le_rfl (le_max_left _ _) h
  have pair {lo d : ℕ} (base : 1 ≤ lo) {p : ℕ × ℕ} (hp : p ∈ profileLevelPairs lo N d) :
      p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N := by
    obtain ⟨lp,rp⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨Finset.mem_Icc.mpr ⟨base.trans (Finset.mem_Icc.mp lp).1,(Finset.mem_Icc.mp lp).2⟩,
      Finset.mem_Icc.mpr ⟨base.trans (Finset.mem_Icc.mp rp).1,(Finset.mem_Icc.mp rp).2⟩⟩
  have sumEstimate := residual_tail_quadratic_sum (R := 2*(2*R)) hT N k m V t i j θ
    (fun _ h => slow h*W j*μ^2) (fun _ => fast*W j*μ^2) sm reg
  have total := sumEstimate (fun p hp h => by
    obtain ⟨lp,rp⟩ := pair (lo := 1) le_rfl hp
    have regular : ContDiffOn ℝ ∞ (J p.2) Ω :=
      (((reg p.2 rp).fderivWithin ho (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
        (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) ((reg p.2 rp).differentiableOn (by simp)))
    let op := profileFastProductAtNormal (axis h)
    have estimate := uniform_angular_time_product op hT r₀ d₀ (mul_nonneg a₀ hμ) (mul_nonneg b₀ hμ)
      i j t θ (V p.1) (fun y => J p.2 y (axis h)) (reg p.1 lp)
      (regular.clm_apply (contDiffOn_const (c := axis h)))
      (fun l _ k hk => left p.1 lp l k hk) (fun l _ k hk => right l ((factors p.2 rp k hk l).2.1 h))
    have amount : 3*((2:ℝ)^i*‖op‖*(A*μ)*(B*μ))*W j = slow h*W j*μ^2 := by
      dsimp only [slow,op]; ring
    rw [amount] at estimate
    have s₀ : 0 ≤ slow h := by dsimp only [slow]; positivity
    exact spatialGevreyL2_mono (mul_nonneg (mul_nonneg s₀ (w₀ j)) (sq_nonneg μ))
      (mul_nonneg (by norm_num) r₀) le_rfl (by linarith only [r₀]) estimate)
    (fun p hp => by
      obtain ⟨lp,rp⟩ := pair (lo := 1) le_rfl hp
      have regular : ContDiffOn ℝ ∞ (ang p.2) Ω :=
        ((reg p.2 rp).fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))
      have estimate := periodic_fast_product_mixed hT r₀ d₀ hM (mul_nonneg a₀ hμ) (mul_nonneg b₀ hμ)
        t i j θ m (V p.1) (ang p.2) sm (reg p.1 lp) regular
        (fun k hk => spatialGevreySup_mono hM hm le_rfl (le_max_right _ _) (normal k hk))
        (fun l _ k hk => left p.1 lp l k hk) (fun l _ k hk => right l (factors p.2 rp k hk l).2.2)
      have amount : (2:ℝ)^i*(periodicEvaluationNorm*M*((3*((2:ℝ)^i*periodicFastProductNorm*(A*μ)*(B*μ)))*W j)) =
          fast*W j*μ^2 := by dsimp only [fast]; ring
      rw [amount] at estimate
      exact estimate)
  exact ⟨total.1,by simpa only [cost,add_mul,Finset.sum_mul] using total.2⟩

end ChaplyginBlowup.Seed
