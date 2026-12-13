import ChaplyginBlowup.SeedSlowProfilePositiveTime
import ChaplyginBlowup.SeedMeanTimeSourceInputs
import ChaplyginBlowup.SoundProfileSlabRemainder

/-! The two finite sums and the extra longitudinal term in the integrand
of the actual mean equation have a common cubic positive-time estimate. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

def meanProfileTimeBudget (k n : ℕ) (H : ℝ) : ℝ :=
  (3*((profileLevelPairs 1 (k-1) k).card:ℝ)+((profileLevelPairs 2 (k-1) (k+1)).card:ℝ)+1)*fastProfileTimeBudget n H

set_option maxHeartbeats 1400000 in
theorem meanProfileIntegrand_positive_time (k n : ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    {H T R μ : ℝ} (hH : 1 ≤ H) (hT : 0 < T) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (t : Icc (0:ℝ) T) (θ : ℝ) (m : SpaceTime → Space) (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let l := List.replicate n ((1,0):SpaceTime)
    let F (z : SpaceTime) := meanProfileIntegrandWithin S k m V (z,θ)
    ContDiffOn ℝ ∞ m S → (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    MeanSourceTimeInputs T μ H R k n t m V θ →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (F z).fst) (t,x))
      (meanProfileTimeBudget k n H*μ^3) (2*(2*R)) ∧
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (F z).snd) (t,x))
      (meanProfileTimeBudget k n H*μ^3) (2*(2*R)) := by
  intro S l F hm reg lo
  let Ω := S ×ˢ (univ : Set ℝ)
  let P := profileLevelPairs 1 (k-1) k
  let Q := profileLevelPairs 2 (k-1) (k+1)
  let U (j : ℕ) (z : SpaceTime) := V j (z,θ)
  let D (j : ℕ) (z : SpaceTime) := fderivWithin ℝ (V j) Ω (z,θ)
  let J (j : ℕ) (z : SpaceTime) := (D j z).comp (inl ℝ SpaceTime ℝ)
  let W (j : ℕ) (z : SpaceTime) := D j z (0,1)
  let a (q : ℕ × ℕ) (z : SpaceTime) := soundSpaceOperator (U q.1 z) (J q.2 z)
  let b (q : ℕ × ℕ) (z : SpaceTime) := profileFastProduct (m z) (U q.1 z) (W q.2 z)
  let extra (z : SpaceTime) := ⟪m z,(U k z).fst⟫_ℝ • (W 1 z).fst
  let known (z : SpaceTime) := (∑ q ∈ P, a q z)+(∑ q ∈ Q,b q z)
  let C := fastProfileTimeBudget n H
  let B := C*μ^3
  let radius := 2*(2*R)
  have hH₀ := zero_le_one.trans hH
  have hC : 0 ≤ C := (profileFastProduct_positive_time n hn hH₀).1
  have hB : 0 ≤ B := mul_nonneg hC (pow_nonneg hμ _)
  have hr : 0 ≤ radius := by dsimp only [radius]; positivity
  have uniq : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : SpaceTime × ℝ → E}
      (hg : ContDiffOn ℝ ∞ g Ω) : ContDiffOn ℝ ∞ (fun z => g (z,θ)) S :=
    hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,mem_univ θ⟩)
  have su (j) (hj : j ∈ Finset.Icc 1 k) : ContDiffOn ℝ ∞ (U j) S := slice (reg j hj)
  have sd (j) (hj : j ∈ Finset.Icc 1 k) : ContDiffOn ℝ ∞ (D j) S :=
    slice ((reg j hj).fderivWithin uniq (m := ∞) (by simp))
  have sw (j) (hj : j ∈ Finset.Icc 1 k) : ContDiffOn ℝ ∞ (W j) S := (sd j hj).clm_apply contDiffOn_const
  have ix {i v : ℕ} {q : ℕ × ℕ} (hi : 1 ≤ i) (hq : q ∈ profileLevelPairs i (k-1) v) :
      i ≤ q.1 ∧ q.1 < k ∧ i ≤ q.2 ∧ q.2 < k := by
    simp only [profileLevelPairs,mem_filter,mem_product,Finset.mem_Icc] at hq
    omega
  have jetsA (q) (hq : q ∈ P) : ContDiffOn ℝ ∞ (a q) S ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (a q z).fst) (t,x)) (3*B) radius ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (a q z).snd) (t,x)) (3*B) radius := by
    obtain ⟨i,ik,j,jk⟩ := ix (i := 1) le_rfl hq
    have u := su q.1 (Finset.mem_Icc.mpr ⟨i,ik.le⟩)
    have dj : ContDiffOn ℝ ∞ (J q.2) S :=
      (sd q.2 (Finset.mem_Icc.mpr ⟨j,jk.le⟩)).clm_comp contDiffOn_const
    refine ⟨soundSpace_contDiffOn u dj,slowProfile_positive_time n hn hH hT hμ hμ₁ hR t (U q.1) (J q.2)
      u (fun i => dj.clm_apply contDiffOn_const) ?_⟩
    intro r hr
    have gi := (lo r hr).2.1 q.1 i ik
    have gj := (lo r hr).2.1 q.2 j jk
    exact ⟨gi.1,gi.2.1,gj.2.2.1⟩
  have jetsB (q) (hq : q ∈ Q) : ContDiffOn ℝ ∞ (b q) S ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (b q z).fst) (t,x)) B radius ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (b q z).snd) (t,x)) B radius := by
    obtain ⟨i,ik,j,jk⟩ := ix (i := 2) (by decide) hq
    have i' : 1 ≤ q.1 := by omega
    have j' : 1 ≤ q.2 := by omega
    have u := su q.1 (Finset.mem_Icc.mpr ⟨i',ik.le⟩)
    have w := sw q.2 (Finset.mem_Icc.mpr ⟨j',jk.le⟩)
    refine ⟨((hm.inner ℝ u.fst).smul w).sub (u.snd.smul ((w.snd.smul hm).prodMk (hm.inner ℝ w.fst))),?_⟩
    apply (profileFastProduct_positive_time n hn hH₀).2 hT hR hμ hμ₁ t m (U q.1) (W q.2) hm u w
    intro r hr
    have g := lo r hr
    have gi := g.2.1 q.1 i' ik
    have gj := (g.2.1 q.2 j' jk).2.2.2 j
    exact ⟨g.1,gi.1,gi.2.1,gj⟩
  let D₀ := ((P.card:ℝ)*3+(Q.card:ℝ))*B
  have sums {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (π : SoundState →L[ℝ] E)
      (ga : ∀ q ∈ P, SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => π (a q z)) (t,x)) (3*B) radius)
      (gb : ∀ q ∈ Q, SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => π (b q z)) (t,x)) B radius) :
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => π (known z)) (t,x)) D₀ radius := by
    have sa (q) (hq : q ∈ P) := π.contDiff.comp_contDiffOn (jetsA q hq).1
    have sb (q) (hq : q ∈ Q) := π.contDiff.comp_contDiffOn (jetsB q hq).1
    have gA := closedWord_sum_spatial_grade hT t l P (fun q z => π (a q z)) (fun _ => 3*B) sa ga
    have gB := closedWord_sum_spatial_grade hT t l Q (fun q z => π (b q z)) (fun _ => B) sb gb
    have bound := closedWord_add_spatial_grade hT t l _ _ (ContDiffOn.sum sa) (ContDiffOn.sum sb) gA gB
    have form (z) : π (known z) = (∑ q ∈ P,π (a q z))+(∑ q ∈ Q,π (b q z)) := by simp only [known,map_add,map_sum]
    simp_rw [form]
    have mass : (∑ _q ∈ P, 3*B)+(∑ _q ∈ Q, B) = D₀ := by
      simp only [sum_const,nsmul_eq_mul,D₀]
      ring
    rw [← mass]
    exact bound
  have kv := sums (fst ℝ Space ℝ) (fun q h => (jetsA q h).2.1) (fun q h => (jetsB q h).2.1)
  have ks := sums (snd ℝ Space ℝ) (fun q h => (jetsA q h).2.2) (fun q h => (jetsB q h).2.2)
  have kreg : ContDiffOn ℝ ∞ known S :=
    (ContDiffOn.sum (fun q hq => (jetsA q hq).1)).add (ContDiffOn.sum (fun q hq => (jetsB q hq).1))
  have hu := (su k (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)).fst
  have hw := (sw 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).fst
  have hExtra : ContDiffOn ℝ ∞ extra S := (hm.inner ℝ hu).smul hw
  have ge := fastMeanVelocity_positive_time hT hR hH₀ hμ hμ₁ n hn t m (fun z => (U k z).fst)
    (fun z => (W 1 z).fst) hm hu hw (fun r hr => (lo r hr).1) (fun r hr => (lo r hr).2.2.1)
    (fun r hr => (lo r hr).2.2.2)
  let A := (2:ℝ)^n*‖lsmul ℝ ℝ (E := Space)‖*(max H ((2:ℝ)^n*‖innerSL ℝ (E := Space)‖*H^2))^2
  have ac : A ≤ C := by
    dsimp only [C,fastProfileTimeBudget,A]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  have raw : ∀ z, F z = known z+(extra z,0) := fun _ => rfl
  have cap : D₀+B = meanProfileTimeBudget k n H*μ^3 := by dsimp only [D₀,meanProfileTimeBudget,P,Q,B,C]; ring
  have Dnon : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  constructor
  · have full := closedWord_add_spatial_grade hT t l (fun z => (known z).fst) extra kreg.fst hExtra kv
      (spatialGevreyL2_mono (by dsimp only [A]; positivity) hr (mul_le_mul_of_nonneg_right ac (pow_nonneg hμ _)) le_rfl ge)
    simp_rw [raw,Prod.fst_add]
    rw [← cap]
    exact full
  · simp_rw [raw,Prod.snd_add,add_zero]
    exact spatialGevreyL2_mono Dnon hr ((le_add_of_nonneg_right hB).trans_eq cap) le_rfl ks

end ChaplyginBlowup.Seed
