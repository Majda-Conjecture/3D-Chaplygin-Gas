import ChaplyginBlowup.SeedTransverseMixedFastAdvection
import ChaplyginBlowup.SeedSecondProfileAngleAverage
import ChaplyginBlowup.SeedMeanIntegrandPositiveTime

/-! At the second level the actual unaveraged source consists of the
self-advection of the first velocity and the fast product with the incoming
second velocity. The leading scalar is identically zero. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem second_integrand_velocity_closed {T : ℝ} (hT : 0 < T) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let a (e : SpaceTime × ℝ) := (V 1 e).fst
    let J (e : SpaceTime × ℝ) := fderiv ℝ (fun x => a ((e.1.1,x),e.2)) e.1.2
    let fast (e : SpaceTime × ℝ) := ⟪m e.1,(V 2 e).fst⟫_ℝ • ((fderivWithin ℝ (V 1) Ω e) (0,1)).fst
    ContDiffOn ℝ ∞ (V 1) Ω → (∀ e ∈ Ω, (V 1 e).snd = 0) →
    EqOn (fun e => (meanProfileIntegrandWithin S 2 m V e).fst) (fun e => J e (a e)+fast e) Ω := by
  intro S Ω a J fast sV silent e he
  have slow : profileLevelPairs 1 (2-1) 2 = {(1,1)} := by decide
  have empty : profileLevelPairs 2 (2-1) (2+1) = ∅ := by decide
  have ho : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have jac := profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (sV.fst.differentiableOn (by simp)) e he
  have dir := orderedDerivativeWithin_map ho sV (fst ℝ Space ℝ) [(((0,a e):SpaceTime),0)] he
  simp only [meanProfileIntegrandWithin,slow,empty,sum_singleton,sum_empty,add_zero,Prod.fst_add]
  apply congrArg (fun y => y + fast e)
  change ((fderivWithin ℝ (V 1) Ω e) ((0,a e),0)).fst - (V 1 e).snd • _ = J e (a e)
  rw [silent e he,zero_smul,sub_zero]
  change _ = fderiv ℝ (fun x => (V 1 ((e.1.1,x),e.2)).fst) e.1.2 (a e)
  rw [jac]
  exact dir.symm

theorem second_integrand_velocity_mixed_grade {T R D A B M μ : ℝ} (hT : 0 < T)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hμ : 0 ≤ μ)
    (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ) (m : SpaceTime → Space) (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (n : ℕ) := List.replicate n ((0,1):SpaceTime × ℝ)
    let W (n : ℕ) := D^n*(n.factorial:ℝ)^2
    let jet (k n h : ℕ) (x : Space) := orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α n) (fun e => (V h e).fst) (z,θ)) (t,x)
    let E := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
    let P := (lsmul ℝ ℝ (E := Space)).flip
    let I := innerSL ℝ (E := Space)
    let Cslow := 3*((2:ℝ)^i*‖E‖*(12*R*A)*B)*W j
    let Cfast := 3*((2:ℝ)^i*‖P‖*A*((2:ℝ)^i*(‖I‖*M*B)))*W j
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ (V 1) Ω → ContDiffOn ℝ ∞ (V 2) Ω →
    (∀ e ∈ Ω, (V 1 e).snd = 0) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) M R) →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreySup (jet k n 1) ((A*μ)*W n) R ∧
      SpatialGevreyL2 (jet k n 1) ((B*μ)*W n) R ∧ SpatialGevreyL2 (jet k n 2) ((B*μ)*W n) R ∧
      SpatialGevreySup (jet k (n+1) 1) ((A*μ)*W n) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω (α j)
      (fun e => (meanProfileIntegrandWithin S 2 m V e).fst) (z,θ)) (t,x)) ((Cslow+Cfast)*μ^2) (2*(4*R)) := by
  intro S Ω d α W jet E P I Cslow Cfast sm s1 s2 silent normals rates
  let a (e : SpaceTime × ℝ) := (V 1 e).fst
  let J (e : SpaceTime × ℝ) := fderiv ℝ (fun x => a ((e.1.1,x),e.2)) e.1.2
  let slow (e : SpaceTime × ℝ) := J e (a e)
  let fast (e : SpaceTime × ℝ) := ⟪m e.1,(V 2 e).fst⟫_ℝ • ((fderivWithin ℝ (V 1) Ω e) (0,1)).fst
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have sJ : ContDiffOn ℝ ∞ J Ω :=
    ((s1.fst.fderivWithin ho (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
      (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (s1.fst.differentiableOn (by simp)))
  have ss : ContDiffOn ℝ ∞ slow Ω := sJ.clm_apply s1.fst
  have sf : ContDiffOn ℝ ∞ fast Ω := ((sm.comp contDiff_fst.contDiffOn (fun _ h => h.1)).inner ℝ s2.fst).smul
    (((s1.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst)
  let slice (H : SpaceTime × ℝ → Space) (z : SpaceTime) := orderedDerivativeWithin Ω (α j) H (z,θ)
  have smooth {H : SpaceTime × ℝ → Space} (sH : ContDiffOn ℝ ∞ H Ω) : ContDiffOn ℝ ∞ (slice H) S :=
    (orderedDerivativeWithin_contDiffOn ho sH (α j)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz => ⟨hz,mem_univ θ⟩)
  have slowGrade := transverse_advection_mixed_grade hT hR hD hA hB hμ i j t θ a a s1.fst s1.fst
    (fun n hn k hk => ⟨(rates n hn k hk).1,(rates n hn k hk).2.1⟩)
  have fastGrade := transverse_incoming_fast_mixed_grade hT hR hD hA hB hM hμ i j t θ m
    (fun e => (V 2 e).fst) (V 1) sm s2.fst s1 normals
    (fun n hn k hk => ⟨(rates n hn k hk).2.2.1,(rates n hn k hk).2.2.2⟩)
  have wj : 0 ≤ W j := mul_nonneg (pow_nonneg hD _) (sq_nonneg _)
  have cf : 0 ≤ Cfast := by dsimp only [Cfast]; positivity
  have raised := spatialGevreyL2_mono (mul_nonneg cf (sq_nonneg μ)) (by positivity : 0 ≤ 2*(2*R)) le_rfl
    (show 2*(2*R) ≤ 2*(4*R) by linarith only [hR]) fastGrade
  have read : EqOn (slice (fun e => (meanProfileIntegrandWithin S 2 m V e).fst))
      (fun z => slice slow z+slice fast z) S := by
    intro z hz
    have here : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
    have eq : EqOn (fun e => (meanProfileIntegrandWithin S 2 m V e).fst) (slow+fast) Ω :=
      second_integrand_velocity_closed hT m V s1 silent
    exact (orderedDerivativeWithin_congr_eqOn eq (α j) here).trans (orderedDerivativeWithin_add_eq ho ss sf (α j) here)
  rw [funext fun x : Space => orderedDerivativeWithin_congr_eqOn read (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩),add_mul]
  exact closedWord_add_spatial_grade hT t (d i) (slice slow) (slice fast) (smooth ss) (smooth sf) slowGrade raised

end ChaplyginBlowup.Seed
