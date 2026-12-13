import ChaplyginBlowup.SeedPeriodicKnownForceOnSlab
import ChaplyginBlowup.SeedPeriodicSourceSliceSum
import ChaplyginBlowup.SeedPeriodicFastProductForm
import ChaplyginBlowup.SeedClosedMixedSliceSum

/-! Sum the actual lower-order terms of the unaveraged force. The slow
sum uses its three physical space directions and the fast sum uses the
angle derivative of the second factor. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem periodic_known_force_mixed_sum {T R : ℝ} (hT : 0 < T)
    (n : ℕ) (m : SpaceTime → Space) (V : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ)
    (A : ℕ × ℕ → Fin 3 → ℝ) (B : ℕ × ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let I := profileLevelPairs 1 (n-1) n
    let H := profileLevelPairs 2 (n-1) (n+1)
    let J (k : ℕ) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => V k ((y.1.1,x),y.2)) y.1.2
    let slow (p : ℕ × ℕ) (h : Fin 3) (y : SpaceTime × ℝ) :=
      profileFastProduct (axis h) (V p.1 y) (J p.2 y (axis h))
    let fast (p : ℕ × ℕ) (y : SpaceTime × ℝ) :=
      profileFastProduct (m y.1) (V p.1 y) (fderivWithin ℝ (V p.2) Ω y (0,1))
    ContDiffOn ℝ ∞ m S → (∀ k ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (V k) Ω) →
    (∀ p ∈ I, ∀ h, SpatialGevreyL2 (profileTimeAngleSlice T (slow p h) t i j θ) (A p h) R) →
    (∀ p ∈ H, SpatialGevreyL2 (profileTimeAngleSlice T (fast p) t i j θ) (B p) R) →
    SpatialGevreyL2 (profileTimeAngleSlice T (profileKnownForceWithin S n m V) t i j θ)
      ((∑ p ∈ I, ∑ h : Fin 3, A p h)+∑ p ∈ H, B p) R := by
  intro S Ω I H J slow fast sm reg slowBound fastBound
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  have indices {lo d : ℕ} (pos : 1 ≤ lo) {p : ℕ × ℕ} (mem : p ∈ profileLevelPairs lo (n-1) d) :
      p.1 ∈ Finset.Icc 1 (n-1) ∧ p.2 ∈ Finset.Icc 1 (n-1) := by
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
    obtain ⟨l,r⟩ := indices (lo := 2) (by decide) hp
    exact product (sm.comp contDiff_fst.contDiffOn (fun _ hy => hy.1)) (reg p.1 l)
      (((reg p.2 r).fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ))))
  let S₀ (p : ℕ × ℕ) (y : SpaceTime × ℝ) := ∑ h : Fin 3, slow p h y
  let s (y : SpaceTime × ℝ) := ∑ p ∈ I, S₀ p y
  let f (y : SpaceTime × ℝ) := ∑ p ∈ H, fast p y
  have s₀ (p : ℕ × ℕ) (hp : p ∈ I) : ContDiffOn ℝ ∞ (S₀ p) Ω :=
    ContDiffOn.sum (fun h (_ : h ∈ (Finset.univ : Finset (Fin 3))) => slowSmooth p hp h)
  have sBound (p : ℕ × ℕ) (hp : p ∈ I) : SpatialGevreyL2
      (profileTimeAngleSlice T (S₀ p) t i j θ) (∑ h : Fin 3, A p h) R :=
    profileTimeAngleSlice_finset_sum hT Finset.univ (slow p) (A p) t i j θ
      (fun h _ => slowSmooth p hp h) (fun h _ => slowBound p hp h)
  have gs := profileTimeAngleSlice_finset_sum hT I S₀ (fun p => ∑ h : Fin 3, A p h) t i j θ s₀ sBound
  have gf := profileTimeAngleSlice_finset_sum hT H fast B t i j θ fastSmooth fastBound
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let d := List.replicate i ((1,0):SpaceTime)
  have eq : EqOn (profileKnownForceWithin S n m V) (s+f) Ω :=
    profileKnownForceWithin_coordinate_expansion n m V (fun k hk => (reg k hk).differentiableOn (by simp))
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α (profileKnownForceWithin S n m V) (z,θ))
      (fun z => orderedDerivativeWithin Ω α (s+f) (z,θ)) S :=
    fun _ hz => orderedDerivativeWithin_congr_eqOn eq α ⟨hz,mem_univ θ⟩
  have slice : profileTimeAngleSlice T (profileKnownForceWithin S n m V) t i j θ =
      profileTimeAngleSlice T (s+f) t i j θ := funext fun x =>
    orderedDerivativeWithin_congr_eqOn angle d (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [slice]
  exact (closed_profile_mixed_add_sub hT t d α θ s f (ContDiffOn.sum s₀)
    (ContDiffOn.sum fastSmooth) gs gf).1

end ChaplyginBlowup.Seed
