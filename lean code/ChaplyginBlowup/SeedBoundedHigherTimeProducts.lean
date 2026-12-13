import ChaplyginBlowup.SeedBilinearHigherTimeGrades

/-! The time-differentiated coefficients in a fast product must remain
bounded in space before multiplication by the differentiated profile. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem SpatialGevreySup.nsmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) {A R : ℝ} (hF : SpatialGevreySup f A R) (n : ℕ) :
    SpatialGevreySup (fun x => n • f x) ((n:ℝ)*A) R := by
  intro l x
  let L := (n:ℝ) • ContinuousLinearMap.id ℝ E
  have hm (y : E) : L y = n • y := by simp only [L,smul_apply,id_apply,Nat.cast_smul_eq_nsmul]
  have eq : orderedDerivative (l.map axis) (fun y => n • f y) x = (n:ℝ) • orderedDerivative (l.map axis) f x := by
    simp only [← hm]
    exact orderedDerivative_map isOpen_univ _ L hf.contDiffOn (mem_univ x)
  rw [eq,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact (mul_le_mul_of_nonneg_left (hF l x) (Nat.cast_nonneg n)).trans_eq (by ring)

theorem SpatialGevreySup.finset_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Space → E} {A : ι → ℝ} {R : ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (g : ∀ i ∈ s, SpatialGevreySup (f i) (A i) R) :
    SpatialGevreySup (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, A i) R := by
  intro l x
  rw [orderedDerivative_finset_sum isOpen_univ (l.map axis) s f (fun i hi => (hf i hi).contDiffOn) (mem_univ x)]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => g i hi l x)).trans_eq (by simp only [sum_mul]))

theorem bilinear_higher_closed_time_gevreySup {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T : ℝ} (hT : 0 < T) (n : ℕ) (t : Icc (0:ℝ) T)
    (u : SpaceTime → E) (v : SpaceTime → F) (A B : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    (∀ k ≤ n, 0 ≤ A k ∧ SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) u (t,x)) (A k) R) →
    (∀ k ≤ n, 0 ≤ B k ∧ SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (B k) R) →
    SpatialGevreySup (fun x => orderedDerivativeWithin S (d n) (fun z => P (u z) (v z)) (t,x))
      (∑ k ∈ range (n+1), (n.choose k:ℝ)*(‖P‖*A k*B (n-k))) (2*R) := by
  intro S d hu hv gu gv
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let f (k : ℕ) (x : Space) := P (orderedDerivativeWithin S (d k) u (t,x)) (orderedDerivativeWithin S (d (n-k)) v (t,x))
  have jet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {w : SpaceTime → Y}
      (hw : ContDiffOn ℝ ∞ w S) (k : ℕ) : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d k) w (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs hw (d k)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have smooth (k : ℕ) : ContDiff ℝ ∞ (f k) := (P.contDiff.comp (jet hu k)).clm_apply (jet hv (n-k))
  have each (k : ℕ) (hk : k ∈ range (n+1)) := SpatialGevreySup.bilinear P (jet hu k) (jet hv (n-k))
    (gu k (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk)).1
    (gv (n-k) (Nat.sub_le _ _)).1 hR (gu k (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk)).2
    (gv (n-k) (Nat.sub_le _ _)).2
  have eq (x : Space) : orderedDerivativeWithin S (d n) (fun z => P (u z) (v z)) (t,x) =
      ∑ k ∈ range (n+1), n.choose k • f k x := by
    have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    have h := orderedDerivativeWithin_slab_time_clm_apply hT n (P.contDiff.comp_contDiffOn hu) hv hz
    change orderedDerivativeWithin S (d n) (fun z => P (u z) (v z)) (t,x) = _ at h
    refine h.trans (sum_congr rfl (fun k _ => ?_))
    rw [orderedDerivativeWithin_map hs hu P (d k) hz]
    rfl
  simp_rw [eq]
  exact SpatialGevreySup.finset_sum (range (n+1)) (fun k _ => (smooth k).const_smul (n.choose k))
    (fun k hk => (each k hk).nsmul (smooth k) (n.choose k))

theorem bilinear_positive_time_extra_Mach_sup {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T R H μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (a b n : ℕ) (hn : 0 < n) (t : Icc (0:ℝ) T)
    (u : SpaceTime → E) (v : SpaceTime → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) := if k = 0 then 0 else 1
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) u (t,x)) (H*μ^(a+e k)) R) →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (H*μ^(b+e k)) R) →
    SpatialGevreySup (fun x => orderedDerivativeWithin S (d n) (fun z => P (u z) (v z)) (t,x))
      ((2:ℝ)^n*‖P‖*H^2*μ^(a+b+1)) (2*R) := by
  intro S d e hu hv gu gv
  have g := bilinear_higher_closed_time_gevreySup P hT n t u v (fun k => H*μ^(a+e k))
    (fun k => H*μ^(b+e k)) hR hu hv (fun k hk => ⟨by positivity,gu k hk⟩) (fun k hk => ⟨by positivity,gv k hk⟩)
  refine spatialGevreySup_mono (by positivity) (by positivity) ?_ le_rfl g
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ)*(‖P‖*H^2*μ^(a+b+1)) := by
      apply sum_le_sum
      intro k hk
      have orders : a+b+1 ≤ (a+e k)+(b+e (n-k)) := by
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [e]; split <;> split <;> omega
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ = ‖P‖*H^2*μ^((a+e k)+(b+e (n-k))) := by simp only [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ hμ₁ orders) (by positivity)
    _ = _ := by
      rw [← sum_mul]
      have hsum : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by exact_mod_cast n.sum_range_choose
      rw [hsum]; ring

end ChaplyginBlowup.Seed
