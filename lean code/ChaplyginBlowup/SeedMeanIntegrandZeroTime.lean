import ChaplyginBlowup.SeedClosedMeanSourceHierarchy
import ChaplyginBlowup.SoundProfileClosedSupport

/-! The unaveraged physical integrand in the mean recursion. Its
spatial estimate is uniform at each angle, including both time faces. -/
noncomputable section
open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem meanProfileIntegrandWithin_zero_of_values {S : Set SpaceTime} {k : ℕ} (hk : 1 ≤ k)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (e : SpaceTime × ℝ)
    (off : ∀ j ∈ Finset.Icc 1 k, V j e = 0) : meanProfileIntegrandWithin S k m V e = 0 := by
  have left {lo n : ℕ} (hlo : 1 ≤ lo) {p : ℕ × ℕ} (hp : p ∈ profileLevelPairs lo (k-1) n) : V p.1 e = 0 := by
    have hi := Finset.mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
    exact off _ (Finset.mem_Icc.mpr ⟨hlo.trans hi.1,hi.2.trans (Nat.sub_le _ _)⟩)
  unfold meanProfileIntegrandWithin
  dsimp only
  rw [Finset.sum_eq_zero (fun p hp => by rw [left le_rfl hp, map_zero,LinearMap.zero_apply]),
    Finset.sum_eq_zero (fun p hp => by rw [left (by decide : 1 ≤ 2) hp]; simp [profileFastProduct]),
    off k (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩)]
  simp

theorem exists_closed_meanIntegrand_spatial_grades (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H T R μ : ℝ}, 1 ≤ H → 0 < T → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      ∀ (θ : ℝ) (m : SpaceTime → Space) (V : ℕ → SoundProfile) (K : Set Space),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let G (z : SpaceTime) := meanProfileIntegrandWithin S k m V (z,θ)
      IsCompact K → ContDiffOn ℝ ∞ m S → (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
      (∀ j ∈ Finset.Icc 1 k, ∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, V j ((t,x),θ) = 0) →
      (∀ t : Icc (0:ℝ) T, MeanSourceTimeInputs T μ H R k 0 t m V θ) →
      ∀ t : Icc (0:ℝ) T, SpatialGevreyL2 (fun x => (G (t,x)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (G (t,x)).snd) (C*H^3*μ^3) (2*(2*R)) := by
  obtain ⟨C₀,hC₀,known⟩ := exists_profileKnownForce_spatial_Mach_grades k
  let L := lsmul ℝ ℝ (E := Space)
  let B := innerSL ℝ (E := Space)
  let C := C₀+‖L‖*‖B‖
  have extra : 0 ≤ ‖L‖*‖B‖ := by positivity
  refine ⟨C,add_pos_of_pos_of_nonneg hC₀ extra,?_⟩
  intro H T R μ hH hT hR hμ hu θ m V K S G hK hm reg off inputs
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have op : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ G S := (meanProfileIntegrandWithin_contDiffOn
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (by omega : 1 ≤ k) hm reg).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,mem_univ θ⟩)
  have compact (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : G (t,x) = 0 :=
    meanProfileIntegrandWithin_zero_of_values (by omega) m V _ (fun j hj => off j hj t ht x hx)
  have interior (s : ℝ) (hs : s ∈ Ioo 0 T) :
      SpatialGevreyL2 (fun x => (G (s,x)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
      SpatialGevreyL2 (fun x => (G (s,x)).snd) (C*H^3*μ^3) (2*(2*R)) := by
    let t : Icc (0:ℝ) T := ⟨s,Ioo_subset_Icc_self hs⟩
    let q (x : Space) := ((s,x),θ)
    have near (x : Space) : S ∈ 𝓝 (s,x) := mem_of_superset (op.mem_nhds ⟨hs,mem_univ x⟩) os
    have deriv (j : ℕ) (x : Space) : fderivWithin ℝ (V j) Ω (q x) = fderiv ℝ (V j) (q x) :=
      fderivWithin_of_mem_nhds (prod_mem_nhds (near x) Filter.univ_mem)
    have hd (j : ℕ) (x : Space) :
        fderivWithin ℝ (V j) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ((s,x),θ) =
        fderiv ℝ (V j) ((s,x),θ) := deriv j x
    have lo := inputs t 0 le_rfl
    simp only [List.replicate_zero,orderedDerivativeWithin,ite_true,Nat.add_zero,pow_one,pow_zero,mul_one,t] at lo
    have smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : SpaceTime × ℝ → E}
        (hv : ContDiffOn ℝ ∞ v Ω) : ContDiff ℝ ∞ (fun x => v (q x)) := contDiffOn_univ.mp
      (hv.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨⟨t.property,mem_univ x⟩,mem_univ θ⟩))
    have jn : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
    have j1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have jet (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : ContDiff ℝ ∞ (fun x => fderiv ℝ (V j) (q x)) := by
      simp_rw [← deriv j]
      exact smooth ((reg j hj).fderivWithin (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ) (m := ∞) (by simp))
    have sm : ContDiff ℝ ∞ (fun x : Space => m (s,x)) := contDiffOn_univ.mp
      (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    obtain ⟨kv,ks⟩ := known V (fun x => m (s,x)) s θ hH hR hμ hu sm lo.1 (by
      intro j hj hjk
      have ji := Finset.mem_Icc.mpr ⟨hj,hjk.le⟩
      obtain ⟨gv,gs,gd,ga⟩ := lo.2.1 j hj hjk
      refine ⟨smooth (reg j ji),gv,gs,fun i => ⟨(jet j ji).clm_apply contDiff_const,?_⟩,
        fun h₂ => ⟨(jet j ji).clm_apply contDiff_const,?_⟩⟩
      · simpa only [profileSlowJet,comp_apply,inl_apply,hd] using gd i
      · simpa only [profileAngleDerivative,hd] using ga h₂)
    let α (x : Space) := ⟪m (s,x),(V k (q x)).fst⟫_ℝ
    let W (x : Space) := (profileAngleDerivative (V 1) (q x)).fst
    let U (x : Space) := (profileKnownForce k (m (s,x)) V (q x)).fst
    have sa : ContDiff ℝ ∞ α := sm.inner ℝ (smooth (reg k jn)).fst
    have sw : ContDiff ℝ ∞ W := ((jet 1 j1).clm_apply contDiff_const).fst
    have gw : SpatialGevreyL2 W (H*μ) R := by
      simpa only [W,profileAngleDerivative,← deriv 1] using lo.2.2.2
    have gα := SpatialGevreySup.bilinear B sm (smooth (reg k jn)).fst (zero_le_one.trans hH)
      (by positivity) hR lo.1 lo.2.2.1
    have ge := SpatialGevreyL2.bilinear L sa sw (by positivity) (by positivity)
      (show 0 ≤ 2*R by positivity) gα (spatialGevreyL2_mono (by positivity) hR le_rfl (by linarith : R ≤ 2*R) gw)
    have read (x : Space) : (G (s,x)).fst = U x+α x • W x :=
      congrArg Prod.fst (meanProfileIntegrandWithin_eq_open (w := (q x)) (near x))
    have sg : ContDiff ℝ ∞ (fun x : Space => (G (s,x)).fst) := contDiffOn_univ.mp
      (hG.fst.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    have ev : U = fun x => (G (s,x)).fst-α x • W x := funext fun x => by rw [read,add_sub_cancel_right]
    have su : ContDiff ℝ ∞ U := by rw [ev]; exact sg.sub (sa.smul sw)
    constructor
    · simp_rw [read]
      have combined : SpatialGevreyL2 (fun x => U x+α x • W x)
          (C₀*H^3*μ^2+‖L‖*(‖B‖*H*(H*μ))*(H*μ)) (2*(2*R)) := kv.add su (sa.smul sw) ge
      rwa [show C₀*H^3*μ^2+‖L‖*(‖B‖*H*(H*μ))*(H*μ) = C*H^3*μ^2 by dsimp only [C]; ring] at combined
    · have es (x : Space) : (G (s,x)).snd = (profileKnownForce k (m (s,x)) V (q x)).snd :=
        (congrArg Prod.snd (meanProfileIntegrandWithin_eq_open (w := (q x)) (near x))).trans (add_zero _)
      simp_rw [es]
      exact spatialGevreyL2_mono (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right extra) (by positivity)) (by positivity)) le_rfl ks
  intro t
  exact ⟨spatialGevreyL2_closed_of_interior hT hK hG.fst (fun s hs x hx => congrArg Prod.fst (compact s hs x hx))
      (fun s hs => (interior s hs).1) t.property,
    spatialGevreyL2_closed_of_interior hT hK hG.snd (fun s hs x hx => congrArg Prod.snd (compact s hs x hx))
      (fun s hs => (interior s hs).2) t.property⟩

end ChaplyginBlowup.Seed
