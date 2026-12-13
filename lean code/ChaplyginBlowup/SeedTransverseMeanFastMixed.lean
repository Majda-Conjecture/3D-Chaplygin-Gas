import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed
import ChaplyginBlowup.SeedPhysicalProfileSliceRates

/-! The last term of the cancelled forcing is the leading angular derivative
multiplied by the normal component of the zero-Cauchy mean velocity. The
mean is only needed in spatial L². -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem within_append_word {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (a b : List E) (u : E → F) :
    orderedDerivativeWithin S (a++b) u = orderedDerivativeWithin S a (orderedDerivativeWithin S b u) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, orderedDerivativeWithin, ih]

theorem closed_angle_component_succ {T : ℝ} (hT : 0 < T) (U : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let e : SpaceTime × ℝ := (0,1)
    ContDiffOn ℝ ∞ U Ω → ∀ j,
      EqOn (orderedDerivativeWithin Ω (List.replicate j e) (fun y => ((fderivWithin ℝ U Ω y) e).fst))
        (orderedDerivativeWithin Ω (List.replicate (j+1) e) (fun y => (U y).fst)) Ω := by
  intro S Ω e su j
  have hs : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  let π := ContinuousLinearMap.fst ℝ Space ℝ
  have first : EqOn (fun y => ((fderivWithin ℝ U Ω y) e).fst)
      (orderedDerivativeWithin Ω [e] (fun y => (U y).fst)) Ω :=
    fun y hy => (orderedDerivativeWithin_map hs su π [e] hy).symm
  rw [List.replicate_succ',within_append_word]
  exact orderedDerivativeWithin_congr_eqOn first _

theorem transverse_mean_fast_mixed_grade {T M A B R μ : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hμ : 0 ≤ μ)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) (m l : SpaceTime → Space) (U : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let a (z : SpaceTime) := orderedDerivativeWithin Ω (α (j+1)) (fun e => (U e).fst) (z,θ)
    let f (e : SpaceTime × ℝ) := ⟪m e.1,l e.1⟫_ℝ • ((fderivWithin ℝ U Ω e) (0,1)).fst
    let I := innerSL ℝ (E := Space)
    let P := (lsmul ℝ ℝ (E := Space)).flip
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ l S → ContDiffOn ℝ ∞ U Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) M R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) l (t,x)) (B*μ) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) a (t,x)) (A*μ) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z =>
      orderedDerivativeWithin Ω (α j) f (z,θ)) (t,x))
      (((2:ℝ)^i*(‖P‖*A*((2:ℝ)^i*(‖I‖*M*B))))*μ^2) (2*(2*R)) := by
  intro S Ω d α a f I P sm sl su bounds
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let c (z : SpaceTime) := ⟪m z,l z⟫_ℝ
  let C (z : SpaceTime) := lsmul ℝ ℝ (E := Space) (c z)
  let D (e : SpaceTime × ℝ) := ((fderivWithin ℝ U Ω e) (0,1)).fst
  have sc : ContDiffOn ℝ ∞ c S := sm.inner ℝ sl
  have sC : ContDiffOn ℝ ∞ C S := (lsmul ℝ ℝ (E := Space)).contDiff.comp_contDiffOn sc
  have sD : ContDiffOn ℝ ∞ D Ω :=
    (((su.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst)
  have sa : ContDiffOn ℝ ∞ a S :=
    (orderedDerivativeWithin_contDiffOn ho su.fst (α (j+1))).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have read : EqOn (fun z => orderedDerivativeWithin Ω (α j) f (z,θ))
      (fun z => P (a z) (c z)) S := by
    intro z hz
    have mult := closedProfile_angleJet_multiplier hs sC sD j hz θ
    have shift := closed_angle_component_succ hT U su j (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    exact mult.trans (congrArg (C z) shift)
  have same := funext fun x : Space => orderedDerivativeWithin_congr_eqOn read (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [same]
  let Q := (2:ℝ)^i*(‖I‖*M*(B*μ))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have scalar (k : ℕ) (hk : k ≤ i) : SpatialGevreyL2
      (fun x => orderedDerivativeWithin S (d k) c (t,x)) Q (2*R) := by
    have innerBound := bilinear_time_uniform_grade I hT hR hM (mul_nonneg hB hμ) k t m l sm sl
      (fun n hn => (bounds n (hn.trans hk)).1) (fun n hn => (bounds n (hn.trans hk)).2.1)
    exact spatialGevreyL2_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)) le_rfl innerBound
  have product := bilinear_time_uniform_grade P hT (by positivity) (mul_nonneg hA hμ) hQ i t a c sa sc
    (fun k hk => spatialGevreySup_mono (mul_nonneg hA hμ) hR le_rfl (show R ≤ 2*R by linarith)
      (bounds k hk).2.2) scalar
  have cost : (2:ℝ)^i*(‖P‖*(A*μ)*Q) = ((2:ℝ)^i*(‖P‖*A*((2:ℝ)^i*(‖I‖*M*B))))*μ^2 := by
    dsimp only [Q]
    ring
  exact cost ▸ product

end ChaplyginBlowup.Seed
