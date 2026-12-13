import ChaplyginBlowup.SeedTransverseMixedAdvection
import ChaplyginBlowup.SeedTransverseMeanFastMixed

/-! The fast velocity product with oscillating incoming longitudinal
velocity, before angular averaging. The normal has no fast dependence. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem transverse_incoming_fast_mixed_grade {T R D A B M μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hμ : 0 ≤ μ)
    (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ) (m : SpaceTime → Space) (u : SpaceTime × ℝ → Space) (V : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (n : ℕ) := List.replicate n ((0,1):SpaceTime × ℝ)
    let W (n : ℕ) := D^n*(n.factorial:ℝ)^2
    let g (e : SpaceTime × ℝ) := ⟪m e.1,u e⟫_ℝ • ((fderivWithin ℝ V Ω e) (0,1)).fst
    let I := innerSL ℝ (E := Space)
    let P := (lsmul ℝ ℝ (E := Space)).flip
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) M R) →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α n) u (z,θ)) (t,x)) ((B*μ)*W n) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (fun z => orderedDerivativeWithin Ω
        (α (n+1)) (fun e => (V e).fst) (z,θ)) (t,x)) ((A*μ)*W n) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω
      (α j) g (z,θ)) (t,x)) ((3*((2:ℝ)^i*‖P‖*A*((2:ℝ)^i*(‖I‖*M*B)))*W j)*μ^2) (2*(2*R)) := by
  intro S Ω d α W g I P sm su sv normal raw
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let c (e : SpaceTime × ℝ) := ⟪m e.1,u e⟫_ℝ
  let v (e : SpaceTime × ℝ) := ((fderivWithin ℝ V Ω e) (0,1)).fst
  have sc : ContDiffOn ℝ ∞ c Ω := (sm.comp contDiff_fst.contDiffOn (fun _ he => he.1)).inner ℝ su
  have sv' : ContDiffOn ℝ ∞ v Ω :=
    ((sv.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst
  have wp (n : ℕ) : 0 ≤ W n := mul_nonneg (pow_nonneg hD _) (sq_nonneg _)
  let B' := (2:ℝ)^i*(‖I‖*M*(B*μ))
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have scalar (n k : ℕ) (hn : n ≤ j) (hk : k ≤ i) :
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => orderedDerivativeWithin Ω (α n) c (z,θ))
        (t,x)) (B'*W n) (2*R) := by
    let u' (z : SpaceTime) := orderedDerivativeWithin Ω (α n) u (z,θ)
    have su' : ContDiffOn ℝ ∞ u' S := (orderedDerivativeWithin_contDiffOn ho su (α n)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
    have sI : ContDiffOn ℝ ∞ (I ∘ m) S := I.contDiff.comp_contDiffOn sm
    have eq : EqOn (fun z => orderedDerivativeWithin Ω (α n) c (z,θ))
        (fun z => I (m z) (u' z)) S :=
      fun z hz => closedProfile_angleJet_multiplier hs sI su n hz θ
    rw [funext fun x : Space => orderedDerivativeWithin_congr_eqOn eq (d k)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)]
    have money := mul_nonneg (mul_nonneg hB hμ) (wp n)
    have bound := bilinear_time_uniform_grade I hT hR hM money k t m u' sm su'
      (fun a ha => normal a (ha.trans hk)) (fun a ha => (raw n hn a (ha.trans hk)).1)
    have nonneg := mul_nonneg (mul_nonneg I.opNorm_nonneg hM) money
    apply spatialGevreyL2_mono (mul_nonneg (by positivity) nonneg) (by positivity) _ le_rfl bound
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) nonneg).trans_eq
      (by dsimp only [B']; ring)
  have amp (n k : ℕ) (hn : n ≤ j) (hk : k ≤ i) :
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (fun z =>
        orderedDerivativeWithin Ω (α n) v (z,θ)) (t,x)) ((A*μ)*W n) (2*R) := by
    have eq : EqOn (fun z => orderedDerivativeWithin Ω (α n) v (z,θ))
        (fun z => orderedDerivativeWithin Ω (α (n+1)) (fun e => (V e).fst) (z,θ)) S :=
      fun z hz => closed_angle_component_succ hT V sv n (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    rw [funext fun x : Space => orderedDerivativeWithin_congr_eqOn eq (d k)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)]
    exact spatialGevreySup_mono (mul_nonneg (mul_nonneg hA hμ) (wp n)) hR le_rfl (by linarith only [hR]) (raw n hn k hk).2
  have both := uniform_angular_time_product P hT (by positivity) hD (mul_nonneg hA hμ) hB' i j t θ v c sv' sc
    (fun n hn k hk => amp n k hn hk) (fun n hn k hk => scalar n k hn hk)
  have cost : 3*((2:ℝ)^i*‖P‖*(A*μ)*B')*W j = (3*((2:ℝ)^i*‖P‖*A*((2:ℝ)^i*(‖I‖*M*B)))*W j)*μ^2 := by
    dsimp only [B']
    ring
  exact cost ▸ both

end ChaplyginBlowup.Seed
