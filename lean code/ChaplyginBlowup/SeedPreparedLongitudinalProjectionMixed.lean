import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed
import ChaplyginBlowup.SeedClosedTimeFiniteSum

/-! Longitudinal projection of the physical mixed jets. The original
normal and every derivative bound come from the same prepared history.
Only one copy of the angular amplitude occurs. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.longitudinal_projection_mixed (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let α (j : ℕ) := List.replicate j ((0,1):SpaceTime × ℝ)
    ∀ F : SpaceTime × ℝ → Space, ContDiffOn ℝ ∞ F Ω →
      let G (e : SpaceTime × ℝ) := phaseLongitudinal (m e.1) (F e)
      ContDiffOn ℝ ∞ G Ω ∧ ∀ (t : Icc (0:ℝ) T) (j : ℕ) (θ : ℝ) {H Rf : ℝ}, 0 ≤ H → 0 ≤ Rf →
        (∀ i ≤ b, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
          (fun z => orderedDerivativeWithin Ω (α j) F (z,θ)) (t,x)) H Rf) →
        ∀ i ≤ b, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
          (fun z => orderedDerivativeWithin Ω (α j) G (z,θ)) (t,x)) (C*H) (2*max D Rf) := by
  obtain ⟨C,D,hC,hD,project⟩ := PreparedFiniteSeedHistory.signed_transverse_projection_mixed b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  refine ⟨1+C,D,by positivity,hD,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T S Ω d α F sF G
  obtain ⟨sP,est⟩ := project hτ hμ hu hist F sF
  let P' (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (F e))
  have form : G = F+P' := by
    funext e
    change phaseLongitudinal (m e.1) (F e) = F e+(-((1-phaseLongitudinal (m e.1)) (F e)))
    rw [sub_apply,one_apply_eq_self]
    abel
  rw [form]
  refine ⟨sF.add sP,?_⟩
  intro t j θ H Rf hH hRf base i hi
  have hT := div_pos hτ hμ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  let sl (u : SpaceTime × ℝ → Space) (z : SpaceTime) := orderedDerivativeWithin Ω (α j) u (z,θ)
  have slice {u : SpaceTime × ℝ → Space} (s : ContDiffOn ℝ ∞ u Ω) : ContDiffOn ℝ ∞ (sl u) S :=
    (orderedDerivativeWithin_contDiffOn ho s (α j)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  have split : EqOn (sl (F+P')) (fun z => sl F z+sl P' z) S := fun z hz =>
    orderedDerivativeWithin_add_eq ho sF sP (α j) (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  have read : (fun x : Space => orderedDerivativeWithin S (d i) (sl (F+P')) (t,x)) =
      fun x => orderedDerivativeWithin S (d i) (fun z => sl F z+sl P' z) (t,x) :=
    funext fun x => orderedDerivativeWithin_congr_eqOn split (d i) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  have hp := est t j θ hH hRf base i hi
  have hb := spatialGevreyL2_mono hH hRf (le_refl H)
    (show Rf ≤ 2*max D Rf by linarith only [le_max_right D Rf,hRf]) (base i hi)
  have total := closedWord_add_spatial_grade hT t (d i) (sl F) (sl P') (slice sF) (slice sP) hb hp
  change SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (sl (F+P')) (t,x)) _ _
  rw [read,show (1+C)*H = H+C*H by ring]
  exact total

end ChaplyginBlowup.Seed
