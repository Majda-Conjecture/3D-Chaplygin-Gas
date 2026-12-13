import ChaplyginBlowup.SoundProfileKnownSource
import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! Component estimates for one actual fast product of arbitrary lower
profiles in the finite recursion. Only undifferentiated factors are put in sup. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 7000000 in
theorem profileFastProduct_spatial_bounds {n u w : Space → Space} {s c : Space → ℝ}
    (hn : ContDiff ℝ ∞ n) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hs : ContDiff ℝ ∞ s) (hc : ContDiff ℝ ∞ c)
    {N A S B D R : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (nm : SpatialGevreySup n N R) (uv : SpatialGevreySup u A R) (us : SpatialGevreySup s S R)
    (wv : SpatialGevreyL2 w B R) (ws : SpatialGevreyL2 c D R) :
    let I := innerSL ℝ (E := Space)
    let V := lsmul ℝ ℝ (E := Space)
    let M := lsmul ℝ ℝ (E := ℝ)
    let F (x : Space) := profileFastProduct (n x) (u x,s x) (w x,c x)
    SpatialGevreyL2 (fun x => (F x).fst)
      (‖V‖*(‖I‖*N*A)*B+‖V.flip‖*(‖V‖*S*N)*D) (2*(2*R)) ∧
    SpatialGevreyL2 (fun x => (F x).snd)
      (‖M‖*(‖I‖*N*A)*D+‖I‖*(‖V‖*S*N)*B) (2*(2*R)) := by
  intro I V M F
  let a (x : Space) := ⟪n x,u x⟫_ℝ
  let b (x : Space) := s x • n x
  have ha : ContDiff ℝ ∞ a := hn.inner ℝ hu
  have hb : ContDiff ℝ ∞ b := hs.smul hn
  have ag : SpatialGevreySup a (‖I‖*N*A) (2*R) := SpatialGevreySup.bilinear I hn hu hN hA hR nm uv
  have bg : SpatialGevreySup b (‖V‖*S*N) (2*R) := SpatialGevreySup.bilinear V hs hn hS hN hR us nm
  have hinc : R ≤ 2*R := by linarith
  have wv' := spatialGevreyL2_mono hB hR le_rfl hinc wv
  have ws' := spatialGevreyL2_mono hD hR le_rfl hinc ws
  have v₁ := SpatialGevreyL2.bilinear V ha hw (by positivity) hB (by positivity) ag wv'
  have v₂ := SpatialGevreyL2.bilinear V.flip hb hc (by positivity) hD (by positivity) bg ws'
  have s₁ := SpatialGevreyL2.bilinear M ha hc (by positivity) hD (by positivity) ag ws'
  have s₂ := SpatialGevreyL2.bilinear I hb hw (by positivity) hB (by positivity) bg wv'
  constructor
  · have idv : (fun x => (F x).fst) = fun x => a x • w x + -(c x • b x) := by
      funext x
      change a x • w x - s x • c x • n x = _
      rw [smul_comm (s x) (c x),sub_eq_add_neg]
    rw [idv]
    exact v₁.add (ha.smul hw) (hc.smul hb).neg (v₂.neg (hc.smul hb))
  · have ids : (fun x => (F x).snd) = fun x => a x*c x + -⟪b x,w x⟫_ℝ := by
      funext x
      change a x*c x - s x*⟪n x,w x⟫_ℝ = _
      rw [show ⟪b x,w x⟫_ℝ = s x*⟪n x,w x⟫_ℝ from real_inner_smul_left _ _ _,sub_eq_add_neg]
    rw [ids]
    exact s₁.add (ha.mul hc) (hb.inner ℝ hw).neg (s₂.neg (hb.inner ℝ hw))

/-- The velocity component costs two Mach factors and the scalar component
three, even when the undifferentiated scalar has only a weaker L² bound. -/
theorem exists_profileFastProduct_Mach_grades :
    ∃ K : ℝ, 0 < K ∧ ∀ {n u w : Space → Space} {s c : Space → ℝ}
      {H R μ : ℝ}, 0 ≤ H → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      ContDiff ℝ ∞ n → ContDiff ℝ ∞ u → ContDiff ℝ ∞ w → ContDiff ℝ ∞ s → ContDiff ℝ ∞ c →
      SpatialGevreySup n H R → SpatialGevreySup u (H*μ) R → SpatialGevreySup s (H*μ^2) R →
      SpatialGevreyL2 w (H*μ) R → SpatialGevreyL2 c (H*μ^2) R →
      let F (x : Space) := profileFastProduct (n x) (u x,s x) (w x,c x)
      SpatialGevreyL2 (fun x => (F x).fst) (K*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (F x).snd) (K*H^3*μ^3) (2*(2*R)) := by
  let I := innerSL ℝ (E := Space)
  let V := lsmul ℝ ℝ (E := Space)
  let M := lsmul ℝ ℝ (E := ℝ)
  let K := 1+‖V‖*‖I‖+‖V.flip‖*‖V‖+‖M‖*‖I‖+‖I‖*‖V‖
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro n u w s c H R μ hH hR hμ hμ₁ hn hu hw hs hc nm uv us wv ws F
  obtain ⟨vG,cG⟩ := profileFastProduct_spatial_bounds hn hu hw hs hc hH
    (mul_nonneg hH hμ) (mul_nonneg hH (sq_nonneg μ)) (mul_nonneg hH hμ) (mul_nonneg hH (sq_nonneg μ)) hR nm uv us wv ws
  constructor
  · refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ le_rfl vG
    have hμ4 : μ^4 ≤ μ^2 := pow_le_pow_of_le_one hμ hμ₁ (by decide : 2 ≤ 4)
    have hcoef : ‖V‖*‖I‖+‖V.flip‖*‖V‖ ≤ K := by dsimp only [K]; linarith only [show 0 ≤ ‖M‖*‖I‖ by positivity,show 0 ≤ ‖I‖*‖V‖ by positivity]
    calc
      _ = ‖V‖*‖I‖*H^3*μ^2+‖V.flip‖*‖V‖*H^3*μ^4 := by ring
      _ ≤ ‖V‖*‖I‖*H^3*μ^2+‖V.flip‖*‖V‖*H^3*μ^2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ4 (by positivity))
      _ = (‖V‖*‖I‖+‖V.flip‖*‖V‖)*H^3*μ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (sq_nonneg μ)
  · refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ le_rfl cG
    have hcoef : ‖M‖*‖I‖+‖I‖*‖V‖ ≤ K := by dsimp only [K]; linarith only [show 0 ≤ ‖V‖*‖I‖ by positivity,show 0 ≤ ‖V.flip‖*‖V‖ by positivity]
    calc
      _ = (‖M‖*‖I‖+‖I‖*‖V‖)*H^3*μ^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)

end ChaplyginBlowup.Seed
