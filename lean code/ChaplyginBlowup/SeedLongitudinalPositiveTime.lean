import ChaplyginBlowup.SeedUniformTimeProduct
import ChaplyginBlowup.SeedClosedPrimitiveSpatialGrades

/-! Positive physical-time derivatives of the longitudinal primitive.
The vector and scalar pieces of the same remainder carry different powers
of the Mach parameter; the scalar piece gains one power upon differentiation. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem longitudinalPrimitive_positive_time {p T H R μ : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) {K : Set Space} (hK : IsCompact K)
    (n : ℕ) (hn : 0 < n) (t : Icc (0:ℝ) T) (θ : ℝ) (b : SpaceTime → Space) (F : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) := if k = 0 then 0 else 1
    let a (z : SpaceTime) := normalizedPrimitive p (fun β => (F (z,β)).snd) θ
    let v (z : SpaceTime) := normalizedPrimitive p (fun β => (F (z,β)).fst) θ
    let B := max H (2*p*H)
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)) →
    (∀ y ∈ S, y.2 ∉ K → ∀ β, F (y,β) = 0) →
    (∀ y ∈ S, Function.Periodic (fun β => F (y,β)) p ∧ averageOf p (fun β => F (y,β)) = 0) →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) b (t,x)) (H*μ^(e k)) R) →
    (∀ k ≤ n, ∀ β, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (F (z,β)).fst) (t,x)) (H*μ^2) R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (F (z,β)).snd) (t,x)) (H*μ^(1+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => a z • b z) (t,x))
      ((2:ℝ)^n*‖(lsmul ℝ ℝ (E := Space)).flip‖*B^2*μ^2) (2*R) ∧
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => ⟪b z,v z⟫_ℝ) (t,x))
      ((2:ℝ)^n*(‖innerSL ℝ (E := Space)‖*H*(2*p*(H*μ^2)))) (2*R) := by
  intro S d e a v B hb hF off pm gb src
  have hs : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (π : SoundState →L[ℝ] E) :
      let f (w : SpaceTime × ℝ) := π (F w)
      let A (z : SpaceTime) := normalizedPrimitive p (fun β => f (z,β)) θ
      ContDiffOn ℝ ∞ A S ∧ ∀ k (D : ℝ),
        (∀ β, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => f (z,β)) (t,x)) D R) →
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) A (t,x)) (2*p*D) R := by
    intro f A
    have hf := π.contDiff.comp_contDiffOn hF
    refine ⟨(normalizedPrimitive_contDiffOn_product hs hc hu hp.le hf).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy => ⟨hy,mem_univ θ⟩),?_⟩
    intro k D g
    apply closedWord_normalizedPrimitive_spatial_grade hp hT hK t (d k) θ hf
      (fun y hy hk β => (congrArg π (off y hy hk β)).trans π.map_zero) _ g
    intro y hy
    have cont : Continuous (fun β : ℝ => F (y,β)) := continuousOn_univ.mp
      (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun β _ => ⟨hy,mem_univ β⟩))
    refine ⟨fun s => congrArg π ((pm y hy).1 s),?_⟩
    calc
      _ = p⁻¹ • π (∫ β in (0:ℝ)..p, F (y,β)) := congrArg (p⁻¹ • ·) (π.intervalIntegral_comp_comm (cont.intervalIntegrable 0 p))
      _ = π (averageOf p (fun β => F (y,β))) := (map_smul π _ _).symm
      _ = 0 := (congrArg π (pm y hy).2).trans π.map_zero
  obtain ⟨ha,ga⟩ := part (snd ℝ Space ℝ)
  obtain ⟨hv,gv⟩ := part (fst ℝ Space ℝ)
  refine ⟨bilinear_positive_time_extra_Mach (lsmul ℝ ℝ (E := Space)).flip hT hR
    (hH.trans (le_max_left _ _)) hμ hμ₁ 0 1 n hn t b a hb ha ?_ ?_,
    bilinear_time_uniform_grade (innerSL ℝ) hT hR hH (by positivity) n t b v hb hv ?_
      (fun k hk => gv k _ (fun β => (src k hk β).1))⟩
  · intro k hk
    simpa only [Nat.zero_add] using spatialGevreySup_mono (by positivity) hR
      (mul_le_mul_of_nonneg_right (le_max_left H (2*p*H)) (pow_nonneg hμ (e k))) le_rfl (gb k hk)
  · intro k hk
    have g := ga k _ (fun β => (src k hk β).2)
    apply spatialGevreyL2_mono (by positivity) hR _ le_rfl g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right H (2*p*H)) (pow_nonneg hμ _)
  · intro k hk
    exact spatialGevreySup_mono (by positivity) hR
      (mul_le_of_le_one_right hH (pow_le_one₀ hμ hμ₁)) le_rfl (gb k hk)

end ChaplyginBlowup.Seed
