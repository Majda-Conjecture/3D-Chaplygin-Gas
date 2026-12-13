import ChaplyginBlowup.SeedLongitudinalPositiveTime
import ChaplyginBlowup.SeedPreparedLongitudinalStepGrades

/-! Recover the positive closed-time jets of the same incoming solution,
after identifying the components of its actual inverse primitive. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem longitudinal_time_of_same_primitive {T p H R μ : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (n : ℕ) (hn : 0 < n)
    (t : Icc (0:ℝ) T) (θ : ℝ) {J : Set Space} (hJ : IsCompact J)
    (F U : SoundProfile) (m : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) := if k = 0 then 0 else 1
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let B := max H (2*p*H)
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)) →
    (∀ z ∈ S, z.2 ∉ J → ∀ β, F (z,β) = 0) →
    (∀ z ∈ S, Function.Periodic (fun β => F (z,β)) p ∧ averageOf p (fun β => F (z,β)) = 0) →
    (∀ z ∈ S, U (z,θ) = -phaseAcousticInverse (c z) (m z) (normalizedPrimitive p (fun β => F (z,β)) θ)) →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) b (t,x)) (H*μ^(e k)) R) →
    (∀ k ≤ n, ∀ β, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (F (z,β)).fst) (t,x)) (H*μ^2) R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (F (z,β)).snd) (t,x)) (H*μ^(1+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => (U (z,θ)).fst) (t,x))
      ((2:ℝ)^n*‖(lsmul ℝ ℝ (E := Space)).flip‖*B^2*μ^2) (2*R) ∧
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => (U (z,θ)).snd) (t,x))
      ((2:ℝ)^n*(‖innerSL ℝ (E := Space)‖*H*(2*p*(H*μ^2)))) (2*R) := by
  intro S d e b B hb hF off per eq gb src
  let P (z : SpaceTime) := normalizedPrimitive p (fun β => F (z,β)) θ
  have part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : SoundState →L[ℝ] E)
      (z : SpaceTime) (hz : z ∈ S) : L (P z) = normalizedPrimitive p (fun β => L (F (z,β))) θ := by
    have cf : Continuous (fun β : ℝ => F (z,β)) := continuousOn_univ.mp
      (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun β _ => ⟨hz,mem_univ β⟩))
    have ci : Continuous (fun y : ℝ => ∫ β in (0:ℝ)..y, F (z,β)) :=
      continuous_iff_continuousAt.mpr fun y => (cf.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
    dsimp only [P,normalizedPrimitive,averageOf]
    simp only [map_sub,map_smul,L.intervalIntegral_comp_comm (cf.intervalIntegrable _ _)]
    rw [L.intervalIntegral_comp_comm (ci.intervalIntegrable _ _)]
  have read (z) (hz : z ∈ S) : U (z,θ) =
      (normalizedPrimitive p (fun β => (F (z,β)).snd) θ • b z,
      ⟪b z,normalizedPrimitive p (fun β => (F (z,β)).fst) θ⟫_ℝ) := by
    have sumV : (P z).fst = normalizedPrimitive p (fun β => (F (z,β)).fst) θ := part (fst ℝ Space ℝ) z hz
    have sumC : (P z).snd = normalizedPrimitive p (fun β => (F (z,β)).snd) θ := part (snd ℝ Space ℝ) z hz
    rw [eq z hz,← sumC,← sumV]
    apply Prod.ext
    · change -((-(P z).snd / _) • _) = _
      simp [b,div_eq_mul_inv,smul_smul]
    · change -(-⟪_,(P z).fst⟫_ℝ / _) = _
      simp [b,div_eq_mul_inv,real_inner_smul_left,mul_comm]
  have tmem (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  have hv := fun (x : Space) => orderedDerivativeWithin_congr_eqOn (fun z hz => congrArg Prod.fst (read z hz)) (d n) (tmem x)
  have hs := fun (x : Space) => orderedDerivativeWithin_congr_eqOn (fun z hz => congrArg Prod.snd (read z hz)) (d n) (tmem x)
  have sol := longitudinalPrimitive_positive_time hp hT hH hR hμ hμ₁ hJ n hn t θ b F hb hF off per gb src
  constructor
  · convert sol.1 using 1
    exact funext hv
  · convert sol.2 using 1
    exact funext hs

end ChaplyginBlowup.Seed
