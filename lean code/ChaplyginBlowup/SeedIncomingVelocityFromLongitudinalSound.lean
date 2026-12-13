import ChaplyginBlowup.SeedIncomingSoundFromLongitudinalRemainder
import ChaplyginBlowup.SeedScalarRemainderCoefficientGrades

/-! The velocity component of the next incoming profile is the normalized
angular primitive of the scalar remainder times m/(c |m|²). Positive
time orders of either factor supply the second Mach power. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem incoming_velocity_from_longitudinal_sound_mixed {p T A B R μ : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hu : μ ≤ 1)
    {J : Set Space} (hJ : IsCompact J) (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ)
    (m : SpaceTime → Space) (c : SpaceTime → ℝ) (U F : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (l : ℕ) := List.replicate l ((0,1):SpaceTime × ℝ)
    let e (k : ℕ) : ℕ := if k=0 then 0 else 1
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F Ω →
    (∀ y ∈ S, y.2 ∉ J → ∀ β, F (y,β) = 0) →
    (∀ y ∈ S, Function.Periodic (fun β => F (y,β)) p ∧ averageOf p (fun β => F (y,β)) = 0) →
    (∀ y ∈ Ω, U y = -phaseAcousticInverse (c y.1) (m y.1) (normalizedPrimitive p (fun β => F (y.1,β)) y.2)) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) b (t,x)) (A*μ^(e k)) R) →
    (∀ k ≤ i, ∀ β, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z =>
      orderedDerivativeWithin Ω (α (j-1)) (fun y => (F y).snd) (z,β)) (t,x)) (B*μ^(1+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω (α j) (fun y => (U y).fst) (z,θ)) (t,x))
      ((2:ℝ)^i*(‖(lsmul ℝ ℝ (E := Space)).flip‖*A*(max 1 (2*p)*B))*μ^(1+e i)) (2*R) := by
  intro S Ω d α e b sb sf off per form bg src
  let f (y : SpaceTime × ℝ) := (F y).snd
  let prim (y : SpaceTime × ℝ) := normalizedPrimitive p (fun β => f (y.1,β)) y.2
  let scale := (lsmul ℝ ℝ (E := Space)).flip
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sp : ContDiffOn ℝ ∞ prim Ω := normalizedPrimitive_contDiffOn_product
    (isClosed_Icc.prod isClosed_univ) ((convex_Icc _ _).prod convex_univ) hs hp.le sf.snd
  have eq : EqOn (fun y => (U y).fst) (fun y => scale (b y.1) (prim y)) Ω := by
    intro y hy
    exact congrArg Prod.fst ((longitudinal_inverse_primitive_on_slab hp.le hT c m U F sb sf form).2 y hy)
  have mean (z : SpaceTime) (hz : z ∈ S) : Function.Periodic (fun β => f (z,β)) p ∧ averageOf p (fun β => f (z,β))=0 := by
    let π := snd ℝ Space ℝ
    have cont : Continuous (fun β : ℝ => F (z,β)) := continuousOn_univ.mp
      (sf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun β _ => ⟨hz,mem_univ β⟩))
    refine ⟨fun β => congrArg Prod.snd ((per z hz).1 β),?_⟩
    calc
      _ = p⁻¹ • π (∫ β in (0:ℝ)..p, F (z,β)) := congrArg (p⁻¹ • ·)
        (π.intervalIntegral_comp_comm (cont.intervalIntegrable _ _))
      _ = π (averageOf p (fun β => F (z,β))) := (map_smul π _ _).symm
      _ = 0 := (congrArg π (per z hz).2).trans π.map_zero
  have mp : 0 ≤ max 1 (2*p) := zero_le_one.trans (le_max_left _ _)
  have prod := profile_coefficient_mixed_time_grade scale hT hR hA (mul_nonneg mp hB) hμ hu 0 1 i j t θ b prim sb sp
    (fun k hk => by simpa only [Nat.zero_add] using bg k hk) (fun k hk => by
      have bound := closed_angular_primitive_mixed_grade hp hT (mul_nonneg hB (pow_nonneg hμ _)) hR hJ
        f t (d k) j θ sf.snd (fun z hz hx β => congrArg Prod.snd (off z hz hx β)) mean (src k hk)
      simpa only [mul_assoc] using bound)
  have slice : EqOn (fun z => orderedDerivativeWithin Ω (α j) (fun y => (U y).fst) (z,θ))
      (fun z => orderedDerivativeWithin Ω (α j) (fun y => scale (b y.1) (prim y)) (z,θ)) S := fun z hz =>
    orderedDerivativeWithin_congr_eqOn eq (α j) (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  have word := funext fun x : Space => orderedDerivativeWithin_congr_eqOn slice (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [word]
  simpa only [Nat.zero_add] using prod

end ChaplyginBlowup.Seed
