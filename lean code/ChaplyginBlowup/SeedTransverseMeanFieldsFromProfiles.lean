import ChaplyginBlowup.SeedTransverseMeanFastMixed
import ChaplyginBlowup.SeedMeanScalarPhysicalWordRates

/-! Read the mean-source and mean-velocity terms of the cancelled force
from the actual Hilbert-valued time jets and the leading profile. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mean_velocity_physical_time_grade {T A R : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T)
    (i : ℕ) (L : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d := List.replicate i ((1,0):SpaceTime)
    let π := WithLp.sndL 2 ℝ ℝ Space
    ContDiffOn ℝ ∞ L S →
    SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) A R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (L z).fst) (t,x)) (‖π‖*A) R := by
  intro S d π sL rate
  let Z := soundFibreEquiv ∘ L
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sZ : ContDiffOn ℝ ∞ Z S := soundFibreEquiv.contDiff.comp_contDiffOn sL
  have smooth := contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sZ d).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ (x:Space)⟩))
  have eq : (fun x => orderedDerivativeWithin S d (fun z => (L z).fst) (t,x)) =
      π ∘ (fun x : Space => soundSlabTimeJet S Z i (t,x)) :=
    funext fun x => orderedDerivativeWithin_map hs sZ π d (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [eq]
  exact rate.postcomp smooth π

theorem mean_force_constant_angle_grade {T A R : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (F : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    ContDiffOn ℝ ∞ F S →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d F (t,x)) A R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z =>
      orderedDerivativeWithin Ω α (fun e => F e.1) (z,θ)) (t,x)) (if j = 0 then A else 0) R := by
  intro S Ω d α sF rate
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sl : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => F e.1) Ω := sF.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  by_cases hz : j = 0
  · subst j
    exact rate
  let O : Space →L[ℝ] Space := 0
  have eq : EqOn (fun z => orderedDerivativeWithin Ω α (fun e => F e.1) (z,θ)) (O ∘ F) S := by
    intro z h
    change orderedDerivativeWithin Ω α (fun e => F e.1) (z,θ) = 0
    rw [closedProfile_angleJet_eq_iteratedDeriv hs sl j h θ]
    change iteratedDeriv j (fun _ : ℝ => F z) θ = 0
    rw [iteratedDeriv_const,if_neg hz]
  have read : (fun x => orderedDerivativeWithin S d (fun z =>
      orderedDerivativeWithin Ω α (fun e => F e.1) (z,θ)) (t,x)) =
      O ∘ (fun x : Space => orderedDerivativeWithin S d F (t,x)) := by
    funext x
    have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    exact (orderedDerivativeWithin_congr_eqOn eq d here).trans (orderedDerivativeWithin_map hs sF O d here)
  rw [read,if_neg hz]
  have smooth : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S d F (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sF d).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ (x:Space)⟩))
  simpa only [O,norm_zero,zero_mul] using rate.postcomp smooth O

theorem mean_fast_from_physical_profiles {T X μ H M R : ℝ} (hT : 0 < T) (hx : 0 ≤ X) (hμ : 0 ≤ μ)
    (h₁ : μ ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hR : 0 ≤ R) (t : Icc (0:ℝ) T)
    (i j q : ℕ) (θ : ℝ) (m : SpaceTime → Space) (L : SpaceTime → SoundState) (U : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let Xq := X^q
    let R' := max R (4*Xq)
    let angleCost := Xq*(4*Xq)^(j+1)*((j+1).factorial:ℝ)^2
    let π := WithLp.sndL 2 ℝ ℝ Space
    let I := innerSL ℝ (E := Space)
    let P := (lsmul ℝ ℝ (E := Space)).flip
    let f (e : SpaceTime × ℝ) := ⟪m e.1,(L e.1).fst⟫_ℝ • ((fderivWithin ℝ U Ω e) (0,1)).fst
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ U Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) M R ∧
      SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) k (t,x)) (H*μ) R ∧
      ∀ l : List (Fin 3), ProfileMixedBounds (profileMixedJet T (fun e => (U e).fst) t k (j+1) l)
        (μ^(if k=0 then 1 else 2 : ℕ)*(X^(q*(l.length+(j+1)+1))*((l.length+(j+1)).factorial:ℝ)^2))) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω α f (z,θ)) (t,x))
      (((2:ℝ)^i*(‖P‖*angleCost*((2:ℝ)^i*(‖I‖*M*(‖π‖*H)))))*μ^2) (2*(2*R')) := by
  intro S Ω d α Xq R' angleCost π I P f sm sL su data
  have hXq : 0 ≤ Xq := pow_nonneg hx _
  have ha : 0 ≤ angleCost := by dsimp only [angleCost]; positivity
  apply transverse_mean_fast_mixed_grade hT hM ha (mul_nonneg π.opNorm_nonneg hH) (hR.trans (le_max_left _ _)) hμ
    t i j θ m (fun z => (L z).fst) U sm sL.fst su
  intro k hk
  obtain ⟨normal,mean,profile⟩ := data k hk
  have vel := mean_velocity_physical_time_grade hT t k L sL mean
  have amp := (fixed_angle_profile_rates hT hx (pow_nonneg hμ _) t k (j+1) q su.fst profile θ).2
  have weak : μ^(if k=0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · simp
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left h₁ hμ
  have price : μ^(if k=0 then 1 else 2 : ℕ)*Xq*(4*Xq)^(j+1)*((j+1).factorial:ℝ)^2 ≤ angleCost*μ := calc
    _ = angleCost*μ^(if k=0 then 1 else 2 : ℕ) := by dsimp only [angleCost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left weak ha
  exact ⟨spatialGevreySup_mono hM hR le_rfl (le_max_left _ _) normal,
    spatialGevreyL2_mono (by positivity) hR (mul_assoc ‖π‖ H μ).symm.le (le_max_left _ _) vel,
    spatialGevreySup_mono (by positivity) (by positivity) price (le_max_right _ _) amp⟩

end ChaplyginBlowup.Seed
