import ChaplyginBlowup.SeedTransverseMeanFieldsFromProfiles
import ChaplyginBlowup.SeedCompletedStateFixedAngle

/-! The actual mean source in the sound equation has cubic Mach size,
including its zeroth time derivative. Its positive angular jets vanish. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mean_sound_source_fixed_angle {T H μ : ℝ} (hT : 0 < T) (hH : 0 ≤ H) (hμ : 0 ≤ μ)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) (F : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let π := WithLp.fstL 2 ℝ ℝ Space
    let C := ((1+‖π‖)*H)*μ^3
    ContDiffOn ℝ ∞ F S → SpatialGevreyL2 (fun x => (F (t,x)).snd) (H*μ^3) H →
    (0 < i → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) i (t,x)) (H*μ^3) H) →
    SpatialGevreyL2 (profileTimeAngleSlice T (fun y => (F y.1).snd) t i j θ) (if j=0 then C else 0) H := by
  intro S π C sf s₀ positiveTime
  let d := List.replicate i ((1,0):SpaceTime)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let Ω := S ×ˢ (univ : Set ℝ)
  let f (z : SpaceTime) := (F z).snd
  let Z := soundFibreEquiv ∘ F
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sz : ContDiffOn ℝ ∞ Z S := soundFibreEquiv.contDiff.comp_contDiffOn sf
  have cube := pow_nonneg hμ 3
  have grade : SpatialGevreyL2 (fun x => orderedDerivativeWithin S d f (t,x)) C H := by
    by_cases iz : i=0
    · subst i
      exact spatialGevreyL2_mono (mul_nonneg hH cube) hH
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hH (le_add_of_nonneg_right π.opNorm_nonneg)) cube) le_rfl s₀
    have smooth := contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sz d).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ (x:Space)⟩))
    have form : (fun x => orderedDerivativeWithin S d f (t,x)) =
        π ∘ (fun x : Space => soundSlabTimeJet S Z i (t,x)) :=
      funext fun x => orderedDerivativeWithin_map hs sz π d (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [form]
    have data := (positiveTime (Nat.pos_of_ne_zero iz)).postcomp smooth π
    apply spatialGevreyL2_mono (mul_nonneg π.opNorm_nonneg (mul_nonneg hH cube)) hH _ le_rfl data
    calc
      ‖π‖*(H*μ^3) = (‖π‖*H)*μ^3 := (mul_assoc _ _ _).symm
      _ ≤ C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH) cube
  by_cases jz : j=0
  · subst j
    exact grade
  have sl : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => f e.1) Ω :=
    sf.snd.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  let O : ℝ →L[ℝ] ℝ := 0
  have eq : EqOn (fun z => orderedDerivativeWithin Ω α (fun e => f e.1) (z,θ)) (O ∘ f) S := by
    intro z hz
    change orderedDerivativeWithin Ω α (fun e => f e.1) (z,θ) = 0
    rw [closedProfile_angleJet_eq_iteratedDeriv hs sl j hz θ]
    change iteratedDeriv j (fun _ : ℝ => f z) θ = 0
    rw [iteratedDeriv_const,if_neg jz]
  have read : profileTimeAngleSlice T (fun y => (F y.1).snd) t i j θ =
      O ∘ (fun x : Space => orderedDerivativeWithin S d f (t,x)) := by
    funext x
    have hx : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    exact (orderedDerivativeWithin_congr_eqOn eq d hx).trans (orderedDerivativeWithin_map hs sf.snd O d hx)
  have smooth := contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sf.snd d).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ (x:Space)⟩))
  rw [read,if_neg jz]
  simpa only [Function.comp_def,O,_root_.zero_apply,norm_zero,zero_mul] using grade.postcomp smooth O

end ChaplyginBlowup.Seed
