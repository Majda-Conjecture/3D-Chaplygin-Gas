import ChaplyginBlowup.SeedPreparedNormalAllTime
import ChaplyginBlowup.SeedPhaseProjectionAllTime
import ChaplyginBlowup.SeedAngularMaterialJets
import ChaplyginBlowup.SeedUniformTimeProduct
import ChaplyginBlowup.SeedClosedTimeDifferenceGrade

/-! The projection in the transverse forcing uses the normal of the same
finite history. Angular differentiation commutes with its action. After
the longitudinal cancellation, projection preserves the Mach order and
the angular factorial of the unprojected expression on the closed slab. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem closedProfile_angleJet_multiplier {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set SpaceTime} (hs : UniqueDiffOn ℝ S)
    {A : SpaceTime → E →L[ℝ] F} {U : SpaceTime × ℝ → E}
    (sA : ContDiffOn ℝ ∞ A S) (sU : ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ)))
    (j : ℕ) {z : SpaceTime} (hz : z ∈ S) (θ : ℝ) :
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    orderedDerivativeWithin Ω α (fun e => A e.1 (U e)) (z,θ) =
      A z (orderedDerivativeWithin Ω α U (z,θ)) := by
  intro Ω α
  have joint : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => A e.1 (U e)) Ω :=
    (sA.comp contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sU
  have fixed := (A z).contDiff.comp_contDiffOn sU
  calc
    _ = iteratedDeriv j (fun β => A z (U (z,β))) θ :=
      closedProfile_angleJet_eq_iteratedDeriv hs joint j hz θ
    _ = orderedDerivativeWithin Ω α ((A z) ∘ U) (z,θ) :=
      (closedProfile_angleJet_eq_iteratedDeriv hs fixed j hz θ).symm
    _ = _ := orderedDerivativeWithin_map (hs.prod uniqueDiffOn_univ) sU (A z) α ⟨hz,mem_univ θ⟩

theorem PreparedFiniteSeedHistory.signed_transverse_projection_mixed (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let time (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let angle (j : ℕ) := List.replicate j ((0,1):SpaceTime × ℝ)
    ∀ F : SpaceTime × ℝ → Space, ContDiffOn ℝ ∞ F Ω →
      let G (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (F e))
      ContDiffOn ℝ ∞ G Ω ∧ ∀ (t : Icc (0:ℝ) T) (j : ℕ) (θ : ℝ) {H Rf : ℝ}, 0 ≤ H → 0 ≤ Rf →
        (∀ i ≤ b, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (time i)
          (fun z => orderedDerivativeWithin Ω (angle j) F (z,θ)) (t,x)) H Rf) →
        ∀ i ≤ b, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (time i)
          (fun z => orderedDerivativeWithin Ω (angle j) G (z,θ)) (t,x)) (C*H) (2*max D Rf) := by
  obtain ⟨Hm,Rm,hHm,hRm,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨Hq,D,hHq,hD,project⟩ := exists_phaseLongitudinal_time_grades b hHm.le hRm hP
  let ev := ContinuousLinearMap.id ℝ Op
  let C := (2:ℝ)^b*‖ev‖*Hq+1
  have hc : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,D,hc,hD,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T S Ω time angle F sF G
  have hT : 0 < T := div_pos hτ hμ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have norm := normal hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,_,_,sm,_,_,_,_,_,_,_,_,_,_,_,_,range,_⟩ := hist
  let q := phaseLongitudinal ∘ m
  obtain ⟨sq,rate⟩ := project hT hμ.le hu m sm range
  let A' (z : SpaceTime) := q z - (1 : Op)
  have sA' : ContDiffOn ℝ ∞ A' S := sq.sub contDiffOn_const
  have form : G = fun e => A' e.1 (F e) := by
    funext e
    change -((1-phaseLongitudinal (m e.1) : Op) (F e)) = (phaseLongitudinal (m e.1)-1) (F e)
    simp only [sub_apply,neg_sub]
  rw [form]
  refine ⟨(sA'.comp contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sF,?_⟩
  intro t j θ H Rf hH hf raw i hi
  let U (z : SpaceTime) := orderedDerivativeWithin Ω (angle j) F (z,θ)
  let R' := max D Rf
  have hR' : 0 ≤ R' := hD.le.trans (le_max_left _ _)
  have su : ContDiffOn ℝ ∞ U S :=
    (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sF (angle j)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have coef (l : ℕ) (hl : l ≤ i) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (time l) q (t,x)) Hq R' := by
    have g := rate t (norm t) l (hl.trans hi)
    have small : μ^(if l = 0 then 0 else 1 : ℕ) ≤ 1 := by split <;> simp [hu]
    exact spatialGevreySup_mono (by positivity) hD.le
      ((mul_le_mul_of_nonneg_left small hHq.le).trans_eq (mul_one _)) (le_max_left _ _) g
  have field (l : ℕ) (hl : l ≤ i) := spatialGevreyL2_mono hH hf (le_refl H)
    (le_max_right D Rf) (raw l (hl.trans hi))
  have prod := bilinear_time_uniform_grade ev hT hR' hHq.le hH i t q U sq su coef field
  have source := spatialGevreyL2_mono hH hR' (le_refl H)
    (show R' ≤ 2*R' by linarith only [hR']) (field i le_rfl)
  have total := closedWord_sub_spatial_grade hT t (time i) (fun z => q z (U z)) U
    (sq.clm_apply su) su prod source
  have eq : EqOn (fun z => orderedDerivativeWithin Ω (angle j) (fun e => A' e.1 (F e)) (z,θ))
      (fun z => q z (U z)-U z) S := by
    intro z hz
    exact closedProfile_angleJet_multiplier hs sA' sF j hz θ
  have value (x : Space) := orderedDerivativeWithin_congr_eqOn eq (time i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  simp_rw [value]
  have cost : (2:ℝ)^i*(‖ev‖*Hq*H)+H ≤ C*H := calc
    _ ≤ (2:ℝ)^b*(‖ev‖*Hq*H)+H := add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) (le_refl H)
    _ = _ := by dsimp only [C]; ring
  exact spatialGevreyL2_mono (by positivity) (by positivity) cost le_rfl total

end ChaplyginBlowup.Seed
