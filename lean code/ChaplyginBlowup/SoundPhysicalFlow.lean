import ChaplyginBlowup.SoundPhysicalEquation

/-! The smooth sound system gives a real classical Chaplygin flow with
the original density and velocity initial data. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
theorem exists_classicalSoundFlow_of_closed_trajectory {T E : ℝ} (hT : 0 < T) (hSmall : E ≤ 1/3)
    (Z : List (Fin 3) → C(Icc (0:ℝ) T,Space →ᵇ AcousticFibre))
    (hSmooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => Z [] (projIcc 0 T hT.le z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    (hEq : SoundEquations (fun t x => (Z [] (projIcc 0 T hT.le t) x).snd)
      (fun t x => 1+(Z [] (projIcc 0 T hT.le t) x).fst) T)
    (hBound : ∀ t x, ‖Z [] t x‖ ≤ E) (v₀ : Space → Space) (c₀ : Space → ℝ)
    (hData : (Z [] (⟨0,le_rfl,hT.le⟩ : Icc (0:ℝ) T) : Space → AcousticFibre) =
      fun x => energyPairMap (c₀ x-1,v₀ x)) :
    ∃ w : Flow, SolvesOn w T ∧ w.v 0 = v₀ ∧ w.ρ 0 = (fun x => (c₀ x)⁻¹) ∧
      (∀ t x, w.v t x = (Z [] (projIcc 0 T hT.le t) x).snd ∧
        (w.ρ t x)⁻¹ = 1+(Z [] (projIcc 0 T hT.le t) x).fst) ∧
      ∀ t ∈ Icc 0 T, ∀ x, ‖w.v t x‖ ≤ E ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2 := by
  let I := Icc (0:ℝ) T
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let F (z : SpaceTime) := Z [] (projIcc 0 T hT.le z.1) z.2
  let c (t : ℝ) (x : Space) := 1+(F (t,x)).fst
  let w : Flow := ⟨fun t x => (F (t,x)).snd,fun t x => (c t x)⁻¹⟩
  have hU (t : ℝ) (x : Space) : ‖F (t,x)‖ ≤ E :=
    hBound (projIcc 0 T hT.le t) x
  have hcs (t : ℝ) (x : Space) : 2/3 ≤ c t x ∧ c t x ≤ 2 := by
    have hp : |(F (t,x)).fst| ≤ E := (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space)
      (F (t,x))).trans (hU t x)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hp
    change 2/3 ≤ 1+(F (t,x)).fst ∧ 1+(F (t,x)).fst ≤ 2
    constructor <;> linarith only [h₁,h₂,hSmall]
  have hPos (t : ℝ) (x : Space) : 0 < c t x := lt_of_lt_of_le (by norm_num) (hcs t x).1
  let S : Set SpaceTime := Ico 0 T ×ˢ (univ : Set Space)
  have hF : ContDiffOn ℝ ∞ F S :=
    hSmooth.mono
      (prod_mono Ico_subset_Icc_self Subset.rfl)
  have hvS : ContDiffOn ℝ ∞ (Function.uncurry w.v) S :=
    (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hF
  have hcS : ContDiffOn ℝ ∞ (Function.uncurry c) S :=
    contDiffOn_const.add ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hF)
  have hρS : ContDiffOn ℝ ∞ (Function.uncurry w.ρ) S := hcS.inv fun z _ => (hPos z.1 z.2).ne'
  have hSound : SoundEquations w.v (fun t x => (w.ρ t x)⁻¹) T := by
    simpa only [w,inv_inv] using hEq
  have hw : SolvesOn w T := (solves_iff_sound_equations hT hvS hρS
    (fun t _ x => inv_pos.mpr (hPos t x))).2 hSound
  have h0 : projIcc 0 T hT.le (0:ℝ) = t₀ := projIcc_of_mem hT.le t₀.property
  have hV₀ : w.v 0 = v₀ := by
    funext x
    change (Z [] (projIcc 0 T hT.le 0) x).snd = v₀ x
    rw [h0]
    exact congrArg (fun z : AcousticFibre => z.snd) (congrFun hData x)
  have hC₀ : c 0 = c₀ := by
    funext x
    change 1+(Z [] (projIcc 0 T hT.le 0) x).fst = c₀ x
    rw [h0]
    have h := congrArg (fun z : AcousticFibre => z.fst) (congrFun hData x)
    change (Z [] t₀ x).fst = c₀ x-1 at h
    linarith only [h]
  refine ⟨w,hw,hV₀,funext fun x => congrArg Inv.inv (congrFun hC₀ x),fun t x => ⟨rfl,inv_inv _⟩,?_⟩
  intro t _ x
  have hv : ‖w.v t x‖ ≤ E := (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (F (t,x))).trans (hU t x)
  refine ⟨hv,?_,?_⟩
  · change (1:ℝ)/2 ≤ (c t x)⁻¹
    rw [← one_div]
    exact one_div_le_one_div_of_le (hPos t x) (hcs t x).2
  · change (c t x)⁻¹ ≤ (3:ℝ)/2
    have hLower : (0:ℝ) < 2/3 := by norm_num
    calc
      _ ≤ ((2:ℝ)/3)⁻¹ := (inv_le_inv₀ (hPos t x) hLower).2 (hcs t x).1
      _ = _ := by norm_num

end ChaplyginBlowup.Acoustic
