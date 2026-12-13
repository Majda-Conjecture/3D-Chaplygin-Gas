import ChaplyginBlowup.SeedPhysicalProfileGrades
import ChaplyginBlowup.SeedAngularMaterialJets
import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedAngularPrimitiveGevrey

/-! Recover the coefficient of the actual second oscillatory sound from the
second angular derivative at zero. The angular mean disappears and the
result keeps the quadratic Mach grade at every spatial word. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.second_sound_strength_spatial_words
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N b q : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hx : 2 ≤ X) (hN : 2 ≤ N) (ht : 0 < τ/μ)
    (grades : CompletedProfileMixedGrades (τ/μ) X μ b q (V 2)) (t : Icc (0:ℝ) (τ/μ))
    (l : List (Fin 3)) (x : Space) :
    let ν := angularWidth X
    let B₂ (y : Space) := 2*⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ/
      ((w.ρ t y)⁻¹*‖m (t,y)‖^2)
    let jet := profileMixedJet (τ/μ) (fun e => (V 2 e).snd) t 0 2 l (x,0)
    orderedDerivative (l.map axis) B₂ x = ν*jet ∧
    ‖orderedDerivative (l.map axis) B₂ x‖ ≤ ν*(μ^2*(X^(q*(l.length+2+1))*((l.length+2).factorial:ℝ)^2)) := by
  intro ν B₂ jet
  let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let u (e : SpaceTime × ℝ) := (V 2 e).snd
  let g := normalizedPrimitive period (profile ν)
  have nu : 0 < ν := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hx) _)
  have nu1 : ν ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hx))
  have sf := profile_smooth nu nu1
  have dg : deriv g = profile ν := funext fun θ => (normalizedPrimitive_hasDerivAt period sf.continuous θ).deriv
  have g2 : iteratedDeriv 2 g 0 = ν⁻¹ := by
    rw [iteratedDeriv_succ',iteratedDeriv_one,dg,profile_slope_zero nu nu1]
  have data := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,formula,mean,_,_,_,_,_,_,_,_,reg,_⟩ := data
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have su : ContDiffOn ℝ ∞ u Ω := (reg 2 (Finset.mem_Icc.mpr ⟨by decide,hN⟩)).1.snd
  let wθ := List.replicate 2 ((0,1):SpaceTime × ℝ)
  let A₂ (y : Space) := orderedDerivativeWithin Ω wθ u ((t,y),0)
  have a₂smooth : ContDiff ℝ ∞ A₂ := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn (unique.prod uniqueDiffOn_univ) su wθ).comp
      (((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn)
      (fun y _ => ⟨⟨t.property,mem_univ y⟩,mem_univ _⟩))
  have recovery : B₂ = (ν • ContinuousLinearMap.id ℝ ℝ) ∘ A₂ := by
    funext y
    let mean₂ := (V 2 ((t,y),0)).snd-(P₂ ((t,y),0)).snd
    have form : (fun θ => u ((t,y),θ)) = (fun θ => mean₂+(B₂ y)*g θ) := by
      funext θ
      have h := mean (t,y) θ
      have p := formula ((t,y),θ) ⟨⟨t.property,mem_univ y⟩,mem_univ _⟩
      change (P₂ ((t,y),θ)).snd = B₂ y*g θ at p
      change (V 2 ((t,y),θ)).snd-(P₂ ((t,y),θ)).snd = mean₂ at h
      change (V 2 ((t,y),θ)).snd = _
      linarith only [h,p]
    have rep := closedProfile_angleJet_eq_iteratedDeriv unique su 2 (show ((t:ℝ),y) ∈ S from ⟨t.property,mem_univ _⟩) 0
    change A₂ y = iteratedDeriv 2 (fun θ => u ((t,y),θ)) 0 at rep
    rw [form,iteratedDeriv_const_add (by decide : 0 < (2:ℕ)),iteratedDeriv_const_mul_field,g2] at rep
    change B₂ y = ν*(A₂ y)
    rw [rep]
    field_simp
  have word := orderedDerivative_map isOpen_univ (l.map axis) (ν • ContinuousLinearMap.id ℝ ℝ) a₂smooth.contDiffOn (mem_univ x)
  have eq : orderedDerivative (l.map axis) B₂ x = ν*jet := by rw [recovery]; exact word
  refine ⟨eq,?_⟩
  rw [eq,Real.norm_eq_abs,abs_mul,abs_of_pos nu]
  exact mul_le_mul_of_nonneg_left ((grades t 0 (Nat.zero_le _) 2 l).2.1 (x,0)) nu.le

end ChaplyginBlowup.Seed
