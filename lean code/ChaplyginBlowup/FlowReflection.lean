import ChaplyginBlowup.EulerFinitePropagation
import ChaplyginBlowup.SoundReflection

/-! Reflection acts on the exact density equation and momentum equation
up to the initial right time derivative. Uniqueness on the backward
ball transfers odd velocity and even density from the initial datum.
The reflection-and-uniqueness argument follows the forced Euler
development, EulerBlowup/S4/Iteration.lean at d0124689230b58b4f86e7b90ac59de06404b3b6b. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

def Flow.reflect (u : Flow) : Flow :=
  ⟨fun t x => -u.v t (-x),fun t x => u.ρ t (-x)⟩

private theorem fderiv_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {x : Space} (h : DifferentiableAt ℝ f (-x)) :
    fderiv ℝ (fun y => f (-y)) x = -fderiv ℝ f (-x) := by
  let N : Space →L[ℝ] Space := -(ContinuousLinearMap.id ℝ Space)
  have hN : HasFDerivAt (fun y : Space => -y) N x := (hasFDerivAt_id x).neg
  have hComp : HasFDerivAt (fun y => f (-y)) ((fderiv ℝ f (-x)).comp N) x :=
    h.hasFDerivAt.comp x hN
  rw [hComp.fderiv]
  ext1 e
  simp only [N,comp_apply,neg_apply,id_apply,map_neg]

set_option maxHeartbeats 5400000 in
theorem SolvesOn.reflect {u : Flow} {T : ℝ} (h : SolvesOn u T) :
    SolvesOn u.reflect T := by
  let S := Ico (0:ℝ) T ×ˢ (univ : Set Space)
  have hS : MapsTo Acoustic.soundSpaceReflect S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hV : ContDiffOn ℝ ∞ (Function.uncurry u.reflect.v) S :=
    (h.smoothV.comp Acoustic.soundSpaceReflect.contDiff.contDiffOn hS).neg
  have hR : ContDiffOn ℝ ∞ (Function.uncurry u.reflect.ρ) S :=
    h.smoothRho.comp Acoustic.soundSpaceReflect.contDiff.contDiffOn hS
  refine ⟨h.positiveTime,hV,hR,fun t ht x => h.positiveRho t ht (-x),?_,?_⟩
  · intro t ht x
    let F (y : Space) := u.ρ t y • u.v t y
    have he : ContDiff ℝ ∞ (fun y : Space => (t,y)) := contDiff_const.prodMk contDiff_id
    have hm (y : Space) : (t,y) ∈ S := ⟨ht,mem_univ y⟩
    have hρ : DifferentiableAt ℝ (u.ρ t) (-x) :=
      (h.smoothRho.comp_contDiff he hm).differentiable (by simp) (-x)
    have hv : DifferentiableAt ℝ (u.v t) (-x) :=
      (h.smoothV.comp_contDiff he hm).differentiable (by simp) (-x)
    have hF : DifferentiableAt ℝ F (-x) := hρ.smul hv
    have hflux : (fun y => u.reflect.ρ t y • u.reflect.v t y) = fun y => -F (-y) := by
      funext y
      exact smul_neg _ _
    have hDiv : divergence (fun y => u.reflect.ρ t y • u.reflect.v t y) x =
        divergence F (-x) := by
      unfold divergence
      rw [hflux,fderiv_fun_neg,fderiv_reflect hF,neg_neg]
    rw [hDiv]
    exact h.mass t ht (-x)
  · intro t ht x
    have he : ContDiff ℝ ∞ (fun y : Space => (t,y)) := contDiff_const.prodMk contDiff_id
    have hm (y : Space) : (t,y) ∈ S := ⟨ht,mem_univ y⟩
    have hρ : DifferentiableAt ℝ (u.ρ t) (-x) :=
      (h.smoothRho.comp_contDiff he hm).differentiable (by simp) (-x)
    have hv : DifferentiableAt ℝ (u.v t) (-x) :=
      (h.smoothV.comp_contDiff he hm).differentiable (by simp) (-x)
    have hGrad : gradient (fun y => u.ρ t (-y)) x = -gradient (u.ρ t) (-x) := by
      simp only [gradient,fderiv_reflect hρ,map_neg]
    change derivWithin (fun a => -u.v a (-x)) (Ici 0) t+
      fderiv ℝ (fun y => -u.v t (-y)) x (-u.v t (-x))+
      ((u.ρ t (-x))⁻¹^3) • gradient (fun y => u.ρ t (-y)) x = 0
    rw [derivWithin.fun_neg,fderiv_fun_neg,fderiv_reflect hv,neg_neg,map_neg,hGrad,smul_neg]
    calc
      _ = -(derivWithin (fun a => u.v a (-x)) (Ici 0) t+
        fderiv ℝ (u.v t) (-x) (u.v t (-x))+((u.ρ t (-x))⁻¹^3) • gradient (u.ρ t) (-x)) := by abel
      _ = 0 := by rw [h.momentum t ht (-x),neg_zero]

theorem SolvesOn.odd_even_of_initial {u : Flow} {T speed : ℝ}
    (h : SolvesOn u T) (hS : 0 ≤ speed)
    (hSpeed : ∀ t ∈ Ico 0 T, ∀ x, ‖u.v t x‖+(u.ρ t x)⁻¹ ≤ speed)
    (hOdd : Function.Odd (u.v 0)) (hEven : Function.Even (u.ρ 0)) :
    ∀ t ∈ Ico 0 T, Function.Odd (u.v t) ∧ Function.Even (u.ρ t) := by
  have hInit (x : Space) : u.v 0 x = u.reflect.v 0 x ∧ u.ρ 0 x = u.reflect.ρ 0 x := by
    exact ⟨by change u.v 0 x = -u.v 0 (-x); rw [hOdd x,neg_neg],(hEven x).symm⟩
  intro t ht
  have hEq (x : Space) : u.v t x = u.reflect.v t x ∧ u.ρ t x = u.reflect.ρ t x := by
    rcases eq_or_lt_of_le ht.1 with h₀ | ht₀
    · exact h₀ ▸ hInit x
    · exact Gluing.solutions_eq_at_of_initial_ball ht₀ ht.2 hS (lt_add_one (speed*t)) x h h.reflect
        (fun s hs => hSpeed s ⟨hs.1.le,hs.2.trans ht.2⟩) (fun y _ => hInit y)
  refine ⟨fun x => ?_,fun x => (hEq x).2.symm⟩
  have hx := congrArg Neg.neg (hEq x).1
  simpa only [Flow.reflect,neg_neg] using hx.symm

end ChaplyginBlowup
