import ChaplyginBlowup.SeedGevreyFromCoordinateJets
import ChaplyginBlowup.SpatialJetSupremum

/-! Spatial differentiation and Sobolev embedding preserve the factorial
bounds at a smaller fixed Gevrey radius. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SpatialGevreyL2 (f : Space → E) (A R : ℝ) : Prop :=
  ∀ l : List (Fin 3), let D := orderedDerivative (l.map axis) f
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ A*R^l.length*(l.length.factorial:ℝ)^2

def SpatialGevreySup (f : Space → E) (A R : ℝ) : Prop :=
  ∀ (l : List (Fin 3)) (x : Space), ‖orderedDerivative (l.map axis) f x‖ ≤
    A*R^l.length*(l.length.factorial:ℝ)^2

theorem spatialGevreyL2_mono {f : Space → E} {A R A' R' : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hAA : A ≤ A') (hRR : R ≤ R')
    (h : SpatialGevreyL2 f A R) : SpatialGevreyL2 f A' R' := fun l =>
  ⟨(h l).1,(h l).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_refl A) (pow_le_pow_left₀ hR hRR _) (pow_nonneg hR _) hA |>.trans
      (mul_le_mul_of_nonneg_right hAA (pow_nonneg (hR.trans hRR) _))) (sq_nonneg _))⟩

private theorem factorial_spatial_shift {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (k n : ℕ) :
    A*R^(k+n)*((k+n).factorial:ℝ)^2 ≤
      (A*(4*R)^k*(k.factorial:ℝ)^2)*(4*R)^n*(n.factorial:ℝ)^2 := by
  refine (mul_le_mul_of_nonneg_left (factorial_add_sq_le k n) (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow,mul_pow]
  ring

theorem SpatialGevreyL2.directional {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hF : SpatialGevreyL2 f A R) (i : Fin 3) :
    SpatialGevreyL2 (directional (axis i) f) (4*R*A) (4*R) := by
  intro l D
  have he : D = orderedDerivative ((i::l).map axis) f := by
    funext x
    exact orderedDerivative_directional isOpen_univ (l.map axis) (axis i) hf.contDiffOn (mem_univ x)
  rw [he]
  refine ⟨(hF (i::l)).1,(hF (i::l)).2.trans ?_⟩
  simpa only [List.length_cons,Nat.add_comm l.length 1,Nat.factorial_one,Nat.cast_one,
    pow_one,one_pow,mul_one,mul_comm A (4*R)] using factorial_spatial_shift hA hR 1 l.length

theorem exists_SpatialGevreySup_of_L2 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Space → F} {A R : ℝ}, 0 ≤ A → 0 ≤ R →
      ContDiff ℝ ∞ f → SpatialGevreyL2 f A R →
      SpatialGevreySup f (C*(1+8*R+(4*R)^2*4)*A) (4*R) := by
  obtain ⟨C,hC,hEmbed⟩ := exists_coordinateJet_sup_bound (E := F)
  refine ⟨3*C,mul_pos (by norm_num) hC,?_⟩
  intro f A R hA hR hf hF l x
  let H := (4*R)^l.length*(l.length.factorial:ℝ)^2
  have hAt (i : Fin 3) : lpNorm (coordinateJet f l) 2 volume ≤ A*H ∧
      lpNorm (coordinateJet f (i::l)) 2 volume ≤ (A*(4*R))*H ∧
      lpNorm (coordinateJet f (i::i::l)) 2 volume ≤ (A*(4*R)^2*4)*H := by
    have h₀ : lpNorm (coordinateJet f l) 2 volume ≤ A*H := (hF l).2.trans (by
      simpa only [Nat.zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,
        mul_assoc,H] using factorial_spatial_shift hA hR 0 l.length)
    have h₁ : lpNorm (coordinateJet f (i::l)) 2 volume ≤ (A*(4*R))*H := (hF (i::l)).2.trans (by
      simpa only [List.length_cons,Nat.add_comm l.length 1,Nat.factorial_one,Nat.cast_one,
        pow_one,one_pow,mul_one,mul_assoc,H] using factorial_spatial_shift hA hR 1 l.length)
    have h₂ : lpNorm (coordinateJet f (i::i::l)) 2 volume ≤ (A*(4*R)^2*4)*H := by
      have hLen : (i::i::l).length = 2+l.length := by simp only [List.length_cons]; omega
      have h := (hF (i::i::l)).2
      rw [hLen] at h
      exact h.trans ((factorial_spatial_shift hA hR 2 l.length).trans_eq (by
        norm_num [H,Nat.factorial] <;> ring))
    exact ⟨h₀,h₁,h₂⟩
  have hTerm (i : Fin 3) :
      lpNorm (coordinateJet f l) 2 volume+2*lpNorm (coordinateJet f (i::l)) 2 volume+
        lpNorm (coordinateJet f (i::i::l)) 2 volume ≤ (A*(1+8*R+(4*R)^2*4))*H := by
    have h := hAt i
    refine (add_le_add (add_le_add h.1 (mul_le_mul_of_nonneg_left h.2.1 (by norm_num))) h.2.2).trans_eq ?_
    ring
  exact (hEmbed hf (fun j => (hF j).1) l x).trans
    ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hTerm i) hC.le).trans_eq (by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,H]
      ring))

end ChaplyginBlowup.Seed
