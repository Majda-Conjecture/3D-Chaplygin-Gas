import ChaplyginBlowup.SeedGevreySpatialLinear
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.SeedGevreyWordBudget

/-! A product of two bounded coefficient fields obeys the same
coordinate-word Leibniz rule as the mixed supremum/L² product. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem spatialGevreySup_mono {f : Space → E} {A R B S : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hAB : A ≤ B) (hRS : R ≤ S)
    (h : SpatialGevreySup f A R) : SpatialGevreySup f B S := by
  intro l x
  exact (h l x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hAB (pow_le_pow_left₀ hR hRS _) (pow_nonneg hR _) (hA.trans hAB)) (sq_nonneg _))

theorem SpatialGevreySup.add {f g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B R : ℝ} (hF : SpatialGevreySup f A R) (hG : SpatialGevreySup g B R) :
    SpatialGevreySup (fun x => f x+g x) (A+B) R := by
  intro l x
  rw [orderedDerivative_add isOpen_univ _ hf.contDiffOn hg.contDiffOn (mem_univ x)]
  exact (norm_add_le _ _).trans ((add_le_add (hF l x) (hG l x)).trans_eq (by ring))

theorem SpatialGevreySup.sub {f g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B R : ℝ} (hF : SpatialGevreySup f A R) (hG : SpatialGevreySup g B R) :
    SpatialGevreySup (fun x => f x-g x) (A+B) R := by
  intro l x
  rw [orderedDerivative_sub isOpen_univ _ hf.contDiffOn hg.contDiffOn (mem_univ x)]
  exact (norm_sub_le _ _).trans ((add_le_add (hF l x) (hG l x)).trans_eq (by ring))

theorem SpatialGevreySup.of_fderiv {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hF : SpatialGevreySup f A R) :
    SpatialGevreySup (fderiv ℝ f) (12*R*A) (4*R) := by
  intro l x
  apply (opNorm_le_sum_axis _).trans
  have hJ (i : Fin 3) : ‖orderedDerivative (l.map axis) (fderiv ℝ f) x (axis i)‖ ≤
      (4*R*A)*(4*R)^l.length*(l.length.factorial:ℝ)^2 := by
    let L := ContinuousLinearMap.apply ℝ E (axis i)
    have he : orderedDerivative (l.map axis) (fderiv ℝ f) x (axis i) =
        orderedDerivative ((i::l).map axis) f x := by
      have hmap := orderedDerivative_map isOpen_univ (l.map axis) L
        (hf.fderiv_right (m := ∞) (by simp)).contDiffOn (mem_univ x)
      have hd := orderedDerivative_directional isOpen_univ (l.map axis) (axis i) hf.contDiffOn (mem_univ x)
      exact hmap.symm.trans hd
    rw [he]
    apply (hF (i::l) x).trans
    simpa only [List.length_cons,mul_comm A (4*R)] using seedGevrey_succ_factor_le hA hR l.length
  calc
    _ ≤ ∑ _i : Fin 3, (4*R*A)*(4*R)^l.length*(l.length.factorial:ℝ)^2 :=
      Finset.sum_le_sum fun i _ => hJ i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 8500000 in
theorem SpatialGevreySup.bilinear (P : E →L[ℝ] F →L[ℝ] G)
    {g : Space → E} (hg : ContDiff ℝ ∞ g) {f : Space → F} (hf : ContDiff ℝ ∞ f)
    {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hG : SpatialGevreySup g A R) (hF : SpatialGevreySup f B R) :
    SpatialGevreySup (fun x => P (g x) (f x)) (‖P‖*A*B) (2*R) := by
  intro l x
  let term (q : List (Fin 3) × List (Fin 3)) : G :=
    P (orderedDerivative (q.1.map axis) g x) (orderedDerivative (q.2.map axis) f x)
  let C := ‖P‖*A*B*R^l.length*(l.length.factorial:ℝ)^2
  have he : orderedDerivative (l.map axis) (fun y => P (g y) (f y)) x =
      ((derivativePartitions l).map term).sum := by
    change orderedDerivative (l.map axis) (fun y => (P ∘ g) y (f y)) x = _
    rw [orderedDerivative_clm_apply isOpen_univ (l.map axis)
      (P.contDiff.comp hg).contDiffOn hf.contDiffOn (mem_univ x),derivativePartitions_map]
    simp only [List.map_map,Function.comp_apply]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    change orderedDerivative (p.1.map axis) (P ∘ g) x (orderedDerivative (p.2.map axis) f x) = term p
    rw [orderedDerivative_map isOpen_univ _ P hg.contDiffOn (mem_univ x)] <;> rfl
  have hTerm (q : List (Fin 3) × List (Fin 3)) (hq : q ∈ derivativePartitions l) : ‖term q‖ ≤ C := by
    let gq := orderedDerivative (q.1.map axis) g x
    let fq := orderedDerivative (q.2.map axis) f x
    have hN := Nat.le_of_dvd (Nat.factorial_pos (q.1.length+q.2.length))
      (Nat.factorial_mul_factorial_dvd_factorial_add q.1.length q.2.length)
    have hFact : (q.1.length.factorial:ℝ)*(q.2.length.factorial:ℝ) ≤
      ((q.1.length+q.2.length).factorial:ℝ) := by exact_mod_cast hN
    change ‖P gq fq‖ ≤ _
    calc
      _ ≤ (‖P‖*‖gq‖)*‖fq‖ := ((P gq).le_opNorm fq).trans
        (mul_le_mul_of_nonneg_right (P.le_opNorm gq) (norm_nonneg fq))
      _ ≤ (‖P‖*(A*R^q.1.length*(q.1.length.factorial:ℝ)^2))*
          (B*R^q.2.length*(q.2.length.factorial:ℝ)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hG q.1 x) (norm_nonneg P)) (hF q.2 x)
          (norm_nonneg fq) (by positivity)
      _ = (‖P‖*A*B*R^(q.1.length+q.2.length))*
          ((q.1.length.factorial:ℝ)*(q.2.length.factorial:ℝ))^2 := by rw [pow_add,mul_pow]; ring
      _ ≤ _ := by
        dsimp only [C]
        rw [← derivativePartitions_length hq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hFact 2) (by positivity)
  have hSum (Q : List (List (Fin 3) × List (Fin 3))) :
      (∀ q ∈ Q, ‖term q‖ ≤ C) → ‖(Q.map term).sum‖ ≤ (Q.length:ℝ)*C := by
    induction Q with
    | nil =>
      intro _
      simp
    | cons q Q ih =>
      intro hQ
      rw [List.map_cons,List.sum_cons]
      refine (norm_add_le _ _).trans ((add_le_add (hQ q List.mem_cons_self)
        (ih fun v hv => hQ v (List.mem_cons_of_mem _ hv))).trans_eq ?_)
      push_cast
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  rw [he]
  exact (hSum (derivativePartitions l) hTerm).trans_eq (by
    simp only [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat,C,mul_pow]
    ring)

end ChaplyginBlowup.Seed
