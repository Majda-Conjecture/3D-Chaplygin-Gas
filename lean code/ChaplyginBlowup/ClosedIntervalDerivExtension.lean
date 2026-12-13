import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Endpoint tangent lines extend a function with specified within
derivatives on a nondegenerate interval. -/

noncomputable section

open Set
open scoped Topology

namespace ChaplyginBlowup

theorem exists_derivExtension_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f d : ℝ → E}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t) :
    ∃ g : ℝ → E, EqOn g f (Icc a b) ∧ ∀ t ∈ Icc a b, HasDerivAt g (d t) t := by
  let A (s t : ℝ) := f s+(t-s) • d s
  let g (t : ℝ) := if t < a then A a t else if b < t then A b t else f t
  have hA (s t : ℝ) : HasDerivAt (A s) (d s) t := by
    have hSub : HasDerivAt (fun y : ℝ => y-s) 1 t := (hasDerivAt_id t).sub_const s
    have hDeriv : HasDerivAt (fun y : ℝ => (y-s) • d s) (d s) t := by
      simpa only [one_smul] using HasDerivAt.smul_const hSub (d s)
    exact HasDerivAt.const_add (f s) hDeriv
  have hg : EqOn g f (Icc a b) := by
    intro t ht
    simp only [g,not_lt_of_ge ht.1,not_lt_of_ge ht.2,if_false]
  have hLeft : EqOn g (A a) (Iic a) := by
    intro t ht
    rcases lt_or_eq_of_le (show t ≤ a from ht) with hta | rfl
    · simp only [g,hta,if_true]
    · simp only [g,lt_irrefl,hab.not_gt,if_false,A,sub_self,zero_smul,add_zero]
  have hRight : EqOn g (A b) (Ici b) := by
    intro t ht
    rcases lt_or_eq_of_le (show b ≤ t from ht) with hbt | rfl
    · simp only [g,not_lt_of_ge (hab.trans hbt).le,if_false,hbt,if_true]
    · simp only [g,hab.not_gt,lt_irrefl,if_false,A,sub_self,zero_smul,add_zero]
  refine ⟨g,hg,fun t ht => ?_⟩
  have hI := (h t ht).congr_of_mem (fun s hs => hg hs) ht
  rcases eq_or_lt_of_le ht.1 with he | hat
  · subst t
    have hA' := ((hA a a).hasDerivWithinAt (s := Iic a)).congr_of_mem
      (fun s hs => hLeft hs) ((mem_Iic).mpr (le_rfl : a ≤ a))
    apply (hI.union hA').hasDerivAt
    apply Filter.mem_of_superset (Iio_mem_nhds hab)
    intro s hs
    by_cases ha : a ≤ s
    · exact Or.inl ⟨ha,(show s < b from hs).le⟩
    · exact Or.inr (le_of_not_ge ha)
  · rcases eq_or_lt_of_le ht.2 with he | htb
    · subst t
      have hB' := ((hA b b).hasDerivWithinAt (s := Ici b)).congr_of_mem
        (fun s hs => hRight hs) ((mem_Ici).mpr (le_rfl : b ≤ b))
      apply (hI.union hB').hasDerivAt
      apply Filter.mem_of_superset (Ioi_mem_nhds hab)
      intro s hs
      by_cases hb : s ≤ b
      · exact Or.inl ⟨(show a < s from hs).le,hb⟩
      · exact Or.inr (le_of_not_ge hb)
    · exact hI.hasDerivAt (Icc_mem_nhds hat htb)

end ChaplyginBlowup
