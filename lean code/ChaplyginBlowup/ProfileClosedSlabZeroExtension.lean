import ChaplyginBlowup.ProfileSmoothZeroExtension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Extend oscillatory profiles by zero in the label variables on the
closed time slab. The same one-sided rates and time jets are preserved. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Ray

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 11000000 in
theorem profile_zeroExtension_on_closedSlab {T : ℝ} {O K : Set D}
    (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (u rate : ℝ × D → E) :
    let I := Icc (0:ℝ) T
    ContDiffOn ℝ ∞ u (I ×ˢ O) →
    (∀ t ∈ I, ∀ x ∈ O, x ∉ K → u (t,x) = 0) →
    (∀ t ∈ I, ∀ x ∈ O, HasDerivWithinAt (fun s => u (s,x)) (rate (t,x)) I t) →
    let U := (univ ×ˢ O : Set (ℝ × D)).indicator u
    let R := (univ ×ˢ O : Set (ℝ × D)).indicator rate
    ContDiffOn ℝ ∞ U (I ×ˢ univ) ∧ EqOn U u (I ×ˢ O) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => U (s,x)) (R (t,x)) I t) ∧
      ∀ m t, t ∈ I →
        (∀ x ∈ O, iteratedDerivWithin m (fun s => U (s,x)) I t =
          iteratedDerivWithin m (fun s => u (s,x)) I t) ∧
        (∀ x ∉ K, iteratedDerivWithin m (fun s => U (s,x)) I t = 0) := by
  intro I hu hZero hRate U R
  let S := I ×ˢ (univ : Set D)
  let V := (univ : Set ℝ) ×ˢ O
  have hEq : EqOn U u (I ×ˢ O) := fun z hz =>
    indicator_of_mem (show z ∈ V from ⟨mem_univ _,hz.2⟩) _
  have hZ (t : ℝ) (ht : t ∈ I) (x : D) (hx : x ∉ K) : U (t,x) = 0 := by
    by_cases ho : x ∈ O
    · exact (hEq ⟨ht,ho⟩).trans (hZero t ht x ho hx)
    · exact indicator_of_notMem (fun h : (t,x) ∈ V => ho h.2) _
  have hSmooth : ContDiffOn ℝ ∞ U S := by
    intro z hz
    by_cases h : z.2 ∈ K
    · have hv : V ∈ 𝓝 z := (isOpen_univ.prod hO).mem_nhds ⟨mem_univ _,hKO h⟩
      have hSV : S ∩ V = I ×ˢ O := by ext z'; simp [S,V]
      have hLocal : ContDiffWithinAt ℝ ∞ u S z :=
        (contDiffWithinAt_inter hv).mp (hSV ▸ hu z ⟨hz.1,hKO h⟩)
      have hV' : ∀ᶠ y in 𝓝[S] z, y ∈ V := mem_nhdsWithin_of_mem_nhds hv
      have hSame : U =ᶠ[𝓝[S] z] u :=
        hV'.mono fun _ hy => indicator_of_mem hy _
      exact hLocal.congr_of_eventuallyEq_of_mem hSame hz
    · let W := (univ : Set ℝ) ×ˢ Kᶜ
      have hw : W ∈ 𝓝 z := (isOpen_univ.prod hK.isOpen_compl).mem_nhds ⟨mem_univ _,h⟩
      have hS' : ∀ᶠ y in 𝓝[S] z, y ∈ S := self_mem_nhdsWithin
      have hW' : ∀ᶠ y in 𝓝[S] z, y ∈ W := mem_nhdsWithin_of_mem_nhds hw
      have hSame : U =ᶠ[𝓝[S] z] fun _ => 0 :=
        (hS'.and hW').mono fun y hy => hZ y.1 hy.1.1 y.2 hy.2.2
      exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem hSame hz
  refine ⟨hSmooth,hEq,?_,?_⟩
  · intro t ht x
    by_cases hx : x ∈ O
    · have hR : R (t,x) = rate (t,x) := indicator_of_mem (show (t,x) ∈ V from ⟨mem_univ _,hx⟩) _
      rw [hR]
      exact (hRate t ht x hx).congr (fun s hs => hEq ⟨hs,hx⟩) (hEq ⟨ht,hx⟩)
    · have hOut (s : ℝ) : (s,x) ∉ V := fun hs => hx hs.2
      have hR : R (t,x) = 0 := indicator_of_notMem (hOut t) _
      rw [hR]
      exact (hasDerivWithinAt_const t I (0:E)).congr
        (fun s _ => indicator_of_notMem (hOut s) _) (indicator_of_notMem (hOut t) _)
  · intro m t ht
    refine ⟨fun x hx => iteratedDerivWithin_congr (fun s hs => hEq ⟨hs,hx⟩) ht,?_⟩
    intro x hx
    have hD := iteratedDerivWithin_congr (s := I) (f := fun s => U (s,x))
      (g := fun _ => (0:E)) (fun s hs => hZ s hs x hx) ht (n := m)
    simpa only [iteratedDerivWithin_const,ite_self] using hD

end ChaplyginBlowup.Ray
