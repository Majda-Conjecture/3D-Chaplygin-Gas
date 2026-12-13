import ChaplyginBlowup.SpatialWeakCommutator

/-! Finite regularity estimates for one fixed physical solution give a
single family of all its actual derivatives. Uniqueness of the weak
derivative makes the finite-order constructions agree. -/

noncomputable section

open Set

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "L²" => HilbertSpatialL2 E

theorem HasSpatialWeakDerivativesTo.eq_of_base {m n : ℕ} {u v : List Space → L²}
    (hu : HasSpatialWeakDerivativesTo m u) (hv : HasSpatialWeakDerivativesTo n v)
    (h₀ : u [] = v []) (l : List Space) (hm : l.length ≤ m) (hn : l.length ≤ n) :
    u l = v l := by
  induction l with
  | nil => exact h₀
  | cons e l ih =>
    have hm' : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hm
    have hn' : l.length < n := by simpa only [List.length_cons,Nat.succ_le_iff] using hn
    have hU := hu l e hm'
    rw [ih hm'.le hn'.le] at hU
    exact hU.unique (hv l e hn')

theorem exists_coherent_spatialWeakJets (u : L²) (V : ℕ → List Space → L²)
    (h₀ : ∀ n, V n [] = u) (hV : ∀ n, HasSpatialWeakDerivativesTo n (V n)) :
    ∃ W : List Space → L², W [] = u ∧
      (∀ l e, IsSpatialWeakDerivative e (W l) (W (e::l))) ∧
      ∀ n l, l.length ≤ n → W l = V n l := by
  let W (l : List Space) := V l.length l
  have hAgree (n : ℕ) (l : List Space) (hn : l.length ≤ n) : W l = V n l :=
    (hV l.length).eq_of_base (hV n) ((h₀ l.length).trans (h₀ n).symm) l le_rfl hn
  refine ⟨W,h₀ 0,?_,hAgree⟩
  intro l e
  rw [hAgree (e::l).length l (by simp)]
  exact hV (e::l).length l e (by simp)

theorem exists_coherent_spatialTraceJets {I : Type*} [TopologicalSpace I]
    (u : C(I,L²)) (P : List Space → C(I,L²) → Prop)
    (hf : ∀ n : ℕ, ∃ V : List Space → C(I,L²), V [] = u ∧
      (∀ t, HasSpatialWeakDerivativesTo n (fun j => V j t)) ∧
      ∀ l, l.length ≤ n → P l (V l)) :
    ∃ W : List Space → C(I,L²), W [] = u ∧
      (∀ t l e, IsSpatialWeakDerivative e (W l t) (W (e::l) t)) ∧
      ∀ l, P l (W l) := by
  choose V h₀ hV hP using hf
  let W (l : List Space) := V l.length l
  have hAgree (n : ℕ) (l : List Space) (hn : l.length ≤ n) : W l = V n l := by
    apply ContinuousMap.ext
    intro t
    exact (hV l.length t).eq_of_base (hV n t)
      (congrArg (fun z : C(I,L²) => z t) ((h₀ l.length).trans (h₀ n).symm)) l le_rfl hn
  refine ⟨W,h₀ 0,?_,fun l => hP l.length l le_rfl⟩
  intro t l e
  have hn : l.length ≤ (e::l).length := by simp
  rw [hAgree (e::l).length l hn]
  exact hV (e::l).length t l e (by simp)

end ChaplyginBlowup
