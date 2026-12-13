import ChaplyginBlowup.AcousticSpatialWeakProductC1

/-! The weak differentiated acoustic equations on a finite-time
background. Only the spatial coefficient words enter their Leibniz sums. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 4300000 in
/-- The weak identities equivalent to differentiating both conservative acoustic
equations through the supplied finite order. The same pressure potential is used
in every word and the two fluxes contain their complete Leibniz sums. -/
theorem weak_acoustic_spatialWords_of_contDiffOne_coefficients {I : Set ℝ} (hI : IsOpen I) {m : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ : ∀ k : List Space, k.length < m → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) (Prod.fst ⁻¹' I))
    (hc₃ : ∀ k : List Space, k.length < m → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' I))
    (hV : ∀ (i : Fin 3) (k : List Space), k.length < m → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I))
    {p ψ G β : List Space → SpaceTime → ℝ} {q : List Space → SpaceTime → Space}
    (hMass : WeakBalanceOn I (p []) (fun z => vectorFlux (c z) (v z) (q [] z) (p [] z)) (G []))
    (hPotential : WeakBalanceOn I (ψ []) 0
      (fun z => scalarFlux (c z) (v z) (q [] z) (p [] z)+β [] z))
    (hJets : ∀ (l : List Space) (e : Space), l.length < m →
      IsSlabWeakSpatialDerivative I e (p l) (p (e::l)) ∧
      IsSlabWeakSpatialDerivative I e (ψ l) (ψ (e::l)) ∧
      IsSlabWeakSpatialDerivative I e (G l) (G (e::l)) ∧
      IsSlabWeakSpatialDerivative I e (β l) (β (e::l)) ∧
      ∀ i : Fin 3, IsSlabWeakSpatialDerivative I e (fun z => q l z i) (fun z => q (e::l) z i)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let c₃ (z : SpaceTime) := c z^3
    let A (l : List Space) (i : Fin 3) :=
      weakSpatialProductWord ρ (fun l z => q l z i) l -
      weakSpatialProductWord (fun z => v z i) p l
    let B (l : List Space) := weakSpatialProductWord c₃ p l -
      ∑ i : Fin 3, weakSpatialProductWord (fun z => v z i) (fun l z => q l z i) l
    ∀ l : List Space, l.length ≤ m →
      WeakBalanceOn I (p l) (fun z => WithLp.toLp 2 (fun i => A l i z)) (G l) ∧
      WeakBalanceOn I (ψ l) 0 (B l+β l) := by
  intro ρ c₃ A B l
  induction l with
  | nil =>
    intro _
    constructor
    · convert hMass using 1
      funext z
      ext i
      simp [A,vectorFlux,ρ,mul_comm]
    · convert hPotential using 1
      funext z
      simp [B,scalarFlux,c₃,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,
        EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  | cons e l ih =>
    intro hl
    have hl' : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    obtain ⟨hM,hP⟩ := ih hl'.le
    have h (j : List Space) (hj : j.length ≤ l.length) := hJets j e (hj.trans_lt hl')
    have h₀ := h l le_rfl
    refine ⟨hM.spatialDerivative h₀.1 (fun i => ?_) h₀.2.2.1,
      hP.spatialDerivative h₀.2.1 (fun _ => IsSlabWeakSpatialDerivative.zero I e) ?_⟩
    · simpa only [A,PiLp.toLp_apply] using
        (weakSpatialProductWord_derivative_contDiffOne_le hI (fun k hk => hρ k (hk.trans_lt hl')) (fun j hj => (h j hj).2.2.2.2 i)).sub
          (weakSpatialProductWord_derivative_contDiffOne_le hI (fun k hk => hV i k (hk.trans_lt hl')) (fun j hj => (h j hj).1))
    · apply IsSlabWeakSpatialDerivative.add _ h₀.2.2.2.1
      apply IsSlabWeakSpatialDerivative.sub
      · exact weakSpatialProductWord_derivative_contDiffOne_le hI (fun k hk => hc₃ k (hk.trans_lt hl')) (fun j hj => (h j hj).1)
      · exact weakSpatialDerivative_finsetSum Finset.univ (fun i _ =>
          weakSpatialProductWord_derivative_contDiffOne_le hI (fun k hk => hV i k (hk.trans_lt hl')) (fun j hj => (h j hj).2.2.2.2 i))

end ChaplyginBlowup.Acoustic
