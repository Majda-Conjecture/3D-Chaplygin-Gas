import ChaplyginBlowup.AcousticWeakFluxDerivative

/-! Ordered spatial Leibniz sums for the actual weak mass and potential equations. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem IsSlabWeakSpatialDerivative.listSum {D : Type*} (l : List D)
    {I : Set ℝ} {e : Space} {u w : D → SpaceTime → ℝ}
    (h : ∀ i ∈ l, IsSlabWeakSpatialDerivative I e (u i) (w i)) :
    IsSlabWeakSpatialDerivative I e (l.map u).sum (l.map w).sum := by
  induction l with
  | nil => exact IsSlabWeakSpatialDerivative.zero I e
  | cons i l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h i (List.mem_cons_self ..)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Each position is assigned to either the weak solution or the smooth coefficient. -/
def weakSpatialProductWord (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ)
    (l : List Space) : SpaceTime → ℝ :=
  ((derivativePartitions l).map (fun p z =>
    u p.2 z*orderedDerivative (p.1.map fun d => ((0,d) : SpaceTime)) a z)).sum

@[simp]
theorem weakSpatialProductWord_nil (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ) :
    weakSpatialProductWord a u [] = fun z => u [] z*a z := by
  simp [weakSpatialProductWord,derivativePartitions,orderedDerivative]

theorem weakSpatialProductWord_derivative {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} {e : Space} {l : List Space}
    (hu : ∀ j : List Space, j.length ≤ l.length → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    IsSlabWeakSpatialDerivative I e (weakSpatialProductWord a u l)
      (weakSpatialProductWord a u (e::l)) := by
  let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
  let P (p : List Space × List Space) : SpaceTime → ℝ := fun z => u p.2 z*A p.1 z
  let P₁ (p : List Space × List Space) := P (e::p.1,p.2)
  let P₂ (p : List Space × List Space) := P (p.1,e::p.2)
  have hTerm (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
      IsSlabWeakSpatialDerivative I e (P p) (P₁ p+P₂ p) := by
    have hLen := derivativePartitions_length hp
    have hA : ContDiffOn ℝ ∞ (A p.1) (Prod.fst ⁻¹' I) :=
      orderedDerivative_contDiffOn (hI.preimage continuous_fst) _ ha
    have hProduct := (hu p.2 (by omega)).mul_smooth hI hA
    change IsSlabWeakSpatialDerivative I e (P p) (fun z => P₂ p z+P₁ p z) at hProduct
    rw [show P₁ p+P₂ p = (fun z => P₂ p z+P₁ p z) from funext fun z => add_comm _ _]
    exact hProduct
  have hNext : weakSpatialProductWord a u (e::l) =
      ((derivativePartitions l).map (fun p => P₁ p+P₂ p)).sum := by
    change ((derivativePartitions (e::l)).map P).sum = _
    simp only [derivativePartitions,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    change ((derivativePartitions l).map P₁).sum+((derivativePartitions l).map P₂).sum = _
    rw [List.sum_map_add]
  rw [hNext]
  exact IsSlabWeakSpatialDerivative.listSum (derivativePartitions l) hTerm

/-- The weak identities equivalent to differentiating both conservative acoustic
equations through the supplied finite order. The same pressure potential is used
in every word and the two fluxes contain their complete Leibniz sums. -/
theorem weak_acoustic_spatialWords {I : Set ℝ} (hI : IsOpen I) {m : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' I)) (hc₀ : ∀ z ∈ Prod.fst ⁻¹' I, c z ≠ 0)
    (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' I))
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
  have hρ : ContDiffOn ℝ ∞ ρ (Prod.fst ⁻¹' I) := hc.inv hc₀
  have hV (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => v z i) (Prod.fst ⁻¹' I) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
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
        (weakSpatialProductWord_derivative hI hρ (fun j hj => (h j hj).2.2.2.2 i)).sub
          (weakSpatialProductWord_derivative hI (hV i) (fun j hj => (h j hj).1))
    · apply IsSlabWeakSpatialDerivative.add _ h₀.2.2.2.1
      apply IsSlabWeakSpatialDerivative.sub
      · exact weakSpatialProductWord_derivative hI (hc.pow 3) (fun j hj => (h j hj).1)
      · exact weakSpatialDerivative_finsetSum Finset.univ (fun i _ =>
          weakSpatialProductWord_derivative hI (hV i) (fun j hj => (h j hj).2.2.2.2 i))

end ChaplyginBlowup.Acoustic
