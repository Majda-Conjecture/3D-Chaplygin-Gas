import ChaplyginBlowup.SpatialOperatorEntries
import ChaplyginBlowup.PhysicalMassProjection
import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! The coefficient in the projected equation and its spatial
perturbation have the same positive-order derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem orderedDerivative_const_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E) (l : List Space) (h : l ≠ []) :
    orderedDerivative l (fun _ : Space => A) = 0 := by
  cases l with
  | nil => exact (h rfl).elim
  | cons e l =>
    clear h
    induction l generalizing e with
    | nil =>
      funext x
      change fderiv ℝ (fun _ : Space => A) x e = 0
      rw [fderiv_const_apply,zero_apply]
    | cons d ds ih =>
      rw [orderedDerivative,ih d]
      funext x
      change fderiv ℝ (0 : Space → E) x e = 0
      rw [fderiv_zero,Pi.zero_apply,zero_apply]

set_option maxHeartbeats 11000000 in
theorem exists_piolaCoefficientPerturbation_jets {T B₀ B₁ : ℝ} {b m : ℕ}
    {F : SpaceTime → Space →L[ℝ] Space} (Fbase : Space →L[ℝ] Space)
    (hF : ContDiffOn ℝ ∞ F (slabInterior T : Set SpaceTime))
    (C : List Space → SpaceTime → Space →L[ℝ] Space)
    (hC : ∀ l, EqOn (C l) (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F)
      (slabInterior T : Set SpaceTime))
    (hBudget : ∀ᵐ t ∂timeMeasure T,
      let a (x : Space) := spatialOperatorEntries (F (t,x)-Fbase)
      (∀ J : List (Fin 3), J.length ≤ m →
        MemLp (orderedDerivative (J.map axis) a) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (J.map axis) a) 2 volume ≤ B₁) ∧
      ∀ J : List (Fin 3), J.length ≤ b →
        lpNorm (orderedDerivative (J.map axis) a) 2 volume ≤ B₀) :
    ∃ C₀ : List Space → SpaceTime → Space →L[ℝ] Space,
      let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
      ∀ᵐ t ∂timeMeasure T,
        (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
        (∀ j, ContDiff ℝ ∞ (a t j)) ∧
        (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
        (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
        (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ B₀) ∧
        ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ B₁ := by
  let C₀ (j : List Space) (z : SpaceTime) :=
    orderedDerivative j (fun x => F (z.1,x)-Fbase) z.2
  refine ⟨C₀,?_⟩
  filter_upwards [ae_timeInterior T,hBudget] with t ht h
  let Ft (x : Space) := F (t,x)
  let W (x : Space) := Ft x-Fbase
  let A := spatialOperatorEntries ∘ W
  have hFt : ContDiff ℝ ∞ Ft := contDiffOn_univ.mp (hF.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hW : ContDiff ℝ ∞ W := hFt.sub contDiff_const
  have hA : ContDiff ℝ ∞ A := spatialOperatorEntries.contDiff.comp hW
  have hEntry (j : List Space) :
      (fun x => spatialOperatorEntries (C₀ j (t,x))) = orderedDerivative j A :=
    funext fun x => (orderedDerivative_operatorEntries_on isOpen_univ j hW.contDiffOn (mem_univ x)).symm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j hj x
    have hz : (t,x) ∈ (slabInterior T : Set SpaceTime) := ⟨ht,mem_univ x⟩
    rw [hC j hz]
    have hSlice := orderedDerivativeWithin_spaceSlice isOpen_Ioo.uniqueDiffOn hF ht j x
    rw [orderedDerivativeWithin_eqOn_open (slabInterior T).isOpen
      (by exact Subset.rfl) (j.map fun e => ((0,e) : SpaceTime)) F hz] at hSlice
    rw [hSlice]
    change orderedDerivative j W x = orderedDerivative j Ft x
    rw [orderedDerivative_sub isOpen_univ j hFt.contDiffOn contDiffOn_const (mem_univ x),
      orderedDerivative_const_nonempty Fbase j hj]
    simp only [Pi.zero_apply,sub_zero]
  · intro j
    rw [hEntry]
    exact contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ j hA.contDiffOn)
  · intro j e x
    rw [hEntry j]
    exact congrFun (hEntry (e::j)).symm x
  · intro j hj
    rw [hEntry]
    exact orderedDerivative_memLp_of_spatial_coordinates hA (fun l hl => (h.1 l hl).1) j hj
  · intro j hj
    rw [hEntry]
    exact h.2 j hj
  · intro j hj
    rw [hEntry]
    exact (h.1 j hj).2

end ChaplyginBlowup.Acoustic
