import ChaplyginBlowup.SeedGevreyWordLimit
import ChaplyginBlowup.PhysicalCoordinateSobolevTrace
import ChaplyginBlowup.OpenAIGeometry.UnshiftedGevreyConvolution

/-! A fixed Gevrey radius gives each integer Sobolev bound on the
actual continuous trace, with constants independent of the slab and amplitude. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Sobolev TimeSobolev

theorem exists_gevrey_coordinateWord_uniform (b m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] {M : ℝ}, 0 ≤ M →
      ∀ (Y : List (Fin 3) → E),
        (∀ N, gevreyPartialNorm b N r Y ≤ M) →
        ∀ l : List (Fin 3), l.length ≤ m → ‖Y l‖ ≤ C*M := by
  let C := ∑ k ∈ range (m+1), (seedGevreyWeight r k)⁻¹
  have hWeight (k : ℕ) : 0 < (seedGevreyWeight r k)⁻¹ := inv_pos.mpr (OpenAIWord.weight_pos hr k)
  have hTerm (k : ℕ) (hk : k ≤ m) : (seedGevreyWeight r k)⁻¹ ≤ C :=
    single_le_sum (f := fun j => (seedGevreyWeight r j)⁻¹)
      (fun j _ => (hWeight j).le) (mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨C,(hWeight 0).trans_le (hTerm 0 (Nat.zero_le _)),?_⟩
  intro E _ M hM Y hY l hl
  calc
    _ ≤ M/seedGevreyWeight r l.length := norm_coordinateJet_le_of_gevreyPartialNorm b l hr Y (hY _)
    _ = (seedGevreyWeight r l.length)⁻¹*M := by rw [div_eq_mul_inv,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hTerm l.length hl) hM

theorem exists_gevrey_realComponent_sobolevTrace (b m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] {T M : ℝ}, 0 ≤ M →
      ∀ (P : E →L[ℝ] ℝ) (f : Icc (0:ℝ) T → Space → E),
        (∀ t, ContDiff ℝ ∞ (f t)) →
        ∀ (U : List (Fin 3) → Trace T (HilbertSpatialL2 E)),
          (∀ l t, (U l t : Space → E) =ᵐ[volume] orderedDerivative (l.map axis) (f t)) →
          (∀ t N, gevreyPartialNorm b N r (fun l => U l t) ≤ M) →
          let A := (Complex.ofRealCLM.comp P).compLpL 2 (volume : Measure Space)
          ∃ G : Trace T Sobolev.SpatialL2, ‖G‖ ≤ C*‖A‖*M ∧
            ∀ t : Icc (0:ℝ) T,
              IsWeightedTransform m (A (U [] t)) (G t) ∧
              (A (U [] t) : Space → ℂ) =ᵐ[volume] fun x => Complex.ofReal (P (f t x)) := by
  obtain ⟨K,hK,hWord⟩ := exists_gevrey_coordinateWord_uniform b m hr
  let C := (2:ℝ)^m*K
  refine ⟨C,mul_pos (pow_pos zero_lt_two _) hK,?_⟩
  intro E _ _ _ T M hM P f hf U hU hN A
  obtain ⟨G,hG,hActual⟩ := exists_weightedTransform_trace_of_physicalCoordinatePaths
    (mul_nonneg hK.le hM) m P f hf U hU (fun l hl t => hWord hM _ (hN t) l hl)
  exact ⟨G,hG.trans_eq (by dsimp only [C] <;> ring),hActual⟩

end ChaplyginBlowup.Seed
