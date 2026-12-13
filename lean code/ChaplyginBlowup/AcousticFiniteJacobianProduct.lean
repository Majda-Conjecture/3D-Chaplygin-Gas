import ChaplyginBlowup.AcousticFiniteLocalLower

/-! Products with the physical velocity Jacobian use its highest
coefficient words in spatial L². -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
/-- A linear action of the actual velocity Jacobian on a finite acoustic
jet only uses velocity derivatives through `m+1`. -/
theorem exists_acousticJacobianAction_slice_words
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (A : (Space →L[ℝ] Space) →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 5 ≤ m →
    ∀ (v : Space → Space), ContDiff ℝ ∞ v →
    ∀ (X : List Space → EnergySpace), HasSpatialWeakDerivativesTo m X →
    ∀ {N M : ℝ}, 0 < N → 0 ≤ M →
      (∀ j ≤ m+1, MemLp (iteratedFDeriv ℝ j v) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j v) 2 volume ≤ N) →
      (∀ j ≤ m, spatialWordMaximum X j ≤ M) →
      ∃ Y : List Space → EnergySpace, HasSpatialWeakDerivativesTo m Y ∧
        ((Y [] : Space → AcousticFibre) =ᵐ[volume] fun x => A (fderiv ℝ v x) (X [] x)) ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ (2:ℝ)^m*C*N*M := by
  obtain ⟨K,hK,hProduct⟩ := exists_hilbertMatrixProduct_slice_words basis
  let L := (hilbertOperatorEntries basis).comp A
  let D := 1+‖L‖
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨2*K*D,mul_pos (mul_pos (by norm_num) hK) hD,?_⟩
  intro m hm v hv X hX N M hN hM hV hXmax
  let F (x : Space) := A (fderiv ℝ v x)
  have hv₁ : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ F := A.contDiff.comp hv₁
  have hCoeff (w : List (Fin 3)) (hw : w.length ≤ m) :
      let d := orderedDerivative (w.map axis) (hilbertOperatorEntries basis ∘ F)
      MemLp d 2 (volume : Measure Space) ∧ lpNorm d 2 volume ≤ D*N := by
    intro d
    have hV' := hV (w.length+1) (Nat.succ_le_succ hw)
    have hVd := lpNorm_fderiv_coordinate_le hv w hV'.1
    have hL := orderedDerivative_linearLp L hv₁ (w.map axis) hVd.1
    refine ⟨hL.1,hL.2.trans ?_⟩
    have hLD : ‖L‖ ≤ D := le_add_of_nonneg_left zero_le_one
    exact mul_le_mul hLD (hVd.2.trans hV'.2) lpNorm_nonneg hD.le
  obtain ⟨Y,hY,hY₀,hYmax⟩ := hProduct hm le_rfl F hF X hX (fun w hw => (hCoeff w hw).1)
  refine ⟨Y,hY,hY₀,?_⟩
  intro w hw
  exact (hYmax le_rfl le_rfl (mul_pos hD hN) (mul_nonneg hD.le hN.le) hM hM
    (fun v hv => (hCoeff v hv).2) (fun v hv => (hCoeff v hv).2) hXmax hXmax w hw).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
