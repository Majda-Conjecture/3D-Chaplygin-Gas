import ChaplyginBlowup.SlabSobolevFromSlices
import ChaplyginBlowup.FiniteHilbertMatrixProduct
import ChaplyginBlowup.JacobiEulerianRateBound
import ChaplyginBlowup.SmoothBilinearSobolev
import ChaplyginBlowup.SpatialOperatorEntries

/-! The two-endpoint product inequality in Dz, for the actual
pointwise action of a spatial matrix on the same physical field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2700000 in
private theorem exists_matrixProduct_slice_words :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (A : Space → Space →L[ℝ] Space) (hA : ContDiff ℝ ∞ A)
      (X : List Space → SpatialL2), HasSpatialWeakDerivativesTo m X →
    let a := fun l => orderedDerivative l (spatialOperatorEntries ∘ A)
    (∀ i : List (Fin 3), i.length ≤ m → MemLp (a (i.map axis)) 2 (volume : Measure Space)) →
    ∃ V : List Space → SpatialL2, HasSpatialWeakDerivativesTo m V ∧
      ((V [] : Space → Space) =ᵐ[volume] fun x => A x (X [] x)) ∧
      ∀ {j : ℕ}, b ≤ j → j ≤ m → ∀ {N₀ N₁ F₀ F₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → 0 ≤ F₀ → 0 ≤ F₁ →
        (∀ i : List (Fin 3), i.length ≤ b → lpNorm (a (i.map axis)) 2 volume ≤ N₀) →
        (∀ i : List (Fin 3), i.length ≤ j → lpNorm (a (i.map axis)) 2 volume ≤ N₁) →
        (∀ k ≤ b, spatialWordMaximum X k ≤ F₀) → (∀ k ≤ j, spatialWordMaximum X k ≤ F₁) →
        ∀ i : List (Fin 3), i.length ≤ j → ‖V (i.map axis)‖ ≤
          (2:ℝ)^j*C*(N₁*F₀+N₀*F₁) :=
  exists_hilbertMatrixProduct_slice_words (EuclideanSpace.basisFun (Fin 3) ℝ)

set_option maxHeartbeats 3500000 in
theorem exists_materialMatrix_slab_product_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (A : SpaceTime → Space →L[ℝ] Space) (X : List Space → spaceFirstL2 T)
      (Y : TimeL2 T SpatialL2) {N₀ N₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → HasSpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Y t x = A (t,x) ((slabSpatialSlices T).symm (X []) t x)) →
    (∀ᵐ t ∂timeMeasure T,
      let f (x : Space) := A (t,x)
      let a (i : List (Fin 3)) := orderedDerivative (i.map axis) (spatialOperatorEntries ∘ f)
      ContDiff ℝ ∞ f ∧
      (∀ i, i.length ≤ m → MemLp (a i) 2 (volume : Measure Space)) ∧
      (∀ i, i.length ≤ b → lpNorm (a i) 2 volume ≤ N₀) ∧
      (∀ i, i.length ≤ m → lpNorm (a i) 2 volume ≤ N₁)) →
    ∃ V : List Space → spaceFirstL2 T, V [] = slabSpatialSlices T Y ∧ HasSpatialWeakDerivativesTo m V ∧
      labelTimeSobolevNorm V b ≤ (2:ℝ)^b*((2:ℝ)^b*C*(2*N₀))*((3:ℝ)^(b+1)*labelTimeSobolevNorm X b) ∧
      labelTimeSobolevNorm V m ≤ (2:ℝ)^m*((2:ℝ)^m*C)*((3:ℝ)^(m+1)*
        (N₁*labelTimeSobolevNorm X b+N₀*labelTimeSobolevNorm X m)) := by
  obtain ⟨C,hC,hWord⟩ := exists_matrixProduct_slice_words
  refine ⟨C,hC,?_⟩
  intro T b m hb hbm A X Y N₀ N₁ hN₀ hN₁ hX hY hA
  let lo := spatialWordTimeControl X b
  let hi := spatialWordTimeControl X m
  let c₀ := (2:ℝ)^b*C*(2*N₀)
  let c₁ := (2:ℝ)^m*C
  let L : TimeL2 T ℝ := c₀ • lo
  let H : TimeL2 T ℝ := c₁ • (N₁ • lo+N₀ • hi)
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hSlice : ∀ᵐ t ∂timeMeasure T, ∃ W : List Space → SpatialL2, W [] = Y t ∧
      HasSpatialWeakDerivativesTo m W ∧
      (∀ i : List (Fin 3), i.length ≤ b → ‖W (i.map axis)‖ ≤ L t) ∧
      (∀ i : List (Fin 3), i.length ≤ m → ‖W (i.map axis)‖ ≤ H t) := by
    filter_upwards [hY,hA,ae_coordinateWord_weakDerivative_slices hX,spatialWordTimeControl_dominates X b,
      spatialWordTimeControl_dominates X m,Lp.coeFn_smul c₀ lo,Lp.coeFn_smul c₁ (N₁ • lo+N₀ • hi),
      Lp.coeFn_add (N₁ • lo) (N₀ • hi),Lp.coeFn_smul N₁ lo,Lp.coeFn_smul N₀ hi]
      with t hy ha hder hlo hhi hl hh hs₀ hs₁ hs₂
    obtain ⟨ha,hm,hb₀,hm₁⟩ := ha
    let raw (l : List Space) := (slabSpatialSlices T).symm (X l) t
    let x (l : List Space) := coordinateJetEvaluation l (fun w : List (Fin 3) => raw (w.map axis))
    have hx : HasSpatialWeakDerivativesTo m x := fun l e h => coordinateJetEvaluation_finiteWeakDerivative _ hder l h e
    have hEq (k : ℕ) : spatialWordMaximum x k = spatialWordMaximum raw k := by
      simp only [spatialWordMaximum,x,coordinateJetEvaluation_map_axis]
    obtain ⟨W,hW,hBase,hE⟩ := hWord hb hbm _ ha x hx hm
    have hLo (k : ℕ) (hk : k ≤ b) : spatialWordMaximum x k ≤ lo t := (hEq k).trans_le (hlo.2 k hk)
    have hHi (k : ℕ) (hk : k ≤ m) : spatialWordMaximum x k ≤ hi t := (hEq k).trans_le (hhi.2 k hk)
    have hy' : (Y t : Space → Space) =ᵐ[volume] (fun u : Space => A (t,u) (x [] u)) := hy
    refine ⟨W,Lp.ext (hBase.trans hy'.symm),hW,?_,?_⟩
    · intro i h
      change L t = c₀*lo t at hl
      exact (hE le_rfl hbm hN₀ hN₀.le hlo.1 hlo.1 hb₀ hb₀ hLo hLo i h).trans_eq (by rw [hl]; dsimp only [c₀]; ring)
    · intro i h
      change H t = c₁*(N₁ • lo+N₀ • hi) t at hh
      rw [hh,show (N₁ • lo+N₀ • hi) t = (N₁ • lo) t+(N₀ • hi) t from hs₀,
        show (N₁ • lo) t = N₁*lo t from hs₁,show (N₀ • hi) t = N₀*hi t from hs₂]
      exact hE hbm le_rfl hN₀ hN₁ hlo.1 hhi.1 hb₀ hm₁ hLo hHi i h
  obtain ⟨V,hV₀,hV,hl,hh⟩ := exists_slabSobolev_of_slice_word_estimates hbm Y L H hSlice
  have hbnd (k : ℕ) := norm_spatialWordTimeControl_le_of_wordMaximum X k (labelTimeSobolevNorm_nonneg X k)
    (fun _ h => spatialWordMaximum_le_labelTimeSobolevNorm X h)
  have hlo : ‖lo‖ ≤ (3:ℝ)^(m+1)*labelTimeSobolevNorm X b := (hbnd b).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hbm))
      (labelTimeSobolevNorm_nonneg _ _))
  have hHi : ‖N₁ • lo+N₀ • hi‖ ≤ (3:ℝ)^(m+1)*(N₁*labelTimeSobolevNorm X b+N₀*labelTimeSobolevNorm X m) := calc
    _ ≤ ‖N₁ • lo‖+‖N₀ • hi‖ := norm_add_le _ _
    _ = N₁*‖lo‖+N₀*‖hi‖ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg hN₁,Real.norm_of_nonneg hN₀.le]
    _ ≤ N₁*((3:ℝ)^(m+1)*labelTimeSobolevNorm X b)+N₀*((3:ℝ)^(m+1)*labelTimeSobolevNorm X m) :=
      add_le_add (mul_le_mul_of_nonneg_left hlo hN₁) (mul_le_mul_of_nonneg_left (hbnd m) hN₀.le)
    _ = _ := by ring
  refine ⟨V,hV₀,hV,?_,?_⟩
  · change labelTimeSobolevNorm V b ≤ (2:ℝ)^b*‖c₀ • lo‖ at hl
    rw [norm_smul,Real.norm_of_nonneg hc₀,← mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (hbnd b) (mul_nonneg (by positivity) hc₀))
  · change labelTimeSobolevNorm V m ≤ (2:ℝ)^m*‖c₁ • (N₁ • lo+N₀ • hi)‖ at hh
    rw [norm_smul,Real.norm_of_nonneg hc₁,← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hHi (mul_nonneg (by positivity) hc₁))

end ChaplyginBlowup.Acoustic
