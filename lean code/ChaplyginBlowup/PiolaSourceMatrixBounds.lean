import ChaplyginBlowup.PiolaLabelNormBounds

/-! Bounds for the two matrices that act on the physical Jacobi sources
after pullback by the flow. The coefficient of G₀ is the adjoint flow
differential and the additional coefficient of G₁ contains the adjoint
velocity Jacobian. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13000000 in
theorem exists_piolaSourceMatrix_coordinateL2_bounds :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F J : Space → Space →L[ℝ] Space), ContDiff ℝ ∞ F → ContDiff ℝ ∞ J →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m → ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    let f (x : Space) := spatialOperatorEntries (F x-1)
    let g (x : Space) := spatialOperatorEntries (J x)
    CoordinateL2Bound f b A₀ → CoordinateL2Bound g b A₀ →
    CoordinateL2Bound f m A₁ → CoordinateL2Bound g m A₁ →
    let B := C*(1+(2:ℝ)^m*A₀)*A₁
    CoordinateL2Bound (fun x => spatialOperatorEntries ((F x).adjoint-1)) m B ∧
    CoordinateL2Bound (fun x => spatialOperatorEntries ((F x).adjoint.comp (J x).adjoint)) m B := by
  obtain ⟨K,hK,hProduct⟩ := exists_tame_smoothBilinear_wordLp_bound
    (K := SpatialMatrixEntries) (L := SpatialMatrixEntries) (E := SpatialMatrixEntries)
  let adj := spatialMatrixEntryAdjoint
  let a := max 1 ‖adj‖
  let P := spatialMatrixEntryProduct
  let I := spatialOperatorEntries (1 : Space →L[ℝ] Space)
  let d := ‖P I‖*a
  let k := K*‖P‖*a^2
  let C := 1+a+d+k
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hd : 0 ≤ d := mul_nonneg (norm_nonneg _) ha₀
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg hK.le (norm_nonneg P)) (sq_nonneg a)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro F J hF hJ b m hb hbm A₀ A₁ hA₀ hA₁ f g hf₀ hg₀ hf₁ hg₁ B
  let U := adj ∘ f
  let V := adj ∘ g
  have hf : ContDiff ℝ ∞ f := spatialOperatorEntries.contDiff.comp (hF.sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := spatialOperatorEntries.contDiff.comp hJ
  have hU : ContDiff ℝ ∞ U := adj.contDiff.comp hf
  have hV : ContDiff ℝ ∞ V := adj.contDiff.comp hg
  have hBound {w : Space → SpatialMatrixEntries} (hw : ContDiff ℝ ∞ w)
      {r : ℕ} {A : ℝ} (hA : 0 ≤ A) (h : CoordinateL2Bound w r A) :
      CoordinateL2Bound (adj ∘ w) r (a*A) := by
    intro l hl
    obtain ⟨hLp,hNorm⟩ := (h.map adj hw) l hl
    exact ⟨hLp,hNorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)⟩
  have hU₀ := hBound hf hA₀.le hf₀
  have hV₀ := hBound hg hA₀.le hg₀
  have hU₁ := hBound hf hA₁ hf₁
  have hV₁ := hBound hg hA₁ hg₁
  have hAdj (x : Space) : U x = spatialOperatorEntries ((F x).adjoint-1) := by
    let A : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
    change spatialMatrixEntryAdjoint (spatialOperatorEntries (F x-1)) = spatialOperatorEntries (A (F x)-1)
    rw [spatialMatrixEntryAdjoint_of_operator]
    change spatialOperatorEntries (A (F x-1)) = _
    rw [A.map_sub]
    exact congrArg (fun X : Space →L[ℝ] Space => spatialOperatorEntries (A (F x)-X))
      (ContinuousLinearMap.adjoint_one : ((1 : Space →L[ℝ] Space).adjoint) = 1)
  have hVeq (x : Space) : V x = spatialOperatorEntries (J x).adjoint :=
    spatialMatrixEntryAdjoint_of_operator _
  have hC₀ : a ≤ C := by dsimp only [C]; linarith only [hd,hk]
  let W := (2:ℝ)^m*A₀
  have hW : 0 ≤ W := mul_nonneg (by positivity) hA₀.le
  have hC : 0 ≤ C := ha₀.trans hC₀
  have hA : a*A₁ ≤ B := by
    apply mul_le_mul_of_nonneg_right _ hA₁
    exact hC₀.trans (le_mul_of_one_le_right hC (le_add_of_nonneg_right hW))
  refine ⟨fun l hl => ?_,?_⟩
  · rw [← funext hAdj]
    exact ⟨(hU₁ l hl).1,(hU₁ l hl).2.trans hA⟩
  · let M (x : Space) := P (U x) (V x)
    let L := P I
    have hBil : CoordinateL2Bound M m (k*W*A₁) := by
      intro l hl
      have hLow : 0 < a*A₀ := mul_pos (zero_lt_one.trans_le ha) hA₀
      obtain ⟨hLp,hNorm⟩ := hProduct U V hU hV P hb hbm hLow hLow
        (fun w hw => ⟨(hU₁ w hw).1,(hV₁ w hw).1,(hU₁ w hw).2,(hV₁ w hw).2⟩)
        (fun w hw => ⟨(hU₀ w hw).2,(hV₀ w hw).2⟩) l hl
      refine ⟨hLp,hNorm.trans ?_⟩
      have hMax : max ((a*A₁)*(a*A₀)) ((a*A₀)*(a*A₁)) = (a*A₀)*(a*A₁) :=
        max_eq_right (le_of_eq (mul_comm _ _))
      rw [hMax]
      calc
        _ ≤ (2:ℝ)^m*(K*‖P‖*((a*A₀)*(a*A₁))) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
        _ = k*W*A₁ := by dsimp only [k,W]; ring
    have hLinear : CoordinateL2Bound (L ∘ V) m (d*A₁) := by
      rw [show d*A₁ = ‖L‖*(a*A₁) by dsimp only [d,L]; ring]
      exact hV₁.map L hV
    have hM : ContDiff ℝ ∞ M := (P.contDiff.comp hU).clm_apply hV
    have hSum := hBil.add hM (L.contDiff.comp hV) hLinear
    have hEq : (fun x => spatialOperatorEntries ((F x).adjoint.comp (J x).adjoint)) = M+(L ∘ V) := by
      funext x
      have he : U x+I = spatialOperatorEntries (F x).adjoint := by
        rw [hAdj,← map_add,sub_add_cancel]
      change spatialOperatorEntries ((F x).adjoint*(J x).adjoint) = P (U x) (V x)+P I (V x)
      rw [← add_apply,← map_add,he,hVeq,spatialMatrixEntryProduct_of_operators]
    rw [hEq]
    intro l hl
    refine ⟨(hSum l hl).1,(hSum l hl).2.trans ?_⟩
    have hdC : d ≤ C := by dsimp only [C]; linarith only [ha₀,hk]
    have hkC : k ≤ C := by dsimp only [C]; linarith only [ha₀,hd]
    calc
      k*W*A₁+d*A₁ = (k*W+d)*A₁ := by ring
      _ ≤ (C*W+C)*A₁ := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hkC hW) hdC) hA₁
      _ = B := by dsimp only [B,W]; ring

end ChaplyginBlowup.Acoustic
