import ChaplyginBlowup.SobolevData
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.WeakFourierDerivatives
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! Integer initial Sobolev norms and coordinate derivatives use the
same normalization as the real-order norm in the main theorem. -/

noncomputable section

open MeasureTheory Finset
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

theorem hsSq_nat_eq_coordinateL2 {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (m : ℕ)
    (hMem : ∀ l : List (Fin 3), l.length ≤ m →
      MemLp (orderedDerivative (l.map axis) f) 2 (volume : Measure Space)) :
    hsSq m f = ENNReal.ofReal (∑ k ∈ range (m+1), (m.choose k:ℝ) *
      ∑ l : Fin k → Fin 3, lpNorm (orderedDerivative ((List.ofFn l).map axis) f) 2
        (volume : Measure Space)^2) := by
  obtain ⟨J,hRep,hWeak⟩ := exists_smoothSpatialL2Jets hf m hMem
  let toComplex := Complex.ofRealCLM.compLpL 2 (volume : Measure Space)
  let U (l : List Space) : Sobolev.SpatialL2 := toComplex (J l)
  have hU : HasSpatialWeakDerivativesTo m U := by
    intro l e hl
    exact IsSpatialWeakDerivative.compLpL (hWeak l hl e) Complex.ofRealCLM
  have hUrep (l : List Space) (hl : l.length ≤ m) :
      (U l : Space → ℂ) =ᵐ[volume] fun x => Complex.ofReal (orderedDerivative l f x) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (J l),
      hRep l hl] with x hx hJ
    exact hx.trans (congrArg Complex.ofReal hJ)
  have hNorm (l : List Space) (hl : l.length ≤ m) :
      ‖U l‖ = lpNorm (orderedDerivative l f) 2 (volume : Measure Space) := by
    have hm := (Lp.memLp (J l)).ae_eq (hRep l hl)
    rw [Lp.norm_def,← toReal_eLpNorm hm.1]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [hUrep l hl] with x hx
    rw [hx,Complex.norm_real]
  obtain ⟨G,hG,hGnorm⟩ := Sobolev.exists_weightedTransform_of_weakCoordinateJets m U hU
  obtain ⟨X,H,hX,hH,hHnorm⟩ := Sobolev.exists_weighted_transform_of_compact m hf hc
  have hXU : X = U [] := Lp.ext (hX.trans (hUrep [] (Nat.zero_le m)).symm)
  rw [hXU] at hH
  have hGH : G = H := Lp.ext (hG.trans hH.symm)
  calc
    hsSq m f = ENNReal.ofReal (‖G‖^2) := by
      rw [hGH,hHnorm,ENNReal.ofReal_toReal (hsSq_lt_top m hf hc).ne]
    _ = _ := by
      apply congrArg ENNReal.ofReal
      rw [hGnorm]
      apply sum_congr rfl
      intro k hk
      congr 1
      apply sum_congr rfl
      intro l _
      have hl : ((List.ofFn l).map axis).length ≤ m := by
        simpa only [List.length_map,List.length_ofFn] using Nat.lt_succ_iff.mp (mem_range.mp hk)
      have he : List.ofFn (fun j => axis (l j)) = (List.ofFn l).map axis := by
        simp only [List.map_ofFn,Function.comp_def]
      rw [he,hNorm _ hl]

end ChaplyginBlowup
