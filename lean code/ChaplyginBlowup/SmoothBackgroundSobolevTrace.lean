import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SmoothFourierCoefficientWords

/-! The geometry estimates use the Fréchet derivatives of the same
smooth background that appears in the physical Sobolev trace. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13500000 in
theorem iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {n m : ℕ} (hn : n ≤ m)
    (L : E →L[ℝ] F) (U : List Space → Trace T (HilbertSpatialL2 E))
    (f : Icc (0:ℝ) T → Space → E) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (h₀ : ∀ t, (U [] t : Space → E) =ᵐ[volume] f t) (t : Icc (0:ℝ) T) :
    let g := L ∘ f t
    MemLp (iteratedFDeriv ℝ n g) 2 (volume : Measure Space) ∧
    lpNorm (iteratedFDeriv ℝ n g) 2 volume ≤ (3:ℝ)^n*(‖L‖*‖spatialSobolevTraceSize U m‖) := by
  intro g
  have hRep (l : List Space) (hl : l.length ≤ m) :
      (U l t : Space → E) =ᵐ[volume] orderedDerivative l (f t) := by
    induction l with
    | nil => exact h₀ t
    | cons e l ih =>
      have hLen : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      have hₗ := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hf t).contDiffOn)
      exact (hU t l e hLen).ae_eq_fderiv_of_contDiff hₗ (ih hLen.le)
  let A := L.compLpL 2 (volume : Measure Space)
  have hWord (I : Fin n → Fin 3) :
      let l := (List.ofFn I).map axis
      MemLp (orderedDerivative l g) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative l g) 2 volume ≤ ‖L‖*‖spatialSobolevTraceSize U m‖ := by
    intro l
    have hLen : l.length ≤ m := by simpa only [l,List.length_map,List.length_ofFn] using hn
    have hAe : (A (U l t) : Space → F) =ᵐ[volume] orderedDerivative l g := by
      filter_upwards [L.coeFn_compLpL (U l t),hRep l hLen] with x h₁ h₂
      change A (U l t) x = _ at h₁
      rw [h₁,h₂]
      exact (orderedDerivative_map isOpen_univ l L (hf t).contDiffOn (mem_univ x)).symm
    have hM := (Lp.memLp (A (U l t))).ae_eq hAe
    have hOp : ‖A (U l t)‖ ≤ ‖L‖*‖U l t‖ := A.le_of_opNorm_le L.norm_compLpL_le _
    have hSob : ‖U l t‖ ≤ ‖spatialSobolevTraceSize U m‖ :=
      ((U l).norm_coe_le_norm t).trans (norm_coordinate_traceWord_le_sobolevTraceSize U hn I)
    have hBound := hOp.trans (mul_le_mul_of_nonneg_left hSob (norm_nonneg _))
    rw [Lp.norm_def,eLpNorm_congr_ae hAe,toReal_eLpNorm hM.1] at hBound
    exact ⟨hM,hBound⟩
  obtain ⟨hMem,hSum⟩ := iteratedFDeriv_memLp_of_coordinateWord n (L.contDiff.comp (hf t))
    (fun I => (hWord I).1)
  refine ⟨hMem,hSum.trans ((sum_le_sum fun I _ => (hWord I).2).trans_eq ?_)⟩
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end ChaplyginBlowup.Acoustic
