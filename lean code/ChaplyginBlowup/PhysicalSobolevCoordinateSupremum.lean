import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! The physical continuous representative has the actual two-derivative
Sobolev bound, with no choice of a different solution or time slice. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7500000 in
theorem exists_norm_coordinateRepresentative_le_spatialSobolevTraceSize
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (q : ℕ) (U : List Space → Trace T (HilbertSpatialL2 E)),
      (∀ t, HasSpatialWeakDerivativesTo (q+2) (fun w => U w t)) →
      ∀ (w : List (Fin 3)), w.length ≤ q →
      ∀ (t : Icc (0:ℝ) T) (u : Space → E), Continuous u →
      ((U (w.map axis) t : Space → E) =ᵐ[volume] u) →
      ∀ x, ‖u x‖ ≤ C*‖spatialSobolevTraceSize U (q+2)‖ := by
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  refine ⟨12*C,by positivity,?_⟩
  intro T q U hU w hw t u hu hu₀ x
  let m := q+2
  let A := ‖spatialSobolevTraceSize U m‖
  have hCap (k : List (Fin 3)) (hk : k.length ≤ m) :
      ‖U (k.map axis) t‖ ≤ A := by
    refine ((U (k.map axis)).norm_coe_le_norm t).trans ?_
    simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize U hk k.get
  have hW : (w.map axis).length+2 ≤ m := by simpa only [List.length_map,m] using Nat.add_le_add_right hw 2
  have hD := (hSup (fun w => U w t) m (fun w h e => hU t w e h) (w.map axis) hW).1
  have hAE : ∀ᵐ y : Space ∂volume, ‖u y‖ ≤ (12*C)*A := by
    filter_upwards [hD,hu₀] with y hy he
    rw [← he]
    refine hy.trans ?_
    calc
      _ ≤ C*∑ _i : Fin 3, (A+2*A+A) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add (add_le_add (hCap w (by dsimp only [m]; omega))
          (mul_le_mul_of_nonneg_left (hCap (i::w) (by simp only [List.length_cons,m]; omega)) zero_le_two))
          (hCap (i::i::w) (by simp only [List.length_cons,m]; omega))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  let S := {y : Space | ‖u y‖ ≤ (12*C)*A}
  have hs : IsClosed S := isClosed_le hu.norm continuous_const
  have hd : Dense S := Measure.dense_of_ae hAE
  have hAll : S = univ := hs.closure_eq.symm.trans hd.closure_eq
  exact show x ∈ S by rw [hAll]; exact mem_univ x

end ChaplyginBlowup.Acoustic
