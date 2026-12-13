import ChaplyginBlowup.WeakSobolevTameProduct
import ChaplyginBlowup.SpatialMollifierJetFields
import ChaplyginBlowup.ProjectedSpatialMollifier
import ChaplyginBlowup.CoordinateDerivativeTensors
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A finite set of actual L² weak derivatives controls the essential
supremum of the field. Mollification costs no derivative order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private theorem spatialMollifierJet_eq_of_finite_weakDerivatives (n m : ℕ)
    (u : List Space → HilbertSpatialL2 K)
    (hu : ∀ l : List Space, l.length < m → ∀ e, IsSpatialWeakDerivative e (u l) (u (e::l))) :
    ∀ l : List Space, l.length ≤ m → spatialMollifierJet n l (u []) = spatialMollifier n (u l) := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [spatialMollifierJet_nil]
  | cons e l ih =>
    intro hl
    have hlen : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    have h := spatialMollifierJet_weakDerivative n l e (u [])
    rw [ih hlen.le] at h
    exact h.unique ((hu l hlen e).spatialTranslationAverage _ _ _)

set_option maxHeartbeats 6800000 in
theorem exists_weakHilbert_wordEssSupBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : List Space → HilbertSpatialL2 K) (m : ℕ),
      (∀ l : List Space, l.length < m → ∀ e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      ∀ l : List Space, l.length+2 ≤ m →
      let B := C*∑ i : Fin 3, (‖u l‖+2*‖u (axis i::l)‖+‖u (axis i::axis i::l)‖)
      (∀ᵐ x ∂(volume : Measure Space), ‖u l x‖ ≤ B) ∧
        MemLp (u l : Space → K) ∞ (volume : Measure Space) := by
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := K)
  refine ⟨C,hC,?_⟩
  intro u m hu l hl B
  let f (n : ℕ) (j : List Space) := spatialMollifierJetField n j (u [])
  let w (n : ℕ) (j : List Space) := spatialMollifierJet n j (u [])
  have hN (n : ℕ) (j : List Space) (hj : j.length ≤ m) : ‖w n j‖ ≤ ‖u j‖ := by
    rw [show w n j = spatialMollifier n (u j) from
      spatialMollifierJet_eq_of_finite_weakDerivatives n m u hu j hj]
    exact spatialMollifier_norm_apply_le n (u j)
  have hBound (n : ℕ) (x : Space) : ‖f n l x‖ ≤ B := by
    refine (hSup (f n) (w n) m (fun j => spatialMollifierJetField_smooth n j _)
      (fun j i x => spatialMollifierJetField_fderiv n j (axis i) _ x)
      (fun j _ => spatialMollifierJetField_ae n j _) l hl x).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Finset.sum_le_sum
    intro i _
    exact add_le_add
      (add_le_add (hN n l (by omega))
        (mul_le_mul_of_nonneg_left (hN n (axis i::l) (by simp only [List.length_cons]; omega)) (by norm_num)))
      (hN n (axis i::axis i::l) (by simp only [List.length_cons]; omega))
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨r,_,hr⟩ := (tendstoInMeasure_of_tendsto_Lp (spatialMollifier_tendsto (u l))).exists_seq_tendsto_ae
  have hRep (n : ℕ) :
      (spatialMollifier n (u l) : Space → K) =ᵐ[volume] f n l := by
    rw [← spatialMollifierJet_eq_of_finite_weakDerivatives n m u hu l (by omega)]
    exact spatialMollifierJetField_ae n l _
  have hAE : ∀ᵐ x ∂(volume : Measure Space), ‖u l x‖ ≤ B := by
    filter_upwards [hr,ae_all_iff.mpr hRep] with x hLimit hEq
    apply le_of_tendsto hLimit.norm
    exact Eventually.of_forall fun j => by
      rw [hEq (r j)]
      exact hBound (r j) x
  exact ⟨hAE,memLp_top_of_bound (Lp.aestronglyMeasurable _) B hAE⟩

set_option maxHeartbeats 9300000 in
theorem spatialMollifier_iteratedFDeriv_bound (k m : ℕ)
    (u : List Space → HilbertSpatialL2 K)
    (hu : ∀ l e, l.length < m → IsSpatialWeakDerivative e (u l) (u (e::l))) :
    let f := spatialMollifierJetField k [] (u [])
    (∀ j, MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space)) ∧
    ∀ j ≤ m, lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ (3:ℝ)^j*spatialWordMaximum u j := by
  intro f
  let D (l : List Space) := spatialMollifierJet k l (u [])
  have hSmooth : ContDiff ℝ ∞ f := spatialMollifierJetField_smooth k [] (u [])
  have hEq (l : List Space) : orderedDerivative l f = spatialMollifierJetField k l (u []) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [orderedDerivative,ih]
      exact funext (spatialMollifierJetField_fderiv k l i (u []))
  have hRep (l : List Space) : (D l : Space → K) =ᵐ[volume] orderedDerivative l f := by
    rw [hEq]
    exact spatialMollifierJetField_ae k l (u [])
  have hMem (l : List Space) : MemLp (orderedDerivative l f) 2 (volume : Measure Space) :=
    (Lp.memLp (D l)).ae_eq (hRep l)
  have hBound (j : ℕ) :=
    iteratedFDeriv_memLp_of_coordinateWord j hSmooth fun w => hMem ((List.ofFn w).map axis)
  refine ⟨fun j => (hBound j).1,?_⟩
  intro j hj
  refine (hBound j).2.trans ?_
  calc
    _ ≤ ∑ _w : Fin j → Fin 3, spatialWordMaximum u j := by
      apply Finset.sum_le_sum
      intro w _
      let l := (List.ofFn w).map axis
      have hD : D l = spatialMollifier k (u l) :=
        spatialMollifierJet_eq_of_finite_weakDerivatives k m u (fun l hl e => hu l e hl) l
          (by simpa only [l,List.length_map,List.length_ofFn] using hj)
      change lpNorm (orderedDerivative l f) 2 volume ≤ _
      rw [← toReal_eLpNorm (hMem l).1,← eLpNorm_congr_ae (hRep l),← Lp.norm_def,hD]
      exact (spatialMollifier_norm_apply_le k (u l)).trans (norm_weakWord_le_maximum u w)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

set_option maxHeartbeats 8400000 in
theorem exists_uniform_mollifiedGradient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (u : List Space → HilbertSpatialL2 K) (m : ℕ),
      3 ≤ m → (∀ l e, l.length < m → IsSpatialWeakDerivative e (u l) (u (e::l))) →
      ∀ {L : ℝ}, 0 ≤ L → (∀ j ≤ 3, spatialWordMaximum u j ≤ L) →
      ∀ x, ‖fderiv ℝ (spatialMollifierJetField k [] (u [])) x‖ ≤ C*L := by
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := K)
  refine ⟨36*C,by positivity,?_⟩
  intro k u m hm hu L hL hLow x
  let f (l : List Space) := spatialMollifierJetField k l (u [])
  let D (l : List Space) := spatialMollifierJet k l (u [])
  have hN (l : List (Fin 3)) (hl : l.length ≤ 3) : ‖D (l.map axis)‖ ≤ L := by
    have hEq : D (l.map axis) = spatialMollifier k (u (l.map axis)) :=
      spatialMollifierJet_eq_of_finite_weakDerivatives k m u (fun j hj e => hu j e hj) _ (by
        simp only [List.length_map]
        omega)
    rw [hEq]
    refine (spatialMollifier_norm_apply_le _ _).trans ?_
    have h := norm_weakWord_le_maximum u l.get
    rw [List.ofFn_get] at h
    exact h.trans (hLow _ hl)
  have hDir (i : Fin 3) : ‖f [axis i] x‖ ≤ 12*C*L := by
    have h := hSup f D m (fun j => spatialMollifierJetField_smooth k j _)
      (fun j a y => spatialMollifierJetField_fderiv k j (axis a) _ y)
      (fun j _ => spatialMollifierJetField_ae k j _) [axis i] (by simpa using hm) x
    refine h.trans ?_
    have hSum : (∑ j : Fin 3, (‖D [axis i]‖+2*‖D [axis j,axis i]‖+‖D [axis j,axis j,axis i]‖)) ≤
        12*L := by
      calc
        _ ≤ ∑ _j : Fin 3, (L+2*L+L) := by
          apply Finset.sum_le_sum
          intro j _
          exact add_le_add (add_le_add (hN [i] (by simp))
            (mul_le_mul_of_nonneg_left (hN [j,i] (by simp)) (by norm_num))) (hN [j,j,i] (by simp))
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          ring
    exact (mul_le_mul_of_nonneg_left hSum hC.le).trans_eq (by ring)
  rw [← norm_iteratedFDeriv_one]
  refine (norm_iteratedFDeriv_le_sum_coordinateWord 1
    (spatialMollifierJetField_smooth k [] (u [])) x).trans ?_
  calc
    _ ≤ ∑ _w : Fin 1 → Fin 3, 12*C*L := by
      apply Finset.sum_le_sum
      intro w _
      rw [List.ofFn_succ]
      simpa only [List.ofFn_zero,List.map_cons,List.map_nil,orderedDerivative,directional,
        spatialMollifierJetField_fderiv] using hDir (w 0)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      norm_num <;> ring

end ChaplyginBlowup
