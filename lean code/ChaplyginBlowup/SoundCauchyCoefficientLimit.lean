import ChaplyginBlowup.SoundCauchyRegularisation
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.SpatialMollifierError

/-! The actual sound coefficient is recovered in multiplier norm
from three true spatial weak derivatives. -/

noncomputable section

open Finset Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

def soundPhysicalCoefficientField (i : Fin 3) (v : H) (x : Space) :
    AcousticFibre →L[ℝ] AcousticFibre :=
  soundPrincipal (axis i) (soundRest+v x)

theorem soundPhysicalCoefficientField_memLp (i : Fin 3) {v : H}
    (hv : MemLp (v : Space → AcousticFibre) ∞ (volume : Measure Space)) :
    MemLp (soundPhysicalCoefficientField i v) ∞ (volume : Measure Space) :=
  (soundPrincipal (axis i)).comp_memLp' ((memLp_top_const soundRest).add hv)

def soundPhysicalCoefficient (i : Fin 3) {v : H}
    (hv : MemLp (v : Space → AcousticFibre) ∞ (volume : Measure Space)) : H →L[ℝ] H :=
  spatialCoefficientL2 (soundPhysicalCoefficientField_memLp i hv)

def soundPhysicalFlux (u : List Space → H)
    (hu : MemLp (u [] : Space → AcousticFibre) ∞ (volume : Measure Space)) : H :=
  ∑ i : Fin 3,soundPhysicalCoefficient i hu (u [axis i])

set_option maxHeartbeats 8000000 in
theorem exists_soundMollifier_error_essSup_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : List Space → H),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      ∀ {L : ℝ}, 0 ≤ L → (∀ k ≤ 3, spatialWordMaximum u k ≤ L) →
      ∀ᵐ x ∂(volume : Measure Space), ‖spatialMollifierJetField n [] (u []) x-u [] x‖ ≤
        C*(smoothingRadius n*L) := by
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := AcousticFibre)
  refine ⟨36*C,by positivity,?_⟩
  intro n u hu L hL hLow
  let J := spatialMollifier n (K := AcousticFibre)
  let V (l : List Space) := J (u l)-u l
  have hJ (l : List Space) (e : Space) : IsSpatialWeakDerivative e (J (u l)) (J (u (e::l))) := by
    have h := spatialMollifier_hasWeakDerivative n e (u l)
    rw [spatialMollifierDerivative_eq_of_weakDerivative n (hu l e)] at h
    exact h
  have hV (l : List Space) (e : Space) : IsSpatialWeakDerivative e (V l) (V (e::l)) :=
    (hJ l e).sub (hu l e)
  have hWord (l : List (Fin 3)) (hl : l.length ≤ 3) : ‖u (l.map axis)‖ ≤ L := by
    have h := norm_weakWord_le_maximum u l.get
    rw [List.ofFn_get] at h
    exact h.trans (hLow _ hl)
  have hR : 0 ≤ smoothingRadius n := (smoothingRadius_pos n).le
  let δ := smoothingRadius n*L
  have hTerm (l : List (Fin 3)) (hl : l.length ≤ 2) : ‖V (l.map axis)‖ ≤ 3*δ := by
    have h := spatialMollifier_error_le n (u (l.map axis))
      (fun i => u (axis i::l.map axis)) (fun i => hu (l.map axis) (axis i))
    refine h.trans ?_
    have hL' (i : Fin 3) : ‖u (axis i::l.map axis)‖ ≤ L :=
      hWord (i::l) (by simp only [List.length_cons]; omega)
    calc
      _ ≤ smoothingRadius n * ∑ _i : Fin 3,L :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hL' i) hR
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,δ]; ring
  have h := (hSup V 3 (fun l _ e => hV l e) [] (by norm_num)).1
  have hBound (i : Fin 3) : ‖V []‖+2*‖V [axis i]‖+‖V [axis i,axis i]‖ ≤ 12*δ := by
    have h₀ : ‖V []‖ ≤ 3*δ := hTerm [] (by norm_num)
    have h₁ : ‖V [axis i]‖ ≤ 3*δ := hTerm [i] (by norm_num)
    have h₂ : ‖V [axis i,axis i]‖ ≤ 3*δ := hTerm [i,i] (by norm_num)
    linarith only [h₀,h₁,h₂]
  have hEq : (J (u []) : Space → AcousticFibre) =ᵐ[volume] spatialMollifierJetField n [] (u []) :=
    spatialMollifierJetField_ae n [] (u [])
  filter_upwards [h,hEq,Lp.coeFn_sub (J (u [])) (u [])] with x hx hy hz
  change ‖V [] x‖ ≤ _ at hx
  have hv : V [] x = spatialMollifierJetField n [] (u []) x-u [] x := hz.trans (by
    change J (u []) x-u [] x = _
    rw [hy])
  rw [← hv]
  refine hx.trans ?_
  calc
    _ ≤ C * ∑ _i : Fin 3,12*δ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hBound i) hC.le
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,δ]
      ring

set_option maxHeartbeats 6500000 in
theorem exists_soundMollifiedCoefficient_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : List Space → H),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      ∀ (hu : MemLp (u [] : Space → AcousticFibre) ∞ (volume : Measure Space))
        (i : Fin 3) {L : ℝ}, 0 ≤ L → (∀ k ≤ 3, spatialWordMaximum u k ≤ L) →
      ‖soundMollifiedCoefficient n i (u [])-soundPhysicalCoefficient i hu‖ ≤
        (‖soundPrincipal (axis i)‖*C)*(smoothingRadius n*L) := by
  obtain ⟨C,hC,hError⟩ := exists_soundMollifier_error_essSup_le
  refine ⟨C,hC,?_⟩
  intro n u hU hu i L hL hLow
  have hRadius := (smoothingRadius_pos n).le
  rw [soundMollifiedCoefficient,soundPhysicalCoefficient,← spatialCoefficientL2_sub]
  apply spatialCoefficientL2_norm_le _ (by positivity)
  filter_upwards [hError n u hU hL hLow] with x hx
  change ‖soundMollifiedCoefficientField n i (u []) x-soundPhysicalCoefficientField i (u []) x‖ ≤ _
  rw [soundMollifiedCoefficientField,soundPhysicalCoefficientField,← map_sub,add_sub_add_left_eq_sub]
  exact ((soundPrincipal (axis i)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hx (norm_nonneg (soundPrincipal (axis i)))).trans_eq (mul_assoc ..).symm)

end ChaplyginBlowup.Acoustic
