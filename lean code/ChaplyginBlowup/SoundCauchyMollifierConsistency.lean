import ChaplyginBlowup.SoundCauchyCoefficientLimit
import ChaplyginBlowup.SoundCauchyTameCommutator

/-! Both spatial mollifiers can be removed, with a quantitative error in
the physical Hilbert space on a fixed fifth-order ball. -/

noncomputable section

open Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 11000000 in
theorem exists_soundMollifiedRhs_consistency (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : List Space → H),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ k ≤ 5, spatialWordMaximum u k ≤ L) →
      ∀ hu : MemLp (u [] : Space → AcousticFibre) ∞ (volume : Measure Space),
        ‖soundMollifiedRhs n (u [])-soundPhysicalFlux u hu‖ ≤ C*smoothingRadius n := by
  obtain ⟨B,hB,hSup⟩ := exists_smoothHilbert_wordSupBound (K := AcousticFibre)
  obtain ⟨D,hD,hCoeffError⟩ := exists_soundMollifiedCoefficient_error_le
  obtain ⟨E,hE,hComm⟩ := exists_soundMollifiedCommutator_tame
  let A := ∑ i : Fin 3, ‖soundPrincipal (axis i)‖
  let K := ‖soundRest‖+12*B*L
  let G := A*K*L+2*E*A*(L*L)
  have hA : 0 ≤ A := sum_nonneg fun i _ => norm_nonneg (soundPrincipal (axis i))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨1+(3*G+A*(K*(3*L)+D*(L*L))),by positivity,?_⟩
  intro n u hWeak hLow hu
  let J := spatialMollifier n (K := AcousticFibre)
  let F := soundMollifiedFlux n (u [])
  let σ := smoothingRadius n
  have hσ : 0 ≤ σ := (smoothingRadius_pos n).le
  have hU (l : List (Fin 3)) (hl : l.length ≤ 5) : ‖u (l.map axis)‖ ≤ L := by
    have h := norm_weakWord_le_maximum u l.get
    rw [List.ofFn_get] at h
    exact h.trans (hLow _ hl)
  have hJet (l : List (Fin 3)) (hl : l.length ≤ 5) :
      ‖spatialMollifierJet n (l.map axis) (u [])‖ ≤ L := by
    rw [spatialMollifierJet_eq_of_weakDerivatives n u hWeak]
    exact (spatialMollifier_norm_apply_le n _).trans (hU l hl)
  have hPoint (x : Space) : ‖spatialMollifierJetField n [] (u []) x‖ ≤ 12*B*L := by
    have h := hSup (fun l => spatialMollifierJetField n l (u []))
      (fun l => spatialMollifierJet n l (u [])) 2
      (fun l => spatialMollifierJetField_smooth n l _)
      (fun l i x => spatialMollifierJetField_fderiv n l (axis i) _ x)
      (fun l _ => spatialMollifierJetField_ae n l _) [] (by decide) x
    refine h.trans ?_
    have hTerm (i : Fin 3) : ‖spatialMollifierJet n [] (u [])‖+
        2*‖spatialMollifierJet n [axis i] (u [])‖+
        ‖spatialMollifierJet n [axis i,axis i] (u [])‖ ≤ 4*L := by
      have h₀ : ‖spatialMollifierJet n [] (u [])‖ ≤ L := hJet [] (by decide)
      have h₁ : ‖spatialMollifierJet n [axis i] (u [])‖ ≤ L := hJet [i] (by simp)
      have h₂ : ‖spatialMollifierJet n [axis i,axis i] (u [])‖ ≤ L := hJet [i,i] (by simp)
      linarith only [h₀,h₁,h₂]
    calc
      _ ≤ B*∑ _i : Fin 3,4*L := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hTerm i) hB.le
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  have hCoeff (i : Fin 3) :
      ‖soundMollifiedCoefficient n i (u [])‖ ≤ ‖soundPrincipal (axis i)‖*K := by
    apply spatialCoefficientL2_norm_le (soundMollifiedCoefficientField_memLp n i (u []))
      (by positivity)
    exact Eventually.of_forall fun x =>
      ((soundPrincipal (axis i)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (le_refl _) (hPoint x))) (norm_nonneg _))
  have hGradient (a : Fin 3) : ‖soundMollifiedFluxJet n (u []) [axis a]‖ ≤ G := by
    rw [soundMollifiedFluxJet_eq_principal_add n u hWeak]
    apply (norm_add_le _ _).trans
    have hSum : ‖∑ i : Fin 3,soundMollifiedCoefficient n i (u [])
          (spatialMollifierJet n [axis i] (u [axis a]))‖ ≤ A*K*L := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i : Fin 3, ‖soundPrincipal (axis i)‖*K*L := by
          apply sum_le_sum
          intro i _
          have hJ : ‖spatialMollifierJet n [axis i] (u [axis a])‖ ≤ L := by
            rw [spatialMollifierJet_cons_eq n [] (axis i) (hWeak [axis a] (axis i)),
              spatialMollifierJet_nil]
            exact (spatialMollifier_norm_apply_le n _).trans (hU [i,a] (by simp))
          exact ((soundMollifiedCoefficient n i (u [])).le_opNorm _).trans
            (mul_le_mul (hCoeff i) hJ (norm_nonneg _) (by positivity))
        _ = _ := by simp only [A,sum_mul]
    have hC : ‖soundMollifiedCommutator n (u []) [axis a]‖ ≤ 2*E*A*(L*L) := by
      simpa only [List.map_singleton,List.length_singleton,pow_one,A] using
        hComm n u [a] hWeak hL hLow (M := L) (fun j hj => hLow j (by
          simpa only [List.length_singleton,max_eq_left (by decide : 1 ≤ 5)] using hj))
    exact add_le_add hSum hC
  have hOuter : ‖J F-F‖ ≤ (3*G)*σ := by
    have h := spatialMollifier_error_le n F
      (fun i => soundMollifiedFluxJet n (u []) [axis i]) (fun i => by
        change IsSpatialWeakDerivative (axis i) (soundMollifiedFlux n (u [])) _
        rw [← soundMollifiedFluxJet_nil]
        exact soundMollifiedFluxJet_weakDerivative n (u []) [] (axis i))
    refine h.trans ?_
    calc
      _ ≤ σ*∑ _i : Fin 3,G := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hGradient i) hσ
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  have hFirst (i : Fin 3) : ‖spatialMollifierJet n [axis i] (u [])-u [axis i]‖ ≤ σ*(3*L) := by
    rw [spatialMollifierJet_eq_of_weakDerivatives n u hWeak]
    refine (spatialMollifier_error_le n (u [axis i]) (fun a => u [axis a,axis i])
      (fun a => hWeak [axis i] (axis a))).trans ?_
    calc
      _ ≤ σ*∑ _a : Fin 3,L := mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hU [a,i] (by simp)) hσ
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hInner : ‖F-soundPhysicalFlux u hu‖ ≤ (A*(K*(3*L)+D*(L*L)))*σ := by
    simp only [F,soundMollifiedFlux,soundPhysicalFlux,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin 3, ‖soundPrincipal (axis i)‖ * ((K*(3*L)+D*(L*L))*σ) := by
        apply sum_le_sum
        intro i _
        let M := soundMollifiedCoefficient n i (u [])
        let N := soundPhysicalCoefficient i hu
        let y := u [axis i]
        let jy := spatialMollifierJet n [axis i] (u [])
        change ‖M jy-N y‖ ≤ _
        have he : M jy-N y = M (jy-y)+(M-N) y := by
          rw [map_sub,sub_apply]
          abel
        have hM : ‖M (jy-y)‖ ≤ (‖soundPrincipal (axis i)‖*K)*(σ*(3*L)) :=
          (M.le_opNorm _).trans
            (mul_le_mul (hCoeff i) (hFirst i) (norm_nonneg _) (by positivity))
        have hN : ‖(M-N) y‖ ≤ (‖soundPrincipal (axis i)‖*D)*(σ*L)*L :=
          ((M-N).le_opNorm _).trans (mul_le_mul
            (hCoeffError n u hWeak hu i hL.le (fun j hj => hLow j (hj.trans (by decide))))
            (hU [i] (by simp)) (norm_nonneg _) (by positivity))
        rw [he]
        refine (norm_add_le _ _).trans ((add_le_add hM hN).trans_eq ?_)
        ring
      _ = _ := by rw [← sum_mul]; change A*((K*(3*L)+D*(L*L))*σ) = _; ring
  change ‖J F-soundPhysicalFlux u hu‖ ≤ _
  rw [← sub_add_sub_cancel (J F) F (soundPhysicalFlux u hu)]
  refine (norm_add_le _ _).trans ((add_le_add hOuter hInner).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hσ

end ChaplyginBlowup.Acoustic
