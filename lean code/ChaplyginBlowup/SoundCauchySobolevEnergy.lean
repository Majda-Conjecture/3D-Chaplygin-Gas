import ChaplyginBlowup.SoundCauchyTameCommutator
import ChaplyginBlowup.SoundCauchyJetEnergy
import ChaplyginBlowup.SoundCauchyCappedApproximation

/-! The inhomogeneous physical Sobolev energy of the regularised
nonlinear Cauchy solution grows at a rate controlled by its fixed
fifth-order norm. The bound is independent of the smoothing index. -/

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

def soundCauchySobolevEnergy (m : ℕ) (u : List Space → H) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k:ℝ)*
    ∑ w : Fin k → Fin 3, ‖u ((List.ofFn w).map axis)‖^2

theorem soundCauchySobolevEnergy_nonneg (m : ℕ) (u : List Space → H) :
    0 ≤ soundCauchySobolevEnergy m u :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt (u : List Space → H)
    {k m : ℕ} (hk : k ≤ m) :
    spatialWordMaximum u k ≤ Real.sqrt (soundCauchySobolevEnergy m u) := by
  apply Finset.sup'_le
  intro w _
  apply (Real.le_sqrt (norm_nonneg _) (soundCauchySobolevEnergy_nonneg m u)).mpr
  let A (j : ℕ) := ∑ v : Fin j → Fin 3, ‖u ((List.ofFn v).map axis)‖^2
  have hA (j : ℕ) : 0 ≤ A j := sum_nonneg fun _ _ => sq_nonneg _
  have hc : (1:ℝ) ≤ m.choose k := by exact_mod_cast Nat.choose_pos hk
  calc
    _ ≤ A k := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ w)
    _ ≤ (m.choose k:ℝ)*A k := le_mul_of_one_le_left (hA k) hc
    _ ≤ soundCauchySobolevEnergy m u :=
      single_le_sum (f := fun j => (m.choose j:ℝ)*A j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hA j)) (mem_range.mpr (Nat.lt_succ_of_le hk))

def soundCauchySobolevEnergyRate (n m : ℕ) (R : ℝ) (u : List Space → H) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k:ℝ)*
    ∑ w : Fin k → Fin 3, 2*⟪u ((List.ofFn w).map axis),
      soundMollifiedCap R (u []) •
        spatialMollifierJet n ((List.ofFn w).map axis) (soundMollifiedFlux n (u []))⟫

theorem hasDerivWithinAt_soundCauchySobolevEnergy (n m : ℕ) (R : ℝ)
    {Y : List Space → ℝ → H} {I : Set ℝ} {t : ℝ}
    (hY : ∀ l, HasDerivWithinAt (Y l)
      (soundMollifiedCap R (Y [] t) • spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) I t) :
    HasDerivWithinAt (fun s => soundCauchySobolevEnergy m (fun l => Y l s))
      (soundCauchySobolevEnergyRate n m R (fun l => Y l t)) I t := by
  unfold soundCauchySobolevEnergy soundCauchySobolevEnergyRate
  apply HasDerivWithinAt.fun_sum
  intro k _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro w _
  exact (hY ((List.ofFn w).map axis)).norm_sq

set_option maxHeartbeats 12000000 in
theorem exists_soundCauchySobolevEnergyRate_le {m : ℕ} (hm : 5 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R : ℝ) (u : List Space → H),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      ‖u []‖ ≤ R → ∀ {L : ℝ}, 0 < L →
      (∀ k ≤ 5, spatialWordMaximum u k ≤ L) →
      soundCauchySobolevEnergyRate n m R u ≤ C*L*soundCauchySobolevEnergy m u := by
  obtain ⟨D,hD,hGrad⟩ := exists_uniform_mollifiedGradient_bound (K := AcousticFibre)
  obtain ⟨B,hB,hComm⟩ := exists_soundMollifiedCommutator_tame
  let A := ∑ i : Fin 3, ‖soundPrincipal (axis i)‖
  have hA : 0 ≤ A := sum_nonneg fun i _ => norm_nonneg (soundPrincipal (axis i))
  let K := A*D+2*((2:ℝ)^m*B*A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨1+(4:ℝ)^m*K,by positivity,?_⟩
  intro n R u hu hCap L hL hLow
  let E := soundCauchySobolevEnergy m u
  let M := Real.sqrt E
  have hE : 0 ≤ E := soundCauchySobolevEnergy_nonneg m u
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hME : M^2 = E := Real.sq_sqrt hE
  have hWord (k : ℕ) (hk : k ≤ m) : spatialWordMaximum u k ≤ M :=
    spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt u hk
  have hG := hGrad n u 3 le_rfl (fun l e _ => hu l e) hL.le (fun k hk => hLow k (hk.trans (by decide)))
  have hTerm (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin 3) :
      let l := (List.ofFn w).map axis
      2*⟪u l,spatialMollifierJet n l (soundMollifiedFlux n (u []))⟫ ≤ K*L*E := by
    intro l
    have hU : ‖u l‖ ≤ M := (norm_weakWord_le_maximum u w).trans (hWord k hk)
    have hC := hComm n u (List.ofFn w) hu hL hLow (fun j hj =>
      hWord j (hj.trans (max_le hm (by simpa only [List.length_ofFn] using hk))))
    have hC' : ‖soundMollifiedCommutator n (u []) l‖ ≤ (2:ℝ)^m*B*A*(M*L) := by
      simp only [List.length_ofFn] at hC
      apply hC.trans
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hL.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two hk) hB.le) hA
    refine (soundMollifiedCauchyJet_l2_energy_le n u l hu (mul_nonneg hD.le hL.le) hG).trans ?_
    calc
      _ ≤ A*(D*L)*M^2+2*M*((2:ℝ)^m*B*A*(M*L)) := by
        gcongr
      _ = K*L*E := by rw [← hME]; dsimp only [K]; ring
  have hCount (k : ℕ) (hk : k ≤ m) :
      (∑ w : Fin k → Fin 3, 2*⟪u ((List.ofFn w).map axis),
        spatialMollifierJet n ((List.ofFn w).map axis) (soundMollifiedFlux n (u []))⟫) ≤
        (3:ℝ)^k*(K*L*E) := by
    refine (sum_le_sum fun w _ => hTerm k hk w).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
  have hWeights : (∑ k ∈ range (m+1), (m.choose k:ℝ)*(3:ℝ)^k) = (4:ℝ)^m := by
    simpa only [show (3:ℝ)+1 = 4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using
      (add_pow (3:ℝ) 1 m).symm
  simp only [soundCauchySobolevEnergyRate,soundMollifiedCap_eq_one hCap,one_smul]
  calc
    _ ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ)*((3:ℝ)^k*(K*L*E)) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hCount k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        (Nat.cast_nonneg _)
    _ = (4:ℝ)^m*K*L*E := by
      simp only [← mul_assoc,← sum_mul,hWeights]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL.le) hE

end ChaplyginBlowup.Acoustic
