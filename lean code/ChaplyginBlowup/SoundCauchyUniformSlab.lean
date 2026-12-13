import ChaplyginBlowup.SoundCauchySobolevEnergy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-! The fifth-order energy gives a common interval for the nonlinear
spatial approximations. On that interval the auxiliary norm cutoff
is one, so each approximation solves the unmodified mollified equation. -/

noncomputable section

open Finset Filter Set
open scoped Topology

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private theorem closedEnergy_le_exp_of_bootstrap {T K K' A M : ℝ}
    (hK : K < K') (hK' : 0 ≤ K') (hA : 0 < A)
    {E dE : ℝ → ℝ} (hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (dE t) (Icc 0 T) t)
    (hStart : E 0 ≤ A) (hBudget : A*Real.exp (K'*T) ≤ M)
    (hGrowth : ∀ t ∈ Icc 0 T, E t ≤ M → dE t ≤ K*E t) :
    ∀ t ∈ Icc 0 T, E t ≤ A*Real.exp (K'*t) := by
  let B (t : ℝ) := A*Real.exp (K'*t)
  have hB (s : ℝ) : HasDerivAt B (K'*B s) s := by
    have hLin : HasDerivAt (fun t : ℝ => K'*t) K' s := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul K'
    exact (hLin.exp.const_mul A).congr_deriv (by dsimp only [B]; ring)
  have hRight (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt E (dE t) (Ici t) t :=
    (hD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hInit : E 0 ≤ B 0 := by simpa only [B,mul_zero,Real.exp_zero,mul_one] using hStart
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary
    (fun s hs => (hD s hs).continuousWithinAt) hRight hInit hB ?_ ht
  intro s hs he
  have hBound : B s ≤ M := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hK')) hA.le).trans hBudget
  have hPos : 0 < B s := mul_pos hA (Real.exp_pos _)
  have hRate : K*E s < K'*B s := by rw [he]; exact mul_lt_mul_of_pos_right hK hPos
  exact (hGrowth s (Ico_subset_Icc_self hs) (he.le.trans hBound)).trans_lt hRate

theorem soundCauchy_energy_le_exp_of_closed_growth {T K : ℝ} {E dE : ℝ → ℝ}
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (dE t) (Icc 0 T) t)
    (hGrowth : ∀ t ∈ Icc 0 T, dE t ≤ K*E t) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0*Real.exp (K*t) := by
  have hCts : ContinuousOn E (Icc 0 T) := fun s hs => (hDeriv s hs).continuousWithinAt
  have hSlope (s : ℝ) (hs : s ∈ Ico 0 T) (r : ℝ) (hr : dE s < r) :
      ∃ᶠ x in 𝓝[>] s, (x-s)⁻¹*(E x-E s) < r := by
    have h := ((hDeriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).mono Ioi_subset_Ici_self
    have hs' : s ∉ Ioi s := by simp
    have hLim := (hasDerivWithinAt_iff_tendsto_slope' hs').mp h
    simpa only [slope,vsub_eq_sub,smul_eq_mul] using
      (hLim.eventually (Iio_mem_nhds hr)).frequently
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (K := K) (ε := 0)
    hCts hSlope (le_rfl : E 0 ≤ E 0)
    (fun s hs => by simpa only [add_zero] using hGrowth s (Ico_subset_Icc_self hs)) t ht
  simpa only [sub_zero,gronwallBound_ε0] using h

private theorem norm_nil_le_energy_sqrt (m : ℕ) (u : List Space → H) :
    ‖u []‖ ≤ Real.sqrt (soundCauchySobolevEnergy m u) := by
  have h := norm_weakWord_le_maximum u (Fin.elim0 : Fin 0 → Fin 3)
  have he : (List.ofFn (Fin.elim0 : Fin 0 → Fin 3)).map axis = [] :=
    List.eq_nil_of_length_eq_zero (by simp)
  rw [he] at h
  exact h.trans (spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt u (Nat.zero_le m))

theorem soundCauchySobolevEnergy_mollify_le (n m : ℕ) (u : List Space → H)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) :
    soundCauchySobolevEnergy m (fun l => spatialMollifierJet n l (u [])) ≤
      soundCauchySobolevEnergy m u := by
  unfold soundCauchySobolevEnergy
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro w _
  change ‖spatialMollifierJet n ((List.ofFn w).map axis) (u [])‖^2 ≤
    ‖u ((List.ofFn w).map axis)‖^2
  rw [spatialMollifierJet_eq_of_weakDerivatives n u hu]
  exact pow_le_pow_left₀ (norm_nonneg _) (spatialMollifier_norm_apply_le n _) 2

set_option maxHeartbeats 8500000 in
theorem exists_soundMollifiedCauchy_uniformSlab :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (S T : ℝ), 0 < S → 0 ≤ T → S*T ≤ τ₀ →
      ∀ (u₀ : List Space → H) (n : ℕ),
        (∀ l e, IsSpatialWeakDerivative e (u₀ l) (u₀ (e::l))) →
        soundCauchySobolevEnergy 5 u₀ ≤ S^2 →
        ∃ Y : List Space → ℝ → H,
          (∀ l, Y l 0 = spatialMollifierJet n l (u₀ [])) ∧
          (∀ l e t, IsSpatialWeakDerivative e (Y l t) (Y (e::l) t)) ∧
          (∀ l t, t ∈ Icc 0 T → HasDerivWithinAt (Y l)
            (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) (Icc 0 T) t) ∧
          ∀ t ∈ Icc 0 T, soundCauchySobolevEnergy 5 (fun l => Y l t) ≤ 4*S^2 := by
  obtain ⟨C,hC,hRate⟩ := exists_soundCauchySobolevEnergyRate_le (m := 5) le_rfl
  let τ₀ := Real.log 2/(4*C)
  refine ⟨τ₀,div_pos (Real.log_pos one_lt_two) (by positivity),?_⟩
  intro S T hS hT hST u₀ n hU₀ hE₀
  obtain ⟨Y,hY₀,hWeak,hY⟩ := exists_soundMollifiedCauchy_capped n (u₀ []) (R := 2*S)
    (by positivity) hT
  let E (t : ℝ) := soundCauchySobolevEnergy 5 (fun l => Y l t)
  let dE (t : ℝ) := soundCauchySobolevEnergyRate n 5 (2*S) (fun l => Y l t)
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (dE t) (Icc 0 T) t :=
    hasDerivWithinAt_soundCauchySobolevEnergy n 5 (2*S) (fun l => hY l t ht)
  have hInit : E 0 ≤ S^2 := by
    dsimp only [E]
    simp_rw [hY₀]
    exact (soundCauchySobolevEnergy_mollify_le n 5 u₀ hU₀).trans hE₀
  have hSqrt {t : ℝ} (ht : E t ≤ 4*S^2) : Real.sqrt (E t) ≤ 2*S := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*S)).mpr
    simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num] using ht
  have hNorm {t : ℝ} (ht : E t ≤ 4*S^2) : ‖Y [] t‖ ≤ 2*S :=
    (norm_nil_le_energy_sqrt 5 (fun l => Y l t)).trans (hSqrt ht)
  have hGrowth (t : ℝ) (_ : t ∈ Icc 0 T) (ht : E t ≤ 4*S^2) : dE t ≤ (C*(2*S))*E t :=
    hRate n (2*S) (fun l => Y l t) (fun l e => hWeak l e t) (hNorm ht) (by positivity)
      (fun k hk => (spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt _ hk).trans (hSqrt ht))
  have hExp : Real.exp ((4*C*S)*T) ≤ 2 := by
    rw [← Real.exp_log (zero_lt_two : (0:ℝ) < 2),Real.exp_le_exp]
    have hScale : S*T ≤ Real.log 2/(4*C) := hST
    calc
      _ = (S*T)*(4*C) := by ring
      _ ≤ _ := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hScale
  have hBudget : S^2*Real.exp ((4*C*S)*T) ≤ 4*S^2 :=
    (mul_le_mul_of_nonneg_left hExp (sq_nonneg _)).trans (by nlinarith only [sq_nonneg S])
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ 4*S^2 := by
    refine (closedEnergy_le_exp_of_bootstrap (K := C*(2*S)) (K' := 4*C*S)
      (by nlinarith only [mul_pos hC hS]) (by positivity) (sq_pos_of_pos hS)
      hDeriv hInit hBudget hGrowth t ht).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (sq_nonneg _)).trans hBudget
  refine ⟨Y,hY₀,hWeak,?_,hBound⟩
  intro l t ht
  simpa only [soundMollifiedCap_eq_one (hNorm (hBound t ht)),one_smul] using hY l t ht

theorem exists_soundMollifiedCauchy_highEnergy_le {m : ℕ} (hm : 5 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (S T : ℝ), 0 < S →
      ∀ (Y : List Space → ℝ → H),
        (∀ l e t, IsSpatialWeakDerivative e (Y l t) (Y (e::l) t)) →
        (∀ l t, t ∈ Icc 0 T → HasDerivWithinAt (Y l)
          (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, soundCauchySobolevEnergy 5 (fun l => Y l t) ≤ 4*S^2) →
        ∀ t ∈ Icc 0 T, soundCauchySobolevEnergy m (fun l => Y l t) ≤
          soundCauchySobolevEnergy m (fun l => Y l 0)*Real.exp (C*S*t) := by
  obtain ⟨C,hC,hRate⟩ := exists_soundCauchySobolevEnergyRate_le hm
  refine ⟨2*C,by positivity,?_⟩
  intro n S T hS Y hWeak hY hLow
  let E (t : ℝ) := soundCauchySobolevEnergy m (fun l => Y l t)
  let dE (t : ℝ) := soundCauchySobolevEnergyRate n m (2*S) (fun l => Y l t)
  have hSqrt (t : ℝ) (ht : t ∈ Icc 0 T) :
      Real.sqrt (soundCauchySobolevEnergy 5 (fun l => Y l t)) ≤ 2*S := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*S)).mpr
    simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num] using hLow t ht
  have hCap (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Y [] t‖ ≤ 2*S :=
    (norm_nil_le_energy_sqrt 5 (fun l => Y l t)).trans (hSqrt t ht)
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (dE t) (Icc 0 T) t := by
    apply hasDerivWithinAt_soundCauchySobolevEnergy
    intro l
    simpa only [soundMollifiedCap_eq_one (hCap t ht),one_smul] using hY l t ht
  have hGrowth (t : ℝ) (ht : t ∈ Icc 0 T) : dE t ≤ (2*C*S)*E t := by
    have h := hRate n (2*S) (fun l => Y l t) (fun l e => hWeak l e t) (hCap t ht)
      (show 0 < 2*S by positivity) (fun k hk =>
        (spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt _ hk).trans (hSqrt t ht))
    convert h using 1
    ring
  exact soundCauchy_energy_le_exp_of_closed_growth hDeriv hGrowth

end ChaplyginBlowup.Acoustic
