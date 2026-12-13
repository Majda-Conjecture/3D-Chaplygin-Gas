import ChaplyginBlowup.ProfilePhaseTraceL2
import ChaplyginBlowup.SobolevInitialCoordinateNorm
import ChaplyginBlowup.SobolevInitialInterpolation
import ChaplyginBlowup.CoordinateDerivativeTensors
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The initial phase is linear. Its integer Sobolev cost follows from
the fixed-angle graph estimate and the actual spatial derivatives.
Interpolation then gives exactly the real frequency exponent. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Angle

private theorem initialPhaseTensor_secondCountable (n : ℕ) :
    SecondCountableTopology ((Space × ℝ) [×n]→L[ℝ] ℝ) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ (Space × ℝ) ℝ).toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  | succ n ih =>
    letI := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space × ℝ) ℝ
    exact e.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology

private def initialPhaseGraph (freq : ℝ) : Space →L[ℝ] (Space × ℝ) :=
  (ContinuousLinearMap.id ℝ Space).prod (freq • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ))

private theorem initialPhaseGraph_norm_le {freq : ℝ} (hfreq : 1 ≤ freq) :
    ‖initialPhaseGraph freq‖ ≤ freq := by
  apply (initialPhaseGraph freq).opNorm_le_bound (zero_le_one.trans hfreq)
  intro x
  change ‖(x,freq*x 0)‖ ≤ freq*‖x‖
  rw [Prod.norm_def,norm_mul,Real.norm_of_nonneg (zero_le_one.trans hfreq)]
  exact max_le (le_mul_of_one_le_left (norm_nonneg x) hfreq)
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (zero_le_one.trans hfreq))

/-- The two-scale periodic profile gives closed bounds in the true
initial Fourier norm for any integer derivative order. -/
theorem exists_hsSq_initialPhaseGraph_nat_bound {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {freq B : ℝ}, 1 ≤ freq → 0 ≤ B →
      ∀ {F : Space × ℝ → ℝ}, ContDiff ℝ ∞ F →
      (∀ x, Function.Periodic (fun a => F (x,a)) p) →
      (∃ K : Set Space, IsCompact K ∧ ∀ x a, x ∉ K → F (x,a) = 0) →
      (∀ k ≤ m+1, eLpNorm (iteratedFDeriv ℝ k F) 2
        ((volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal B) →
      hsSq m (fun x => F (x,freq*x 0)) ≤ ENNReal.ofReal (C*B^2*freq^(2*m)) := by
  let A := Real.sqrt (2/p+2*p)
  let S : ℝ := ∑ k ∈ range (m+1), (m.choose k:ℝ) * (3:ℝ)^k
  let C := 1+S*A^2
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hS (sq_nonneg A))
  refine ⟨C,hC,?_⟩
  intro freq B hfreq hB F hF hP hSupp hJet
  let G := F ∘ initialPhaseGraph freq
  let θ (x : Space) := freq*x 0
  have hG : ContDiff ℝ ∞ G := hF.comp (initialPhaseGraph freq).contDiff
  have hGC : HasCompactSupport G := by
    obtain ⟨K,hK,hZero⟩ := hSupp
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (hZero x (θ x) h)
  have hfreq₀ : 0 ≤ freq := zero_le_one.trans hfreq
  have hBound (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin 3) :
      let d := orderedDerivative ((List.ofFn w).map axis) G
      MemLp d 2 (volume : Measure Space) ∧
        lpNorm d 2 (volume : Measure Space) ≤ freq^k*(A*B) := by
    intro d
    let T (x : Space) := iteratedFDeriv ℝ k F (initialPhaseGraph freq x)
    have hGraph : eLpNorm T 2 (volume : Measure Space) ≤ ENNReal.ofReal (A*B) := by
      letI : MeasurableSpace ((Space × ℝ) [×k]→L[ℝ] ℝ) := borel _
      letI : BorelSpace ((Space × ℝ) [×k]→L[ℝ] ℝ) := ⟨rfl⟩
      letI := initialPhaseTensor_secondCountable k
      have h := phaseGraph_weighted_phaseJet_l2_le (E := ℝ) k (volume : Measure Space)
        hp (fun _ => (1:ℝ)) θ measurable_const hF hP hB
      have h₁ := h (by simpa only [one_smul] using hJet k (by omega))
        (by simpa only [one_smul] using hJet (k+1) (by omega))
      have hg (x : Space) : initialPhaseGraph freq x = (x,θ x) := rfl
      simpa only [T,hg,A,one_smul] using h₁
    have hPoint (x : Space) : ‖d x‖ ≤ freq^k*‖T x‖ := by
      have he := iteratedFDeriv_apply_coordinateWord k w hG x
      change iteratedFDeriv ℝ k G x (fun i => axis (w i)) = d x at he
      rw [← he]
      have hOne (i : Fin k) : ‖axis (w i)‖ = 1 := by simp [axis,PiLp.norm_single]
      refine ((iteratedFDeriv ℝ k G x).le_opNorm _).trans ?_
      simp only [hOne,prod_const_one,mul_one]
      have hComp := (initialPhaseGraph freq).iteratedFDeriv_comp_right hF x
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
      change iteratedFDeriv ℝ k G x = (T x).compContinuousLinearMap (fun _ => initialPhaseGraph freq) at hComp
      rw [hComp]
      refine ((T x).norm_compContinuousLinearMap_le (fun _ => initialPhaseGraph freq)).trans ?_
      simpa only [prod_const,card_univ,Fintype.card_fin,mul_comm] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (initialPhaseGraph_norm_le hfreq) k)
          (norm_nonneg (T x))
    have hLp : eLpNorm d 2 (volume : Measure Space) ≤ ENNReal.ofReal (freq^k*(A*B)) := by
      calc
        _ ≤ eLpNorm ((freq^k) • T) 2 (volume : Measure Space) := eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => by
          simpa only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (pow_nonneg hfreq₀ k)] using hPoint x)
        _ ≤ _ := by
          rw [eLpNorm_const_smul (freq^k) T 2 (volume : Measure Space),
            Real.enorm_of_nonneg (pow_nonneg hfreq₀ k),
            ENNReal.ofReal_mul (pow_nonneg hfreq₀ k)]
          exact mul_le_mul' le_rfl hGraph
    have hd : Continuous d :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hG.contDiffOn)).continuous
    refine ⟨⟨hd.aestronglyMeasurable,hLp.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
    rw [← toReal_eLpNorm hd.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hfreq₀ k) (mul_nonneg hA hB)))
  have hMem (l : List (Fin 3)) (hl : l.length ≤ m) :
      MemLp (orderedDerivative (l.map axis) G) 2 (volume : Measure Space) := by
    simpa only [List.ofFn_get] using (hBound l.length hl l.get).1
  change hsSq m G ≤ _
  rw [hsSq_nat_eq_coordinateL2 hG hGC m hMem]
  apply ENNReal.ofReal_le_ofReal
  have hW (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin 3) :
      lpNorm (orderedDerivative ((List.ofFn w).map axis) G) 2 (volume : Measure Space)^2 ≤
        (freq^m*(A*B))^2 := by
    exact pow_le_pow_left₀ lpNorm_nonneg ((hBound k hk w).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hfreq hk) (mul_nonneg hA hB))) 2
  calc
    _ ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ) * (∑ _ : Fin k → Fin 3, (freq^m*(A*B))^2) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (sum_le_sum fun w _ => hW k (Nat.lt_succ_iff.mp (mem_range.mp hk)) w) (Nat.cast_nonneg _)
    _ = S*A^2*B^2*freq^(2*m) := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,S,Finset.sum_mul,pow_mul,mul_pow]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      dsimp only [C]
      calc
        _ ≤ (1+S*A^2)*B^2*freq^(2*m) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg B))
          (pow_nonneg hfreq₀ _)

/-- At a real order below the fixed integer control order, the
frequency exponent is the real Sobolev order itself. -/
theorem exists_hsSq_initialPhaseGraph_real_bound {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (m : ℕ) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {freq B : ℝ}, 1 ≤ freq → 0 ≤ B →
      ∀ {F : Space × ℝ → ℝ}, ContDiff ℝ ∞ F →
      (∀ x, Function.Periodic (fun a => F (x,a)) p) →
      (∃ K : Set Space, IsCompact K ∧ ∀ x a, x ∉ K → F (x,a) = 0) →
      (∀ k ≤ m+1, eLpNorm (iteratedFDeriv ℝ k F) 2
        ((volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal B) →
      hsSq s (fun x => F (x,freq*x 0)) ≤ ENNReal.ofReal (C*B^2*freq^(2*s)) := by
  obtain ⟨C₀,hC₀,hZero⟩ := exists_hsSq_initialPhaseGraph_nat_bound hp 0
  obtain ⟨Cₘ,hCₘ,hTop⟩ := exists_hsSq_initialPhaseGraph_nat_bound hp m
  let C := max C₀ Cₘ
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro freq B hfreq hB F hF hP hSupp hJet
  let g := F ∘ initialPhaseGraph freq
  have hg : ContDiff ℝ ∞ g := hF.comp (initialPhaseGraph freq).contDiff
  have hgc : HasCompactSupport g := by
    obtain ⟨K,hK,hSupp⟩ := hSupp
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (hSupp x (freq*x 0) h)
  have hfreqp : 0 < freq := zero_lt_one.trans_le hfreq
  have h₁ : hsSq 0 g ≤ ENNReal.ofReal (C*B^2) := by
    have h := hZero hfreq hB hF hP hSupp (fun k hk => hJet k (by omega))
    simp only [Nat.cast_zero,Nat.mul_zero,pow_zero,mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg B)))
  have h₂ : hsSq m g ≤ ENNReal.ofReal (C*B^2)*(ENNReal.ofReal freq)^(2*(m:ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hfreqp,
      show 2*(m:ℝ) = ((2*m:ℕ):ℝ) by simp only [Nat.cast_mul,Nat.cast_ofNat],Real.rpow_natCast,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg B))]
    exact (hTop hfreq hB hF hP hSupp hJet).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg B)) (pow_nonneg hfreqp.le _)))
  change hsSq s g ≤ _
  have h := hsSq_interpolate_frequency hs hsm hfreqp hg hgc h₁ h₂
  rw [ENNReal.ofReal_rpow_of_pos hfreqp,← ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg B))] at h
  exact h

end ChaplyginBlowup.Seed
