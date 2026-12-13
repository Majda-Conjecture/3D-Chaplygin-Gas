import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.SmoothBackgroundSobolevTrace

/-! The inverse sound speed and its square use the same physical
background trace, with the constant far-field value separated. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 12500000 in
/-- Bound the actual inverse sound-speed powers in the two finite norms
used by the scalar source estimate. The shifted words are measured in
spatial L² at their respective low and high orders. -/
theorem acoustic_inverseSoundPower_words_of_finite_background {T P : ℝ} (hP : 2 ≤ P)
    {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s))
    (hB₀ : ∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x)))
    (hc : ∀ s : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (s,x)))
    (hv : ∀ s : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (s,x)))
    (hRange : ∀ (s : Icc (0:ℝ) T) x, c (s,x) ∈ Icc P⁻¹ P) :
    ∀ q : ℕ, q ≤ 2 →
    let I := Icc (0:ℝ) T
    let a (s : I) (x : Space) := (c (s,x))⁻¹^q
    let A (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    (∀ s, ContDiff ℝ ∞ (a s)) ∧ HasContinuousBoundedSpatialDerivativesTo m a ∧
    ∀ k, 0 < k → k ≤ m →
      0 < A k ∧ ∀ (s : I) (w : List (Fin 3)), w.length ≤ k →
        let D := orderedDerivative (w.map axis) (fun x => a s x-1)
        MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ A k := by
  intro q hq I a A
  let F (s : I) (x : Space) := energyPairMap (c (s,x)-1,v (s,x))
  have hF (s : I) : ContDiff ℝ ∞ (F s) :=
    energyPairMap.contDiff.comp (((hc s).sub contDiff_const).prodMk (hv s))
  let L := WithLp.fstL 2 ℝ ℝ Space
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hMin : 0 < P⁻¹ := inv_pos.mpr (zero_lt_two.trans_le hP)
  have hLo (s : I) (x : Space) : P⁻¹ ≤ c (s,x) := (hRange s x).1
  have hPos (s : I) (x : Space) : 0 < c (s,x) := hMin.trans_le (hLo s x)
  have hInv (s : I) : ContDiff ℝ ∞ (fun x => (c (s,x))⁻¹) := (hc s).inv fun x => (hPos s x).ne'
  have hFB : HasContinuousBoundedSpatialDerivativesTo m F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl B F hF hB hB₀
  have hCS : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => c (s,x)-1) :=
    hFB.map L hF
  have hC : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => c (s,x)) := by
    simpa only [sub_add_cancel] using hCS.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun s => (hc s).sub contDiff_const) (fun _ => contDiff_const)
  have hR := hC.inv hMin hc hLo
  have hPow (j : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => (c (s,x))⁻¹^j) := by
    induction j with
    | zero => simpa only [pow_zero] using (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)
        (T := T) (n := m))
    | succ j ih =>
      have hM : HasContinuousBoundedSpatialDerivativesTo m
          (fun (s : I) x => (c (s,x))⁻¹^j*(c (s,x))⁻¹) :=
        ih.bilinear (ContinuousLinearMap.mul ℝ ℝ) hR (fun s => (hInv s).pow j) hInv
      simpa only [pow_succ] using hM
  refine ⟨fun s => (hInv s).pow q,hPow q,?_⟩
  intro k hk hkm
  let N := (3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖)
  have hN : 0 < N := by dsimp only [N]; positivity
  refine ⟨by dsimp only [A]; positivity,?_⟩
  intro s w hw D
  have hCoeff (j : ℕ) (hj : j ≤ k) :
      MemLp (iteratedFDeriv ℝ j (fun x => c (s,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => c (s,x)-1)) 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hj L B F hF
      (fun t l d hl => hB t l d (by omega)) hB₀ s
    refine ⟨h.1,h.2.trans ?_⟩
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) _ (by positivity) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hL (norm_nonneg (spatialSobolevTraceSize B k))
    rw [one_mul] at h₁
    exact h₁.trans (le_add_of_nonneg_left zero_le_one)
  have hExp : |(-(q:ℝ))| ≤ 3 := by rw [abs_neg,abs_of_nonneg (by positivity)]; exact_mod_cast (show q ≤ 3 by omega)
  have h := lpNorm_positiveSound_power_coordinates hExp hP (hc s) (hRange s) hk hN
    (fun j hj => (hCoeff j hj).1) (fun j hj => (hCoeff j hj).2) w hw
  have he : (fun x => (c (s,x))^(-(q:ℝ))-1) = fun x => a s x-1 := by
    funext x
    dsimp only [a]
    rw [Real.rpow_neg (hPos s x).le,Real.rpow_natCast,inv_pow]
  rw [he] at h
  exact h

end ChaplyginBlowup.Acoustic
