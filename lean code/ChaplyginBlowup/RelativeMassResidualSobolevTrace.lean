import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.SoundReciprocalPerturbationTrace
import ChaplyginBlowup.ContinuousSobolevBilinearProduct

/-! The true mass residual has a continuous Sobolev trace. Its high
estimate uses the reciprocal sound perturbation and the same scalar
sound residual, with just one high factor. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 37500000 in
theorem exists_relativeMassResidualTrace_of_soundResidual :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T P : ℝ}, 0 ≤ T → 2 ≤ P →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space)
        (Z S : List Space → Trace T (HilbertSpatialL2 ℝ)),
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) →
      (∀ t, (Z [] t : Space → ℝ) =ᵐ[volume] fun x => c (t,x)-1) →
      (∀ t, (S [] t : Space → ℝ) =ᵐ[volume] fun x => (soundResidual v c (t,x)).2) →
      let H (n : ℕ) := (2:ℝ)^n*(P^(4*(n+1))*Real.exp (8*((n:ℝ)+1)^3))*(3:ℝ)^n
      ∃ Γ : List Space → Trace T (HilbertSpatialL2 ℝ),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Γ w t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize Γ n‖ ≤ C*(2:ℝ)^(3*n)*H n*
            ((1+‖spatialSobolevTraceSize Z b‖)*‖spatialSobolevTraceSize S n‖+
              ‖spatialSobolevTraceSize Z n‖*‖spatialSobolevTraceSize S b‖) := by
  obtain ⟨C,hC,hProd⟩ := exists_continuousSobolevBilinearProduct_tame (K := ℝ) (L := ℝ)
  refine ⟨1+C,by linarith only [hC],?_⟩
  intro T P hT hP c v Z S hc hRange hZ hS hZ₀ hS₀ H
  let I := Icc (0:ℝ) T
  let r (t : I) (x : Space) := (c (t,x))⁻¹-1
  have hPpos : 0 < P := by linarith only [hP]
  have hcpos (t : I) (x : Space) : 0 < c (t,x) := (inv_pos.mpr hPpos).trans_le (hRange t x).1
  have hr (t : I) : ContDiff ℝ ∞ (r t) := ((hc t).inv (fun x => (hcpos t x).ne')).sub contDiff_const
  obtain ⟨R,hR,hR₀,hRN⟩ := exists_reciprocalSoundPerturbation_sobolevTrace hT hP
    (fun t x => c (t,x)) Z hc hRange hZ hZ₀
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change ‖x • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1*‖x‖
    rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,one_mul]
  obtain ⟨W,hW,hW₀,hWN⟩ := hProd hT r R S hr hR hS hR₀ L
  let Γ (w : List Space) := -(S w+W w)
  refine ⟨Γ,?_,?_,?_⟩
  · intro m t w e hw
    have hZero : IsSpatialWeakDerivative (K := ℝ) e 0 0 := by intro φ; simp
    simpa only [Γ,ContinuousMap.add_apply,ContinuousMap.neg_apply,zero_sub] using
      hZero.sub ((hS m t w e hw).add (hW m t w e hw))
  · intro t
    filter_upwards [hS₀ t,hW₀ t,Lp.coeFn_add (S [] t) (W [] t),Lp.coeFn_neg (S [] t+W [] t)] with x h₁ h₂ h₃ h₄
    change (-(S [] t+W [] t) : HilbertSpatialL2 ℝ) x = _
    change (-(S [] t+W [] t) : HilbertSpatialL2 ℝ) x = -(S [] t+W [] t) x at h₄
    change (S [] t+W [] t) x = S [] t x+W [] t x at h₃
    rw [h₄,h₃,h₂,h₁,relativeMassResidual_inv_sound_eq_neg_soundResidual_div (hcpos t x).ne']
    change -((soundResidual v c (t,x)).2+((c (t,x))⁻¹-1)*(soundResidual v c (t,x)).2) = _
    rw [div_eq_mul_inv]
    ring
  · intro b n hb hbn
    let Zn := ‖spatialSobolevTraceSize Z n‖
    let Zb := ‖spatialSobolevTraceSize Z b‖
    let Sn := ‖spatialSobolevTraceSize S n‖
    let Sb := ‖spatialSobolevTraceSize S b‖
    have hH (m : ℕ) : 1 ≤ H m := by
      have hPow {k : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x^k := by
        simpa only [pow_zero] using pow_le_pow_right₀ hx (Nat.zero_le k)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hPow (by norm_num))
        (one_le_mul_of_one_le_of_one_le (hPow (by linarith only [hP])) (Real.one_le_exp (by positivity)))) (hPow (by norm_num))
    have hMono : Monotone H := by
      intro k l hkl
      apply mul_le_mul
      · apply mul_le_mul
        · exact pow_le_pow_right₀ (by norm_num) hkl
        · apply mul_le_mul
          · exact pow_le_pow_right₀ (by linarith only [hP]) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hkl))
          · have hkl' : (k:ℝ)+1 ≤ (l:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hkl
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl' 3) (by norm_num))
          · exact Real.exp_nonneg _
          · positivity
        · positivity
        · positivity
      · exact pow_le_pow_right₀ (by norm_num) hkl
      · positivity
      · positivity
    have hRcap (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
        ‖spatialSobolevTraceSize R m‖ ≤ H n*‖spatialSobolevTraceSize Z m‖ := by
      have hR' : ‖spatialSobolevTraceSize R m‖ ≤ H m*‖spatialSobolevTraceSize Z m‖ := by
        simpa only [H,mul_assoc] using hRN m hm
      exact hR'.trans (mul_le_mul_of_nonneg_right (hMono hmn) (norm_nonneg _))
    have hBound : max (‖spatialSobolevTraceSize R n‖*Sb) (‖spatialSobolevTraceSize R b‖*Sn) ≤
        H n*(Zn*Sb+Zb*Sn) := by
      apply max_le
      · refine (mul_le_mul_of_nonneg_right (hRcap n (by omega) le_rfl) (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (zero_le_one.trans (hH n))
      · refine (mul_le_mul_of_nonneg_right (hRcap b (by omega) hbn) (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans (hH n))
    have hWsize : ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^(2*n)*C*(H n*(Zn*Sb+Zb*Sn)) := by
      refine (hWN hb hbn).trans ((mul_le_mul_of_nonneg_left hBound (by positivity)).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (mul_one _)
    have hSum : ‖spatialSobolevTraceSize Γ n‖ ≤ (2:ℝ)^n*(Sn+(2:ℝ)^(2*n)*C*(H n*(Zn*Sb+Zb*Sn))) := by
      apply spatialSobolevTraceSize_le_of_wordBounds n Γ (by positivity)
      intro k hk w
      dsimp only [Γ]
      rw [norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize S hk w)
        ((norm_coordinate_traceWord_le_sobolevTraceSize W hk w).trans hWsize))
    have hPower : (1:ℝ) ≤ 2^(2*n) := by
      simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le (2*n))
    have hOne : 1 ≤ (2:ℝ)^(2*n)*H n := one_le_mul_of_one_le_of_one_le hPower (hH n)
    have hInner : Sn+(2:ℝ)^(2*n)*C*(H n*(Zn*Sb+Zb*Sn)) ≤
        ((2:ℝ)^(2*n)*H n)*((1+C)*((1+Zb)*Sn+Zn*Sb)) := by
      have hSn := le_mul_of_one_le_left (show 0 ≤ Sn from norm_nonneg _) hOne
      calc
        _ ≤ (2:ℝ)^(2*n)*H n*Sn+(2:ℝ)^(2*n)*C*(H n*(Zn*Sb+Zb*Sn)) := add_le_add hSn le_rfl
        _ = ((2:ℝ)^(2*n)*H n)*(Sn+C*(Zn*Sb+Zb*Sn)) := by ring
        _ ≤ ((2:ℝ)^(2*n)*H n)*((1+C)*((1+Zb)*Sn+Zn*Sb)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hTail : 0 ≤ Zn*Sb+Zb*Sn := by positivity
          rw [show (1+Zb)*Sn+Zn*Sb = Sn+(Zn*Sb+Zb*Sn) by ring]
          nlinarith only [hTail,mul_nonneg hC.le (show 0 ≤ Sn from norm_nonneg _)]
    refine (hSum.trans (mul_le_mul_of_nonneg_left hInner (by positivity))).trans_eq ?_
    rw [show 3*n = n+2*n by omega,pow_add]
    ring

end ChaplyginBlowup.Acoustic
