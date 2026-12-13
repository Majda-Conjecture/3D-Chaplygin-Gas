import ChaplyginBlowup.GevreyFiniteCommutator
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.ODE.Gronwall

/-! The square-root energies can be differentiated uniformly even
when a derivative block vanishes. The varying radius is differentiated
with the same factorial weight used in the commutator estimate. -/

noncomputable section

open Set Filter Finset
open scoped Topology

namespace ChaplyginBlowup.Acoustic

theorem sound_energy_le_exp_of_growth {T K : ℝ} {E dE : ℝ → ℝ}
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt E (dE t) t)
    (hBound : ∀ t ∈ Icc 0 T, dE t ≤ K*E t) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0*Real.exp (K*t) := by
  have hC : ContinuousOn E (Icc 0 T) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hSub : Ico (0:ℝ) T ⊆ Icc 0 T := Ico_subset_Icc_self
  have hSlope (t : ℝ) (ht : t ∈ Ico 0 T) (r : ℝ) (hr : dE t < r) :
      ∃ᶠ x in 𝓝[>] t, (x-t)⁻¹*(E x-E t) < r := by
    have hn : t ∉ Ioi t := by simp
    have h := (hasDerivWithinAt_iff_tendsto_slope' hn).mp
      (hD t (hSub ht)).hasDerivWithinAt
    simpa only [slope,vsub_eq_sub,smul_eq_mul] using (h.eventually (Iio_mem_nhds hr)).frequently
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (K := K) (ε := 0)
    hC hSlope (le_rfl : E 0 ≤ E 0) (fun s hs => by simpa only [add_zero] using hBound s (hSub hs))
    t ht
  simpa only [sub_zero,gronwallBound_ε0] using h

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed

theorem regularized_sqrt_energy_rate {E : ℝ → ℝ} {t d A B ε : ℝ}
    (hE : 0 ≤ E t) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : HasDerivAt E d t)
    (hBound : d ≤ 2*A*E t+2*B*Real.sqrt (E t)) :
    let z := Real.sqrt (E t+ε^2)
    HasDerivAt (fun s => Real.sqrt (E s+ε^2)) (d/(2*z)) t ∧ d/(2*z) ≤ A*z+B := by
  intro z
  have hPos : 0 < E t+ε^2 := add_pos_of_nonneg_of_pos hE (sq_pos_of_pos hε)
  have hz : 0 < z := Real.sqrt_pos.mpr hPos
  have hS : z^2 = E t+ε^2 := Real.sq_sqrt hPos.le
  have hR : Real.sqrt (E t) ≤ z := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  refine ⟨?_,?_⟩
  · have h := (Real.hasDerivAt_sqrt hPos.ne').comp t (hD.add_const (ε^2))
    rw [div_eq_mul_inv,mul_comm d ((2*z)⁻¹)]
    simpa only [one_div,Function.comp_def] using h
  · apply (div_le_iff₀ (mul_pos (by norm_num) hz)).mpr
    refine hBound.trans ?_
    have hA' := mul_le_mul_of_nonneg_left (show E t ≤ z^2 by
      rw [hS]
      exact le_add_of_nonneg_right (sq_nonneg ε))
      (mul_nonneg zero_le_two hA)
    have hB' := mul_le_mul_of_nonneg_left hR (mul_nonneg zero_le_two hB)
    exact (add_le_add hA' hB').trans_eq (by ring)

theorem hasDerivAt_seedGevreyWeight_exp (r K : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => seedGevreyWeight (r*Real.exp (-K*s)) n)
      (-(K*(n:ℝ))*seedGevreyWeight (r*Real.exp (-K*t)) n) t := by
  have he : (fun s : ℝ => seedGevreyWeight (r*Real.exp (-K*s)) n) =
      fun s => (r^n/(n.factorial:ℝ)^2)*Real.exp (-(K*(n:ℝ))*s) := by
    funext s
    unfold seedGevreyWeight
    rw [mul_pow,← Real.exp_nat_mul]
    rw [show (n:ℝ)*(-K*s) = -(K*(n:ℝ))*s by ring]
    ring
  have hd : -(K*(n:ℝ))*seedGevreyWeight (r*Real.exp (-K*t)) n =
      (r^n/(n.factorial:ℝ)^2)*(Real.exp (-(K*(n:ℝ))*t)*(-(K*(n:ℝ)))) := by
    rw [congrFun he t]
    ring
  rw [he,hd]
  simpa only [id_eq,mul_one] using
    (((hasDerivAt_id t).const_mul (-(K*(n:ℝ)))).exp.const_mul (r^n/(n.factorial:ℝ)^2))

set_option maxHeartbeats 8400000 in
private theorem weighted_sqrt_energy_rate {ι : Type*} [Fintype ι] {r K A ε t : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hε : 0 < ε)
    (m : ι → ℕ) (E : ι → ℝ → ℝ) (d B : ι → ℝ)
    (hE : ∀ i, 0 ≤ E i t) (hB : ∀ i, 0 ≤ B i)
    (hDeriv : ∀ i, HasDerivAt (E i) (d i) t)
    (hRate : ∀ i, d i ≤ 2*A*E i t+2*B i*Real.sqrt (E i t)) :
    let W (i : ι) (s : ℝ) := seedGevreyWeight (r*Real.exp (-K*s)) (m i)
    let F (s : ℝ) := ∑ i, W i s*Real.sqrt (E i s+ε^2)
    ∃ dF : ℝ, HasDerivAt F dF t ∧ dF ≤
      A*F t-K*(∑ i, (m i:ℝ)*W i t*Real.sqrt (E i t+ε^2))+∑ i, W i t*B i := by
  intro W F
  let Z (i : ι) := Real.sqrt (E i t+ε^2)
  let dF := ∑ i, ((-(K*(m i:ℝ))*W i t)*Z i+W i t*(d i/(2*Z i)))
  have hW (i : ι) : 0 ≤ W i t := by unfold W seedGevreyWeight; positivity
  have hD (i : ι) := regularized_sqrt_energy_rate (hE i) hε hA (hB i) (hDeriv i) (hRate i)
  refine ⟨dF,?_,?_⟩
  · apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_seedGevreyWeight_exp r K (m i) t).mul (hD i).1
  calc
    dF ≤ ∑ i, ((-(K*(m i:ℝ))*W i t)*Z i+W i t*(A*Z i+B i)) :=
      Finset.sum_le_sum fun i _ => add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD i).2 (hW i))
    _ = _ := by
      have he (i : ι) : (-(K*(m i:ℝ))*W i t)*Z i+W i t*(A*Z i+B i) =
          A*(W i t*Z i)-K*((m i:ℝ)*W i t*Z i)+W i t*B i := by ring
      simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
      rfl

private theorem continuous_weighted_sqrt_energy_regularization {ι : Type*} [Fintype ι]
    (a E : ι → ℝ) :
    Continuous (fun ε : ℝ => ∑ i, a i*Real.sqrt (E i+ε^2)) :=
  continuous_finsetSum _ fun i _ => (continuous_const.add (continuous_id.pow 2)).sqrt.const_mul _

set_option maxHeartbeats 12300000 in
/-- Close the cutoff energy of a symmetric system when the
coefficient bound and the loss estimate hold up to the stated
energy threshold. The same scalar barrier argument is used in
Euler/EulerProof.lean at revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd. -/
theorem weighted_sqrt_energy_bootstrap {ι : Type*} [Fintype ι]
    {T r K A a₀ a₁ M : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h₀ : 0 < a₀) (hA₁ : A < a₁)
    (m : ι → ℕ) (E d B : ι → ℝ → ℝ)
    (hE : ∀ i t, t ∈ Icc 0 T → 0 ≤ E i t)
    (hB : ∀ i t, t ∈ Icc 0 T → 0 ≤ B i t)
    (hDeriv : ∀ i t, t ∈ Icc 0 T → HasDerivAt (E i) (d i t) t) :
    let W (i : ι) (t : ℝ) := seedGevreyWeight (r*Real.exp (-K*t)) (m i)
    let X (t : ℝ) := ∑ i, W i t*Real.sqrt (E i t)
    X 0 < a₀ → a₀*Real.exp (a₁*T) ≤ M →
    (∀ t ∈ Icc 0 T, X t ≤ M → ∀ i, d i t ≤ 2*A*E i t+2*B i t*Real.sqrt (E i t)) →
    (∀ t ∈ Icc 0 T, X t ≤ M →
      (∑ i, W i t*B i t) ≤ K*(∑ i, (m i:ℝ)*W i t*Real.sqrt (E i t))) →
    ∀ t ∈ Icc 0 T, X t ≤ a₀*Real.exp (a₁*t) := by
  intro W X hInit hBudget hRate hLoss t ht
  let F (ε s : ℝ) := ∑ i, W i s*Real.sqrt (E i s+ε^2)
  let Y (s : ℝ) := a₀*Real.exp (a₁*s)
  have hW (i : ι) (s : ℝ) : 0 ≤ W i s := by unfold W seedGevreyWeight; positivity
  have hY (s : ℝ) : HasDerivAt Y (a₁*Y s) s := by
    have hlin : HasDerivAt (fun t : ℝ => a₁*t) a₁ s := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul a₁
    exact (hlin.exp.const_mul a₀).congr_deriv (by dsimp only [Y]; ring)
  have hCompare (ε : ℝ) (hε : 0 < ε) (hε₀ : F ε 0 ≤ a₀) :
      ∀ s ∈ Icc 0 T, F ε s ≤ Y s := by
    have hF (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt (F ε) (deriv (F ε) s) s := by
      let D := ∑ i, ((-(K*(m i:ℝ))*W i s)*Real.sqrt (E i s+ε^2)+
        W i s*(d i s/(2*Real.sqrt (E i s+ε^2))))
      have hD : HasDerivAt (F ε) D s := by
        apply HasDerivAt.fun_sum
        intro i _
        have hPos : 0 < E i s+ε^2 := add_pos_of_nonneg_of_pos (hE i s hs) (sq_pos_of_pos hε)
        have hR := (Real.hasDerivAt_sqrt hPos.ne').comp s ((hDeriv i s hs).add_const (ε^2))
        have hR' : HasDerivAt (fun t => Real.sqrt (E i t+ε^2)) (d i s/(2*Real.sqrt (E i s+ε^2))) s := by
          simpa only [Function.comp_def,div_eq_mul_inv,one_mul,mul_comm] using hR
        exact (hasDerivAt_seedGevreyWeight_exp r K (m i) s).mul hR'
      rw [hD.deriv]
      exact hD
    apply image_le_of_deriv_right_lt_deriv_boundary
      (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    · simpa only [Y,mul_zero,Real.exp_zero,mul_one] using hε₀
    · exact hY
    · intro s hs he
      have hs' := Ico_subset_Icc_self hs
      have hYbd : Y s ≤ M := (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.2 (hA.trans hA₁.le))) h₀.le).trans hBudget
      have hX : X s ≤ M := (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))) (hW i s)).trans (he.le.trans hYbd)
      obtain ⟨D,hD,hBd⟩ := weighted_sqrt_energy_rate hr hA hε m E (fun i => d i s) (fun i => B i s)
        (fun i => hE i s hs') (fun i => hB i s hs') (fun i => hDeriv i s hs') (hRate s hs' hX)
      have hL : K*(∑ i, (m i:ℝ)*W i s*Real.sqrt (E i s)) ≤
          K*(∑ i, (m i:ℝ)*W i s*Real.sqrt (E i s+ε^2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
            (mul_nonneg (Nat.cast_nonneg _) (hW i s))) hK
      have hder : deriv (F ε) s ≤ A*F ε s := by
        rw [hD.deriv]
        linarith only [hBd,hL,hLoss s hs' hX]
      rw [he] at hder
      exact hder.trans_lt (mul_lt_mul_of_pos_right hA₁ (by dsimp only [Y]; positivity))
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim (s : ℝ) : Tendsto (fun k => F (ε k) s) atTop (𝓝 (X s)) := by
    have he : F 0 s = X s := by simp [F,X]
    rw [← he]
    exact ((continuous_weighted_sqrt_energy_regularization (fun i => W i s) (fun i => E i s)).tendsto 0).comp hε
  have hInitial : ∀ᶠ k in atTop, F (ε k) 0 ≤ a₀ :=
    (hLim 0).eventually (Iio_mem_nhds hInit) |>.mono (fun _ h => h.le)
  exact le_of_tendsto (hLim t) (hInitial.mono fun k hk => hCompare (ε k) (by dsimp only [ε]; positivity) hk t ht)

set_option maxHeartbeats 11800000 in
/-- The shrinking factorial weights absorb the derivative loss for
the finite energy, with no constant depending on the truncation. -/
theorem weighted_sqrt_energy_le_exp {ι : Type*} [Fintype ι]
    {T r K A A₀ : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀)
    (m : ι → ℕ) (E d B : ι → ℝ → ℝ)
    (hE : ∀ i t, t ∈ Icc 0 T → 0 ≤ E i t)
    (hB : ∀ i t, t ∈ Icc 0 T → 0 ≤ B i t)
    (hDeriv : ∀ i t, t ∈ Icc 0 T → HasDerivAt (E i) (d i t) t)
    (hRate : ∀ i t, t ∈ Icc 0 T → d i t ≤ 2*A*E i t+2*B i t*Real.sqrt (E i t)) :
    let W (i : ι) (t : ℝ) := seedGevreyWeight (r*Real.exp (-K*t)) (m i)
    (∀ t ∈ Icc 0 T, (∑ i, W i t*B i t) ≤
      A₀*(∑ i, W i t*Real.sqrt (E i t))+K*(∑ i, (m i:ℝ)*W i t*Real.sqrt (E i t))) →
    ∀ t ∈ Icc 0 T, (∑ i, W i t*Real.sqrt (E i t)) ≤
      (∑ i, seedGevreyWeight r (m i)*Real.sqrt (E i 0))*Real.exp ((A+A₀)*t) := by
  intro W hLoss t ht
  let F (ε s : ℝ) := ∑ i, W i s*Real.sqrt (E i s+ε^2)
  have hW (i : ι) (s : ℝ) : 0 ≤ W i s := by
    unfold W seedGevreyWeight
    positivity
  have hExp (ε : ℝ) (hε : 0 < ε) : F ε t ≤ F ε 0*Real.exp ((A+A₀)*t) := by
    have hD (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt (F ε) (deriv (F ε) s) s ∧ deriv (F ε) s ≤ (A+A₀)*F ε s := by
      obtain ⟨D,hD,hBd⟩ := weighted_sqrt_energy_rate hr hA hε m E (fun i => d i s) (fun i => B i s)
        (fun i => hE i s hs) (fun i => hB i s hs) (fun i => hDeriv i s hs) (fun i => hRate i s hs)
      have hL : K*(∑ i, (m i:ℝ)*W i s*Real.sqrt (E i s)) ≤
          K*(∑ i, (m i:ℝ)*W i s*Real.sqrt (E i s+ε^2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
            (mul_nonneg (Nat.cast_nonneg _) (hW i s))) hK
      have hValue : A₀*(∑ i, W i s*Real.sqrt (E i s)) ≤ A₀*F ε s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
            (hW i s)) hA₀
      rw [hD.deriv]
      exact ⟨hD,by linarith only [hBd,hL,hValue,hLoss s hs]⟩
    exact Acoustic.sound_energy_le_exp_of_growth (fun s hs => (hD s hs).1)
      (fun s hs => (hD s hs).2) t ht
  let a (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim (s : ℝ) : Tendsto (fun k => F (a k) s) atTop (𝓝 (F 0 s)) := by
    exact ((continuous_weighted_sqrt_energy_regularization (fun i => W i s) (fun i => E i s)).tendsto 0).comp ha
  have h := le_of_tendsto_of_tendsto (hLim t) ((hLim 0).mul_const (Real.exp ((A+A₀)*t)))
    (Eventually.of_forall fun k => hExp (a k) (by dsimp only [a]; positivity))
  simpa only [F,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,W,mul_zero,Real.exp_zero,mul_one] using h

end ChaplyginBlowup.Seed
