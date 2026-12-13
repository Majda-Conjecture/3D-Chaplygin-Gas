import ChaplyginBlowup.SeedGevreySqrtEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The shrinking-radius estimate with an inhomogeneous forcing.
The truncation and square-root regularization are the same as for the
homogeneous seed equation. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 8400000 in
theorem weighted_sqrt_energy_le_forced {ι : Type*} [Fintype ι]
    {T r K A A₀ : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀)
    (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (m : ι → ℕ) (E d B : ι → ℝ → ℝ)
    (hE : ∀ i t, t ∈ Icc 0 T → 0 ≤ E i t)
    (hB : ∀ i t, t ∈ Icc 0 T → 0 ≤ B i t)
    (hDeriv : ∀ i t, t ∈ Icc 0 T → HasDerivAt (E i) (d i t) t)
    (hRate : ∀ i t, t ∈ Icc 0 T → d i t ≤ 2*A*E i t+2*B i t*Real.sqrt (E i t)) :
    let W (i : ι) (t : ℝ) := seedGevreyWeight (r*Real.exp (-K*t)) (m i)
    (∀ t ∈ Icc 0 T, (∑ i, W i t*B i t) ≤
      A₀*(∑ i, W i t*Real.sqrt (E i t))+K*(∑ i, (m i:ℝ)*W i t*Real.sqrt (E i t))+g t) →
    ∀ t ∈ Icc 0 T, (∑ i, W i t*Real.sqrt (E i t)) ≤
      ((∑ i, seedGevreyWeight r (m i)*Real.sqrt (E i 0))+
        ∫ s in 0..t, g s)*Real.exp ((A+A₀)*t) := by
  intro W hLoss t ht
  let F (ε s : ℝ) := ∑ i, W i s*Real.sqrt (E i s+ε^2)
  have hW (i : ι) (s : ℝ) : 0 ≤ W i s := by unfold W seedGevreyWeight; positivity
  have hExp (ε : ℝ) (hε : 0 < ε) :
      F ε t ≤ (F ε 0+(∫ s in 0..t, g s))*Real.exp ((A+A₀)*t) := by
    let H : ℝ → ℝ := F ε + (fun s => ∫ x in s..t, g x)
    let Q (i : ι) (s : ℝ) := Real.sqrt (E i s+ε^2)
    let D (s : ℝ) := ∑ i, ((-(K*(m i:ℝ))*W i s)*Q i s +
      W i s*(d i s/(2*Q i s)))
    have hD (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt H (D s-g s) s ∧ D s-g s ≤ (A+A₀)*H s := by
      have hST : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
      have hb (i : ι) := regularized_sqrt_energy_rate (hE i s hST) hε hA
        (hB i s hST) (hDeriv i s hST) (hRate i s hST)
      have hSum : HasDerivAt (F ε) (D s) s := by
        change HasDerivAt (fun u => ∑ i, W i u*Q i u)
          (∑ i, ((-(K*(m i:ℝ))*W i s)*Q i s+W i s*(d i s/(2*Q i s)))) s
        apply HasDerivAt.fun_sum
        intro i _
        exact (hasDerivAt_seedGevreyWeight_exp r K (m i) s).mul (hb i).1
      have hSource : HasDerivAt (fun u : ℝ => ∫ x in u..t, g x) (-g s) s :=
        intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable s t)
          hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
      refine ⟨by simpa only [H,sub_eq_add_neg] using hSum.add hSource,?_⟩
      have hUpper : D s ≤ A*F ε s-K*(∑ i, (m i:ℝ)*W i s*Q i s)+(∑ i, W i s*B i s) := calc
        _ ≤ ∑ i, ((-(K*(m i:ℝ))*W i s)*Q i s + W i s*(A*Q i s+B i s)) := by
          exact Finset.sum_le_sum fun i _ => add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb i).2 (hW i s))
        _ = _ := by
          have he (i : ι) : (-(K*(m i:ℝ))*W i s)*Q i s + W i s*(A*Q i s+B i s) =
              A*(W i s*Q i s)-K*((m i:ℝ)*W i s*Q i s)+W i s*B i s := by ring
          simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
          rfl
      have hQ (i : ι) : Real.sqrt (E i s) ≤ Q i s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
      have hAq : A₀*(∑ i, W i s*Real.sqrt (E i s)) ≤ A₀*F ε s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hQ i) (hW i s)) hA₀
      have hKq : K*(∑ i, (m i:ℝ)*W i s*Real.sqrt (E i s)) ≤ K*(∑ i, (m i:ℝ)*W i s*Q i s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (hQ i) (mul_nonneg (Nat.cast_nonneg _) (hW i s))) hK
      have hInt : 0 ≤ ∫ x in s..t, g x := intervalIntegral.integral_nonneg hs.2
        (fun x hx => hg₀ x ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩)
      have hH : (A+A₀)*F ε s ≤ (A+A₀)*H s :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hInt) (add_nonneg hA hA₀)
      exact (show D s-g s ≤ (A+A₀)*F ε s by linarith only [hUpper,hAq,hKq,hLoss s hST]).trans hH
    have h := Acoustic.sound_energy_le_exp_of_growth (T := t) (K := A+A₀)
      (fun s hs => (hD s hs).1) (fun s hs => (hD s hs).2) t ⟨ht.1,le_rfl⟩
    simpa only [H,Pi.add_apply,intervalIntegral.integral_same,add_zero] using h
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim (s : ℝ) : Tendsto (fun n => F (a n) s) atTop (𝓝 (F 0 s)) := by
    have hc : Continuous (fun ε : ℝ => F ε s) := by
      apply continuous_finsetSum
      intro i _
      exact (continuous_const.add (continuous_id.pow 2)).sqrt.const_mul _
    exact (hc.tendsto 0).comp ha
  have hb := le_of_tendsto_of_tendsto (hLim t)
    (((hLim 0).add_const (∫ s in 0..t, g s)).mul_const (Real.exp ((A+A₀)*t)))
    (Eventually.of_forall fun n => hExp (a n) (by dsimp only [a]; positivity))
  simpa only [F,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,W,mul_zero,Real.exp_zero,mul_one] using hb

end ChaplyginBlowup.Seed
