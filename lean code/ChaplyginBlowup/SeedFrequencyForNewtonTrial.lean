import ChaplyginBlowup.SeedFrequencyParameters

/-! Section 6.4 chooses the truncation before the two polynomial costs
of the trial neighborhood. One manuscript frequency pays for both costs
and for the initial tensors, leading profiles and physical weight radius. -/
noncomputable section
namespace ChaplyginBlowup.Seed

theorem frequency_for_newton_trial {Rm Cq dR : ℝ}
    (hr : 0 < Rm) (hc : 0 ≤ Cq) (hd : 1 ≤ dR) (q₀ p q kCyl k j : ℕ) :
    let N := ⌊(2*Cq+dR+2)*(1+Rm)+2⌋₊+1
    let cost := max (max (p:ℝ) (q*2+3:ℕ)) (max (max (kCyl:ℝ) k) (max (j:ℝ) 9034))
    let L : ℝ := (⌊max (10*(cost+q₀+100)) (1506/Rm)⌋₊:ℝ)+1
    2 ≤ N ∧ 1 ≤ L ∧ 1506 < Rm*L ∧ 10*(p:ℝ) ≤ L ∧ (kCyl:ℝ) ≤ L ∧
    (q*2+3:ℕ) < L ∧ (k:ℝ) ≤ L ∧ (j:ℝ) ≤ ((N:ℝ)-1-Rm)*L ∧ (9034:ℝ) ≤ L := by
  intro N cost L
  have order : (2*Cq+dR+2)*(1+Rm)+2 < (N:ℝ) := by
    dsimp only [N]
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have unit : 1 ≤ (N:ℝ)-1-Rm := by
    have e : 1 ≤ 2*Cq+dR+2 := by linarith only [hc,hd]
    have h := mul_le_mul_of_nonneg_right e (add_nonneg zero_le_one hr.le)
    linarith only [h,order]
  have n₂ : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith only [unit,hr])
  have cut : max (10*(cost+q₀+100)) (1506/Rm) < L := Nat.lt_floor_add_one _
  have bound := (le_max_left _ _).trans_lt cut
  have pc : (p:ℝ) ≤ cost := (le_max_left _ _).trans (le_max_left _ _)
  have qc : ((q*2+3:ℕ):ℝ) ≤ cost := (le_max_right _ _).trans (le_max_left _ _)
  have kc : (kCyl:ℝ) ≤ cost := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have kt : (k:ℝ) ≤ cost := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have jt : (j:ℝ) ≤ cost := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have rad : (9034:ℝ) ≤ cost := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have qpos := Nat.cast_nonneg (α := ℝ) q₀
  have paid : cost < L := by linarith only [rad,bound,qpos]
  have l₁ : 1 ≤ L := by linarith only [rad,paid]
  have lt := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt cut)
  exact ⟨n₂,l₁,by rwa [mul_comm] at lt,by linarith only [pc,bound,qpos],
    kc.trans paid.le,qc.trans_lt paid,kt.trans paid.le,
    (jt.trans paid.le).trans (le_mul_of_one_le_left (zero_le_one.trans l₁) unit),rad.trans paid.le⟩

end ChaplyginBlowup.Seed
