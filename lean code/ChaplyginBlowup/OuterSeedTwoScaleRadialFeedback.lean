import ChaplyginBlowup.NewtonRadialPowerBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two radial intervals of the finite seed, measured on the positive
half-line with the same time factor as the Newton neighborhood. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed

def seedRadialStep (a R : ℝ) : ℝ → ℝ := (Iic R).indicator (fun _ => a)

def seedTwoScaleRadialEnvelope (a R b r : ℝ) := seedRadialStep a R + seedRadialStep b r

theorem seedTwoScaleRadialEnvelope_properties {a R b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let B := seedTwoScaleRadialEnvelope a R b r
    Measurable B ∧ AntitoneOn B (Ioi 0) ∧ ∀ x, 0 ≤ B x := by
  have step (d L : ℝ) (hd : 0 ≤ d) : Measurable (seedRadialStep d L) ∧
      Antitone (seedRadialStep d L) ∧ ∀ x, 0 ≤ seedRadialStep d L x := by
    refine ⟨measurable_const.indicator measurableSet_Iic,?_,fun _ => indicator_nonneg (fun _ _ => hd) _⟩
    intro x y h
    by_cases hy : y ≤ L
    · simp [seedRadialStep, hy,h.trans hy]
    · simpa only [seedRadialStep,indicator_of_notMem (show y ∉ Iic L from hy)] using
        (show 0 ≤ (Iic L).indicator (fun _ => d) x from indicator_nonneg (fun _ _ => hd) x)
  obtain ⟨ma,monoA,posA⟩ := step a R ha
  obtain ⟨mb,monoB,posB⟩ := step b r hb
  exact ⟨ma.add mb,(monoA.add monoB).antitoneOn _,fun x => add_nonneg (posA x) (posB x)⟩

private theorem seedRadialStep_norm {a R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (seedRadialStep a R) p (volume.restrict (Ioi (0:ℝ))) =
      ENNReal.ofReal (a*R^(1/p.toReal:ℝ)) := by
  rw [seedRadialStep,eLpNorm_indicator_const measurableSet_Iic hp hpt,
    Measure.restrict_apply measurableSet_Iic,inter_comm,Ioi_inter_Iic,Real.volume_Ioc,sub_zero,
    Real.enorm_eq_ofReal ha,ENNReal.ofReal_mul ha,
    ENNReal.ofReal_rpow_of_nonneg hr (by positivity)]

theorem seedTwoScaleRadialEnvelope_budget {T a R b r : ℝ} (ht : 0 ≤ T)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    let B := seedTwoScaleRadialEnvelope a R b r
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤
      ENNReal.ofReal (a*R+b*r + T^(3/4:ℝ)*(a*R^(1/4:ℝ)+b*r^(1/4:ℝ))) := by
  intro B ν
  have budget (p : ℝ≥0∞) (p1 : 1 ≤ p) (pt : p ≠ ⊤) :
      eLpNorm B p ν ≤ ENNReal.ofReal (a*R^(1/p.toReal:ℝ)+b*r^(1/p.toReal:ℝ)) := by
    have ma : Measurable (seedRadialStep a R) := measurable_const.indicator measurableSet_Iic
    have mb : Measurable (seedRadialStep b r) := measurable_const.indicator measurableSet_Iic
    have h := eLpNorm_add_le (μ := ν) ma.aestronglyMeasurable mb.aestronglyMeasurable p1
    rw [seedRadialStep_norm ha hR (zero_lt_one.trans_le p1).ne' pt,
      seedRadialStep_norm hb hr (zero_lt_one.trans_le p1).ne' pt,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact h
  have one := budget 1 le_rfl (by simp)
  have four := budget 4 (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_one,div_one,Real.rpow_one] at one
  rw [ENNReal.toReal_ofNat] at four
  have h := add_le_add one (mul_le_mul_right four ((ENNReal.ofReal T)^(3/4:ℝ)))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg ht _),
    ← ENNReal.ofReal_rpow_of_nonneg ht (by norm_num : (0:ℝ) ≤ 3/4)]
  exact h

/-- At the seed scales the broad term costs at most a constant times
`μ+τ`. The narrow fourth moment has precisely exponent `(1506-D)/4`. -/
theorem eventually_seedTwoScaleRadialEnvelope_at_mach {D C δ : ℝ}
    (hD : 1506 < D) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let T := 6*X^(-(498:ℝ))/μ
      let B := seedTwoScaleRadialEnvelope (C*μ) (C*(1+T))
        (C*μ*X^(1000:ℝ)) (C*X^(-(1000:ℝ)))
      let ν := (volume : Measure ℝ).restrict (Ioi 0)
      eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal δ := by
  have dp : 0 < D := (by norm_num : (0:ℝ) < 1506).trans hD
  have cp := zero_lt_one.trans_le hC
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) dp)
  have tail := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 498)).comp grow
  have narrow := (tendsto_rpow_neg_atTop (div_pos (sub_pos.mpr hD) (by norm_num : (0:ℝ) < 4))).comp grow
  have mach : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let c₁ := 2*C^2
  let c₂ := C^2
  let c₄ := C*C^(1/4:ℝ)*(6:ℝ)^(3/4:ℝ)
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0,
      c₁*(μ+6*(μ^(-1/D))^(-(498:ℝ)))+c₂*μ+
        c₄*(μ^(-1/D))^(-((D-1506)/4)) < δ := by
    have lim := (((mach.add (tail.const_mul 6)).const_mul c₁).add
      (mach.const_mul c₂)).add (narrow.const_mul c₄)
    simp only [Function.comp_def,mul_zero,add_zero] at lim
    exact lim.eventually_lt_const hδ
  filter_upwards [self_mem_nhdsWithin,small] with μ pos paid
  intro X T B ν
  have mpos : 0 < μ := pos
  have xp : 0 < X := Real.rpow_pos_of_pos mpos _
  have tp : 0 < T := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos xp _)) mpos
  let R := C*(1+T)
  have tr : T ≤ R := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) hC)
  have rp : 0 < R := tp.trans_le tr
  have broad : T^(3/4:ℝ)*R^(1/4:ℝ) ≤ R := calc
    _ ≤ R^(3/4:ℝ)*R^(1/4:ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow tp.le tr (by norm_num)) (Real.rpow_nonneg rp.le _)
    _ = R := by rw [← Real.rpow_add rp]; norm_num
  have mpow : X^(-D) = μ := by
    rw [← Real.rpow_mul mpos.le,show (-1/D)*(-D) = 1 by field_simp [dp.ne'],Real.rpow_one]
  have mt : μ*T = 6*X^(-(498:ℝ)) := by dsimp only [T]; field_simp
  have scale : X^(1000:ℝ)*X^(-(1000:ℝ)) = 1 := by rw [← Real.rpow_add xp]; norm_num
  have narrowEq : T^(3/4:ℝ)*((C*μ*X^(1000:ℝ))*(C*X^(-(1000:ℝ)))^(1/4:ℝ)) =
      c₄*X^(-((D-1506)/4)) := by
    dsimp only [T,c₄]
    rw [Real.div_rpow (by positivity) mpos.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) (by positivity),
      Real.mul_rpow cp.le (by positivity),← Real.rpow_mul xp.le,← Real.rpow_mul xp.le,← mpow,
      ← Real.rpow_mul xp.le]
    field_simp
    simp only [← Real.rpow_add xp]
    congr 1
    ring
  have b0 := seedTwoScaleRadialEnvelope_budget (T := T) tp.le
    (a := C*μ) (R := R) (b := C*μ*X^(1000:ℝ)) (r := C*X^(-(1000:ℝ)))
    (by positivity) rp.le (by positivity) (by positivity)
  apply b0.trans (ENNReal.ofReal_le_ofReal _)
  calc
    _ = C*μ*R+C^2*μ+C*μ*(T^(3/4:ℝ)*R^(1/4:ℝ))+c₄*X^(-((D-1506)/4)) := by
      rw [mul_add,narrowEq]
      linear_combination C^2*μ*scale
    _ ≤ C*μ*R+C^2*μ+C*μ*R+c₄*X^(-((D-1506)/4)) := by gcongr
    _ = c₁*(μ+6*X^(-(498:ℝ)))+c₂*μ+c₄*X^(-((D-1506)/4)) := by
      dsimp only [R,c₁,c₂]
      rw [← mt]
      ring
    _ ≤ δ := paid.le

end ChaplyginBlowup.Seed
