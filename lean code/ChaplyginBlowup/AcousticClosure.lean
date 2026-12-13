import ChaplyginBlowup.AcousticSmoothNorms

/-! Take the time supremum in the acoustic estimates and combine the two quadratic bounds. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem supremum_square {ι : Type*} (f : ι → ℝ≥0∞) : (⨆ i, f i)^2 = ⨆ i, (f i)^2 := by
  let M := ⨆ i, (f i)^2
  have h : (⨆ i, f i) ≤ M ^ ((2:ℝ)⁻¹) := by
    apply iSup_le
    intro i
    apply (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2:ℝ))).mpr
    simpa only [ENNReal.rpow_two] using le_iSup (fun i => (f i)^2) i
  apply le_antisymm
  · simpa only [ENNReal.rpow_two] using (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2:ℝ))).mp h
  · exact iSup_le (fun i => pow_le_pow_left' (le_iSup f i) 2)

theorem CompactAcousticOn.finite_kinetic {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (h : CompactAcousticOn I c p ψ f G v) (a b : ℝ) :
    (⨆ t : Icc a b, kineticL2 p ψ t) < ⊤ := by
  let A (z : SpaceTime) := (p z)^2+‖spatialGradient ψ z‖^2
  have ha : Continuous A := (h.pressure.continuous.pow 2).add ((smooth_spatialGradient h.potential).continuous.norm.pow 2)
  obtain ⟨K,hK,hs⟩ := h.support
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := a) (b := b)).prod hK |>.exists_bound_of_continuousOn ha.continuousOn
  let M := ENNReal.ofReal m*(volume : Measure Space) K
  have hfin : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have bound (t : Icc a b) : (kineticL2 p ψ t)^2 ≤ M := by
    rw [kineticL2_squared]
    calc
      _ ≤ ∫⁻ x : Space, K.indicator (fun _ => ENNReal.ofReal m) x := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← spatialGradient_slice (h.potential.differentiable (by simp) ((t:ℝ),x))]
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self (A (t,x))).trans (hm (t,x) ⟨t.property,hx⟩))
        · obtain ⟨hp,hq⟩ := compact_fields_zero h.potential hs t hx
          simp [indicator_of_notMem hx,hp,hq]
      _ = M := by rw [lintegral_indicator hK.measurableSet,setLIntegral_const]
  have hN : (⨆ t : Icc a b, kineticL2 p ψ t) ≤ M ^ ((2:ℝ)⁻¹) := by
    apply iSup_le
    intro t
    apply (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2:ℝ))).mpr
    simpa only [ENNReal.rpow_two] using bound t
  exact hN.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne)

/-- The constants and the smallness threshold are fixed before the two norms, initial
data, or sources. The error multiplies the unknown energy only once. -/
theorem combine_energy_bounds {k K E R W M : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hR : 0 ≤ R) (hW : 0 ≤ W) (hM : 0 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {n l i u w η : ℝ},
      0 ≤ n → 0 ≤ l → 0 ≤ i → 0 ≤ u → 0 ≤ w → 0 ≤ η → η ≤ δ →
      k*n^2 ≤ K*i^2+E*η*l^2+W*(n*u+l*w) →
      l^2 ≤ M*(6*n^2+(R*η*l^2+W*(n*u+l*w))) →
      n+l ≤ C*(i+(u+w)) := by
  let A := (K+E+W)/k
  let J := M*(6*A+R+W)
  let C := max 1 (2*(A+J))
  have hc : 1 ≤ C := le_max_left ..
  have hpos : 0 < C := zero_lt_one.trans_le hc
  refine ⟨1/(4*C),2*C,by positivity,by positivity,?_⟩
  intro n l i u w η hn hl hi hu hw hη hsmall hN hL
  let Y := n+l
  let D := u+w
  let Z := i^2+η*Y^2+D*Y
  have hY : 0 ≤ Y := add_nonneg hn hl
  have hD : 0 ≤ D := add_nonneg hu hw
  have hZ : 0 ≤ Z := add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hη (sq_nonneg _))) (mul_nonneg hD hY)
  have hiZ : i^2 ≤ Z := by dsimp only [Z]; linarith only [mul_nonneg hη (sq_nonneg Y),mul_nonneg hD hY]
  have hlZ : η*l^2 ≤ Z := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (le_add_of_nonneg_left hn) 2) hη
    dsimp only [Z,Y]
    linarith only [h,sq_nonneg i,mul_nonneg hD hY]
  have hdZ : n*u+l*w ≤ Z := by
    have h : n*u+l*w ≤ D*Y := by dsimp only [D,Y]; nlinarith only [mul_nonneg hn hw,mul_nonneg hl hu]
    dsimp only [Z]
    linarith only [h,sq_nonneg i,mul_nonneg hη (sq_nonneg Y)]
  have nn : n^2 ≤ A*Z := by
    apply le_of_mul_le_mul_left _ hk
    calc
      _ ≤ K*i^2+E*η*l^2+W*(n*u+l*w) := hN
      _ ≤ K*Z+E*Z+W*Z := by
        rw [mul_assoc E]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hiZ hK) (mul_le_mul_of_nonneg_left hlZ hE))
          (mul_le_mul_of_nonneg_left hdZ hW)
      _ = k*(A*Z) := by dsimp only [A]; field_simp
  have ll : l^2 ≤ J*Z := by
    have hrz : R*η*l^2 ≤ R*Z := (mul_assoc R _ _).le.trans (mul_le_mul_of_nonneg_left hlZ hR)
    calc
      _ ≤ M*(6*n^2+(R*η*l^2+W*(n*u+l*w))) := hL
      _ ≤ M*(6*(A*Z)+(R*Z+W*Z)) := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left nn (by norm_num : 0 ≤ (6:ℝ)))
        (add_le_add hrz (mul_le_mul_of_nonneg_left hdZ hW))) hM
      _ = _ := by dsimp only [J]; ring
  have sum : Y^2 ≤ C*Z := by
    have hs : Y^2 ≤ 2*(A+J)*Z := by dsimp only [Y]; nlinarith only [nn,ll,sq_nonneg (n-l)]
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hZ)
  have sm : 4*C*η ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hsmall
    linarith
  exact absorb_energy hc sm hi hD sum

end ChaplyginBlowup.Acoustic
