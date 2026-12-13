import ChaplyginBlowup.OuterSeedFlowSpatialCost
import ChaplyginBlowup.OuterSeedFlowWeightedPointwise

/-! A single derivative class for the actual first packet's
forward and inverse spatial particle maps. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

private theorem exists_shifted_flow_spatial_cost (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P rv A : ℝ}, 2 ≤ P → 1 ≤ rv → 0 ≤ A →
      ∃ H r B : ℝ, P ≤ H ∧ 1 ≤ r ∧ 0 ≤ B ∧
        Real.log H+Real.log r+B ≤ C*(1+Real.log P+Real.log rv+A) ∧
        ∀ n : ℕ,
          let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
          c*(3:ℝ)^n*(P^(15*((n+2)+1))*Real.exp ((9+Real.log D)*(((n+2:ℕ):ℝ)+1)^4)*
            weight (n+2) A rv) ≤ H*weight n B r := by
  rcases lemma_3_4 with ⟨Cs,hCs,shift⟩
  let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
  let d := 81*(9+Real.log D)
  let S := Cs*3^16
  let c₀ := max 1 c
  let L := Real.log c₀+Real.log 3+S*(1+d)+(1+d)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hd : 0 ≤ d := by
    have := Real.log_nonneg hD
    dsimp only [d]
    positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hc₀ : 1 ≤ c₀ := le_max_left _ _
  have hL : 0 ≤ L := by
    have := Real.log_nonneg hc₀
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    dsimp only [L]
    positivity
  refine ⟨L+65+S,by positivity,?_⟩
  intro P rv A hP hrv hA
  let M := S*(1+A+d)
  let H := c₀*P^45*rv^2*Real.exp M
  let r := 3*P^15*rv
  let B := A+1+A+d
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_lt_one.trans_le hP₁
  have hrv₀ := zero_lt_one.trans_le hrv
  have hc₀₀ := zero_lt_one.trans_le hc₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hH : P ≤ H := calc
    _ ≤ P^45 := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ 45 by decide)
    _ ≤ c₀*P^45 := le_mul_of_one_le_left (by positivity) hc₀
    _ ≤ c₀*P^45*rv^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hrv)
    _ ≤ H := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hM)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hP₁)) hrv
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨H,r,B,hH,hr,hB,?_,?_⟩
  · have hpLog := Real.log_nonneg hP₁
    have hvLog := Real.log_nonneg hrv
    let J := 1+Real.log P+Real.log rv+A
    have hJ : 1 ≤ J := by dsimp only [J]; linarith only [hpLog,hvLog,hA]
    have hJP : Real.log P ≤ J := by dsimp only [J]; linarith only [hvLog,hA]
    have hJV : Real.log rv ≤ J := by dsimp only [J]; linarith only [hpLog,hA]
    have hJA : A ≤ J := by dsimp only [J]; linarith only [hpLog,hvLog]
    have hEq : Real.log H+Real.log r+B =
        L+60*Real.log P+3*Real.log rv+(S+2)*A := by
      dsimp only [H,r,M,B,L]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul hc₀₀.ne' (pow_ne_zero _ hP₀.ne'),
        Real.log_mul (by positivity) hrv₀.ne',
        Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (pow_ne_zero _ hP₀.ne')]
      simp only [Real.log_pow,Nat.cast_ofNat]
      ring
    change _ ≤ (L+65+S)*J
    rw [hEq]
    have h := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hJ hL)
        (mul_le_mul_of_nonneg_left hJP (by norm_num : (0:ℝ) ≤ 60)))
      (add_le_add (mul_le_mul_of_nonneg_left hJV (by norm_num : (0:ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hJA (show 0 ≤ S+2 by positivity)))
    nlinarith only [h]
  · intro n D'
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have h₁ : (n:ℝ)+3 ≤ 3*((n:ℝ)+1) := by linarith only [hn]
    have h₂ : ((n:ℝ)+1)^4 ≤ ((n:ℝ)+1)^15 :=
      pow_le_pow_right₀ (le_add_of_nonneg_left hn) (by decide)
    have hExp : (9+Real.log D)*(((n+2:ℕ):ℝ)+1)^4 ≤ d*((n:ℝ)+1)^15 := by
      simp only [Nat.cast_add,Nat.cast_ofNat]
      have he : (n:ℝ)+2+1 = (n:ℝ)+3 := by ring
      rw [he]
      have hpow : ((n:ℝ)+3)^4 ≤ 81*((n:ℝ)+1)^15 := calc
        _ ≤ (3*((n:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) h₁ 4
        _ = 81*((n:ℝ)+1)^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by norm_num)
      have hlog := Real.log_nonneg hD
      exact (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 9+Real.log D by positivity)).trans_eq
        (by dsimp only [d]; ring)
    have hW : 0 ≤ weight (n+2) A rv := by unfold weight; positivity
    have hShift := (shift n 2 A d rv 1 hA hd hrv zero_lt_one le_rfl).1
    have hPhase : Real.exp (d*((n:ℝ)+1)^15)*weight (n+2) A rv ≤
        rv^2*Real.exp M*weight n B rv := by
      have hExponent : Cs*(1+A+d)*(1+((2:ℕ):ℝ))^16*((1:ℝ)⁻¹)^15 = M := by
        simp only [M,S,Nat.cast_ofNat,inv_one,one_pow,mul_one,
          show (1:ℝ)+2 = 3 by norm_num]
        ac_rfl
      have hIndex : A+(1:ℝ)*(1+A+d) = B := by simp only [B,one_mul,add_assoc]
      rwa [hExponent,hIndex] at hShift
    have hPower : P^(15*((n+2)+1)) = P^45*(P^15)^n := by
      rw [show 15*((n+2)+1) = 45+15*n by omega,pow_add,pow_mul P 15 n]
    calc
      _ ≤ c₀*(3:ℝ)^n*(P^(15*((n+2)+1))*(Real.exp (d*((n:ℝ)+1)^15)*weight (n+2) A rv)) := by
        simp only [mul_assoc]
        exact mul_le_mul (le_max_right _ _)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) hW) (by positivity))
            (by positivity))
          (by positivity) hc₀₀.le
      _ ≤ c₀*(3:ℝ)^n*(P^(15*((n+2)+1))*(rv^2*Real.exp M*weight n B rv)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPhase (by positivity)) (by positivity)
      _ = H*weight n B r := by
        rw [hPower]
        simp only [H,r,weight,mul_pow]
        ring


set_option maxHeartbeats 16000000 in
/-- The true two-time maps on the first packet's closed window have one
spatial derivative class. At an endpoint this gives the original forward
and inverse maps, including their first derivatives. -/
theorem exists_first_ray_particle_spatial_class :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K aw R budget : ℝ} {f : Flow},
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2)) →
      1 ≤ K → 0 ≤ aw → aw ≤ (3:ℝ)/2 → 1 ≤ R →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      WeightedSeedStateClass f T aw R budget →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)) slab →
      ∃ H r B : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ B ∧
        Real.log H+Real.log r+B ≤ C*(1+Real.log (1+T)+Real.log K+budget) ∧
        (∀ (n : ℕ), 2 ≤ n → ∀ (s t : I) x,
          let Y (y : Space) := ray.maps t ((ray.maps s).symm y)
          conjugatingWeight aw R x*‖iteratedFDeriv ℝ n Y x‖ ≤ H*weight n B r) ∧
        ∀ (n : ℕ), 0 < n → ∀ (t : I) x,
          ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n B r ∧
          ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ H*weight n B r := by
  rcases exists_first_ray_weighted_spatial_tensor_bound with ⟨c,hc,tensor⟩
  rcases exists_shifted_flow_spatial_cost c with ⟨C,hC,normalize⟩
  refine ⟨3*C,by positivity,?_⟩
  intro μ S ℓ K aw R budget f ray hK haw haw' hR T I slab state smooth
  have hT := ray.time_pos
  have hTime : 1 ≤ 1+T := le_add_of_nonneg_right hT.le
  have hTensor := tensor ray hK haw haw' hR state smooth
  rcases hTensor with ⟨H₀,rv,A,hH₀,hrv,hA,hLog,hTensor⟩
  let J := H₀*rv*Real.exp A
  let P := 2*((1+T)*(K*J))
  have hJ : 1 ≤ J :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH₀ hrv) (Real.one_le_exp hA)
  have hKJ := one_le_mul_of_one_le_of_one_le hK hJ
  have hP : 2 ≤ P :=
    le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hTime hKJ)
  have hCommon : (1+T)*(K*J) ≤ P := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hTimeP : 1+T ≤ P :=
    (le_mul_of_one_le_right (zero_le_one.trans hTime) hKJ).trans hCommon
  have hKJP : K*J ≤ P :=
    (le_mul_of_one_le_left (zero_le_one.trans hKJ) hTime).trans hCommon
  have hKP : K ≤ P := (le_mul_of_one_le_right (zero_le_one.trans hK) hJ).trans hKJP
  have hJP : J ≤ P := (le_mul_of_one_le_left (zero_le_one.trans hJ) hK).trans hKJP
  have hH₀P : H₀ ≤ P :=
    (le_mul_of_one_le_right (zero_le_one.trans hH₀) (one_le_mul_of_one_le_of_one_le hrv (Real.one_le_exp hA))
      |>.trans_eq (by dsimp only [J]; ring)).trans hJP
  have hLip : max 1 (H₀*weight 1 A rv) ≤ P := by
    apply max_le (one_le_two.trans hP)
    have hEq : H₀*weight 1 A rv = J := by simp only [J,weight,pow_one,Nat.factorial_one,Nat.cast_one,
      one_pow,mul_one,mul_assoc]
    exact hEq.trans_le hJP
  have hNormalize := normalize hP hrv hA
  rcases hNormalize with ⟨H,r,B,hH,hr,hB,hCost,hScalar⟩
  have hBudget : Real.log H+Real.log r+B ≤ 3*C*(1+Real.log (1+T)+Real.log K+budget) := by
    apply hCost.trans
    have hExp : Real.log P = Real.log 2+Real.log (1+T)+Real.log K+Real.log H₀+Real.log rv+A := by
      dsimp only [P,J]
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),
        Real.log_mul (zero_lt_one.trans_le hTime).ne' (by positivity),
        Real.log_mul (zero_lt_one.trans_le hK).ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
        Real.log_mul (zero_lt_one.trans_le hH₀).ne' (zero_lt_one.trans_le hrv).ne']
      ring
    have h2 : Real.log 2 ≤ 1 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    have ht := Real.log_nonneg hTime
    have hk := Real.log_nonneg hK
    have hh := Real.log_nonneg hH₀
    have hv := Real.log_nonneg hrv
    have hb : 0 ≤ budget := (by positivity : 0 ≤ Real.log H₀+Real.log rv+A).trans hLog
    rw [hExp, mul_comm 3 C, mul_assoc C 3]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [h2,ht,hk,hh,hv,hA,hb,hLog]
  have hHigh (n : ℕ) (hn : 2 ≤ n) (s t : I) x :
      conjugatingWeight aw R x*‖iteratedFDeriv ℝ n (fun y => ray.maps t ((ray.maps s).symm y)) x‖ ≤
        H*weight n B r := by
    have hD := parentWeightedDisplacementCost_le hT.le hK haw haw' hR hH₀ hrv hP hTimeP hKP hH₀P hLip (n+2)
    exact (hTensor n hn s t x).trans
      ((mul_le_mul_of_nonneg_left hD (by positivity)).trans (hScalar n))
  refine ⟨H,r,B,(one_le_two.trans hP).trans hH,hr,hB,hBudget,hHigh,?_⟩
  intro n hn t x
  by_cases h : n = 1
  · subst n
    have hForward : Differentiable ℝ (ray.maps t : Space → Space) :=
      (ray.smooth_forward.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun y => ⟨t.property,mem_univ y⟩)).differentiable (by simp)
    have hBackward : Differentiable ℝ ((ray.maps t).symm : Space → Space) :=
      (ray.smooth_inverse.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun y => ⟨t.property,mem_univ y⟩)).differentiable (by simp)
    have hY := inverseFlowJacobian_eq_fderiv_symm ray.maps t ((ray.maps t).symm x) hForward hBackward
    rw [(ray.maps t).apply_symm_apply x] at hY
    have hYBound : ‖fderiv ℝ ((ray.maps t).symm : Space → Space) x‖ ≤ K :=
      hY.symm ▸ (ray.distortion t ((ray.maps t).symm x)).2
    have hW : 1 ≤ weight 1 B r := by
      simp only [weight,pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one]
      exact one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp hB)
    have hKh : K ≤ H*weight 1 B r := (hKP.trans hH).trans
      (le_mul_of_one_le_right (zero_le_two.trans hP |>.trans hH) hW)
    simpa only [norm_iteratedFDeriv_one,velocityJacobian] using
      And.intro ((ray.distortion t x).1.trans hKh) (hYBound.trans hKh)
  · have hn' : 2 ≤ n := by omega
    let zero : I := ⟨0,le_rfl,hT.le⟩
    have hZeroInv (y : Space) : (ray.maps 0).symm y = y :=
      (ray.initial ((ray.maps 0).symm y)).symm.trans ((ray.maps 0).apply_symm_apply y)
    have hX : (fun y : Space => ray.maps t ((ray.maps zero).symm y)) = (ray.maps t : Space → Space) :=
      funext fun y => congrArg (ray.maps t) (hZeroInv y)
    have hY : (fun y : Space => ray.maps zero ((ray.maps t).symm y)) = ((ray.maps t).symm : Space → Space) :=
      funext fun y => ray.initial ((ray.maps t).symm y)
    have hWeight : 1 ≤ conjugatingWeight aw R x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have h₁ := hHigh n hn' zero t x
    have h₂ := hHigh n hn' t zero x
    rw [hX] at h₁
    rw [hY] at h₂
    exact ⟨(le_mul_of_one_le_left (norm_nonneg _) hWeight).trans h₁,
      (le_mul_of_one_le_left (norm_nonneg _) hWeight).trans h₂⟩


/-- The phase graph uses the inverse of the same actual parent maps.
The spatial identity contributes only at the first positive order. -/
theorem FirstOuterRayPhysicalFlow.phase_pair_jets_le
    {μ S ℓ K H a R : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hH : 1 ≤ H) (ha : 0 ≤ a) (hR : 1 ≤ R) (l : Space →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    (t : Icc (0:ℝ) (S/μ))
    (hY : ∀ n : ℕ, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ H*weight n a R)
    (n : ℕ) (hn : 0 < n) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => (y,l ((ray.maps t).symm y))) x‖ ≤ H*weight n a R := by
  let Y : Space → Space := (ray.maps t).symm
  have hYs : ContDiff ℝ ∞ Y := ray.smooth_inverse.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have hφ : ContDiff ℝ ∞ (l ∘ Y) := l.contDiff.comp hYs
  have hw : 1 ≤ weight n a R := by
    have hnF : (1:ℝ) ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    unfold weight
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hR) (one_le_pow₀ hnF)) (Real.one_le_exp (by positivity))
  change ‖iteratedFDeriv ℝ n (fun y => ((id : Space → Space) y,(l ∘ Y) y)) x‖ ≤ _
  rw [iteratedFDeriv_prodMk (contDiff_id (𝕜 := ℝ) (E := Space)).contDiffAt hφ.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n),ContinuousMultilinearMap.opNorm_prod]
  apply max_le
  · have hId : ‖iteratedFDeriv ℝ n (id : Space → Space) x‖ ≤ 1 := by
      by_cases hn1 : n = 1
      · subst n
        simp
      · rw [iteratedFDeriv_spaceId_eq_zero (by omega)]
        simp
    exact hId.trans (one_le_mul_of_one_le_of_one_le hH hw)
  · have h := l.norm_iteratedFDeriv_comp_left (n := n) (x := x)
      (hYs.contDiffAt) (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) hl)).trans (hY n hn x)

/-- The Gram frame has the same spatial estimates as the gradient of
the forward particle map. Restriction to the original label ball
keeps this estimate at the boundary. -/
theorem FirstOuterRayPhysicalFlow.gramFrame_spatial_jets_le
    {μ S ℓ K H a R : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hℓ : 0 < ℓ) (E : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (t : Icc (0:ℝ) (S/μ))
    (hX : ∀ n : ℕ, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n a R)
    (n : ℕ) (y : Metric.closedBall (0:Space) ℓ) :
    let L := Metric.closedBall (0:Space) ℓ
    let Q (x : Space) := (velocityJacobian (fun z => ray.maps z.1 z.2) (t,x)).comp E.toContinuousLinearMap
    ‖iteratedFDerivWithin ℝ n Q L y‖ ≤ H*weight (n+1) a R := by
  intro L Q
  let X : Space → Space := ray.maps t
  let P₂ := EuclideanSpace ℝ (Fin 2)
  let J : (Space →L[ℝ] Space) →L[ℝ] P₂ →L[ℝ] Space :=
    (compL ℝ P₂ Space Space).flip E.toContinuousLinearMap
  have hE : ‖E.toContinuousLinearMap‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    simp
  have hJ : ‖J‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    change ‖z.comp E.toContinuousLinearMap‖ ≤ _
    exact (z.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) hE)
  have hXs : ContDiff ℝ ∞ X := ray.smooth_forward.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have hDiff : ContDiff ℝ ∞ (fderiv ℝ X) := hXs.fderiv_right (by simp)
  have hQ : ContDiff ℝ ∞ Q := J.contDiff.comp hDiff
  have hL : UniqueDiffOn ℝ L :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self hℓ)⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hL
    ((contDiff_infty.mp hQ n).contDiffAt) y.property]
  change ‖iteratedFDeriv ℝ n (J ∘ fderiv ℝ X) y‖ ≤ _
  have h := J.norm_iteratedFDeriv_comp_left (n := n) (x := (y:Space)) hDiff.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hCost := h.trans (mul_le_of_le_one_left (norm_nonneg _) hJ)
  rw [norm_iteratedFDeriv_fderiv] at hCost
  simpa only [Nat.add_comm] using hCost.trans (hX (n+1) (by omega) y)

end ChaplyginBlowup.Seed
