import ChaplyginBlowup.WeightedFlowConjugatedSpatialJets

/-! Evaluate the integer Sobolev norm of the conjugated field at each
closed time, while the pointwise estimate keeps the weight outside the jet. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 11500000 in
theorem weightedFlow_physicalSobolevSlice_of_orderEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Space → E} (hu : ContDiff ℝ ∞ u)
    {a R C G : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure fun x => (χ x)^2
    let W (k : ℕ) (i : Fin k → Fin 3) := orderedDerivative ((List.ofFn i).map axis) (fun y => χ y • u y)
    (∀ m, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ m x, χ x*‖iteratedFDeriv ℝ m u x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ k i, MemLp (W k i) 2 volume) ∧ ∀ (m : ℕ) x,
      Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*∑ i : Fin k → Fin 3, (lpNorm (W k i) 2 volume)^2)+
        χ x*‖orderedWordJet axis u x m‖ ≤ Real.exp ((((2:ℝ)^16+6)*C+2)*G*((m:ℝ)+1)^16) := by
  intro χ μ W hL hP
  let V (x : Space) := χ x • u x
  let F := ((2:ℝ)^16+6)*C
  let B (m : ℕ) := Real.exp (F*G*((m:ℝ)+1)^16)
  have hV : ContDiff ℝ ∞ V := ((conjugatingWeight_contDiff a R).smul hu)
  have hF : C ≤ F := le_mul_of_one_le_left (zero_le_one.trans hC) (by norm_num)
  have hGF : 0 ≤ F*G := mul_nonneg ((zero_le_one.trans hC).trans hF) (zero_le_one.trans hG)
  have hJet := weightedFlow_conjugated_spatialJets_orderEnvelope hu ha hR hC hG hL
  have hEach (k : ℕ) (i : Fin k → Fin 3) : MemLp (W k i) 2 volume ∧ lpNorm (W k i) 2 volume ≤ B k := by
    let g (x : Space) := orderedWordJet axis V x k
    have hCont : Continuous (W k i) := by
      change Continuous (orderedDerivative ((List.ofFn i).map axis) V)
      exact (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hV.contDiffOn)).continuous
    have hDom (x : Space) : ‖W k i x‖ ≤ ‖g x‖ := by
      simpa only [W,g,orderedWordJet,List.map_ofFn] using PiLp.norm_apply_le (g x) i
    have hMem := (hJet k).1
    refine ⟨hMem.norm.mono' hCont.aestronglyMeasurable (Eventually.of_forall hDom),?_⟩
    have hMon := lpNorm_mono_real hMem.norm hDom
    rw [lpNorm_norm hMem.1] at hMon
    exact hMon.trans (hJet k).2
  refine ⟨fun k i => (hEach k i).1,?_⟩
  intro m x
  have hB (k : ℕ) (hk : k ≤ m) : B k ≤ B m := by
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 16) hGF
    have hk' : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hk
    exact add_le_add hk' le_rfl
  have hCount (k : ℕ) (hk : k ≤ m) :
      (∑ i : Fin k → Fin 3, (lpNorm (W k i) 2 volume)^2) ≤ (3:ℝ)^k*(B m)^2 := calc
    _ ≤ ∑ _i : Fin k → Fin 3, (B m)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ lpNorm_nonneg ((hEach k i).2.trans (hB k hk)) 2
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hBinom : (∑ k ∈ range (m+1), (m.choose k:ℝ)*(3:ℝ)^k) = (4:ℝ)^m := by
    simpa only [show (3:ℝ)+1=4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using (add_pow (3:ℝ) 1 m).symm
  have hSob : Real.sqrt (∑ k ∈ range (m+1), (m.choose k:ℝ)*
      ∑ i : Fin k → Fin 3, (lpNorm (W k i) 2 volume)^2) ≤ (2:ℝ)^m*B m := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ (2:ℝ)^m*B m)).mpr
    calc
      _ ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ)*((3:ℝ)^k*(B m)^2) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (hCount k (Nat.lt_succ_iff.mp (mem_range.mp hk))) (Nat.cast_nonneg _)
      _ = (4:ℝ)^m*(B m)^2 := by simp only [← mul_assoc,← sum_mul,hBinom]
      _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm m 2,pow_mul] <;> norm_num
  have hAxes (i : Fin 3) : ‖axis i‖ ≤ 1 := by simp [axis,PiLp.norm_single]
  have hTop := norm_orderedWordJet_le_of_iteratedFDerivWithin isOpen_univ (mem_univ x) axis zero_le_one hAxes u hu.contDiffOn m
  rw [iteratedFDerivWithin_univ,mul_one] at hTop
  have hSquare : Real.sqrt (Fintype.card (Fin 3)) ≤ 2 := by
    rw [Fintype.card_fin]
    exact (Real.sqrt_le_sqrt (show (3:ℝ)≤4 by norm_num)).trans_eq (by norm_num)
  have hP' : χ x*‖orderedWordJet axis u x m‖ ≤ (2:ℝ)^m*B m := by
    have hBound := (hP m x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (zero_le_one.trans hG)) (by positivity)))
    have hMul := (mul_le_mul_of_nonneg_left hTop (conjugatingWeight_pos a R x).le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSquare m)
        (norm_nonneg _)) (conjugatingWeight_pos a R x).le)
    exact (hMul.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hBound (by positivity))
  have hM : (m:ℝ)+1 ≤ G*((m:ℝ)+1)^16 := calc
    _ ≤ ((m:ℝ)+1)^16 := by
      simpa only [pow_one] using pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m))
        (show (1:ℕ)≤16 by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hG
  refine (add_le_add hSob hP').trans ?_
  calc
    _ = Real.exp (((m:ℝ)+1)*Real.log 2)*B m := by
      rw [add_mul,one_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ _ := by
      dsimp only [B,F]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have hLog : ((m:ℝ)+1)*Real.log 2 ≤ (m:ℝ)+1 := by
        exact mul_le_of_le_one_right (by positivity) (by linarith only [h₂])
      nlinarith only [hM,hLog]

theorem weightedFlow_physicalSobolevSlice_manuscriptClass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Space → E} (hu : ContDiff ℝ ∞ u)
    {a R C G : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure fun x => (χ x)^2
    let D := ((2:ℝ)^16+6)*C+2
    let H := Real.exp (D*G)
    let A := (2:ℝ)^16*(D*G)
    let W (k : ℕ) (i : Fin k → Fin 3) := orderedDerivative ((List.ofFn i).map axis) (fun y => χ y • u y)
    (∀ m, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ m x, χ x*‖iteratedFDeriv ℝ m u x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    1 ≤ H ∧ 0 ≤ A ∧ Real.log H+Real.log 1+A = (1+(2:ℝ)^16)*D*G ∧
    (∀ k i, MemLp (W k i) 2 volume) ∧ ∀ (m : ℕ) x,
      Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*∑ i : Fin k → Fin 3, (lpNorm (W k i) 2 volume)^2)+
        χ x*‖orderedWordJet axis u x m‖ ≤ H*weight m A 1 := by
  intro χ μ D H A W hL hP
  obtain ⟨hMem,hSob⟩ := weightedFlow_physicalSobolevSlice_of_orderEnvelope hu ha hR hC hG hL hP
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hC)) zero_le_two
  have hCost : 0 ≤ D*G := mul_nonneg hD (zero_le_one.trans hG)
  have hLog : Real.log H+Real.log 1+A = (1+(2:ℝ)^16)*D*G := by
    dsimp only [H,A]
    rw [Real.log_exp,Real.log_one,add_zero]
    ring
  refine ⟨Real.one_le_exp hCost,by dsimp only [A]; positivity,hLog,hMem,?_⟩
  exact fun m x => (hSob m x).trans (manuscriptFlow_orderEnvelope_le_weight hD hG m)

end ChaplyginBlowup.Acoustic
