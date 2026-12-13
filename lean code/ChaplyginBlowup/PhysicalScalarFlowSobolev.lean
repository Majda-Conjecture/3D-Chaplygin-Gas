import ChaplyginBlowup.FlowPartitionWeightedSlice
import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.LocalSobolevTwo
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.CompleteFlowOrderCost
import ChaplyginBlowup.CompleteFlowSobolevAtBothOrders

/-! Spatial coefficient composition in (3.72). Orders zero and one
follow by change of variables. Higher orders use the partition estimate
of Section 3.4 with the high derivative on one factor at a time. -/
noncomputable section
open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Sobolev

set_option maxHeartbeats 9500000 in
theorem physicalScalarComposition_coordinateL2_of_flow {P : ℝ} (hP : 2 ≤ P) {a m : ℕ}
    {Y : Space → Space} {d J K M N D L : ℝ}
    (hY : hasPhysicalCompositionBounds Y m d J K M N) (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hKa : K ≤ P^a) (hJK : J ≤ 6*K^6) (hN : 0 < N) (hD : 0 ≤ D) (hL : 0 < L)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLx : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hData : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ D) :
    let A := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let θ (k : ℕ) := ((k:ℝ)+1)^3*max 1 (Real.log ((k:ℝ)+2))
    let B := P^((6*a+3)*(m+1))*Real.exp ((8+Real.log A)*(θ m))
    CoordinateL2Bound (f ∘ Y) m ((1+2*K*J+B)*(D+L*N)) := by
  intro A θ B
  obtain ⟨hy,_,hMap,hFirst,_,hmW,hNW⟩ := hY
  have hP₁ := one_le_two.trans hP
  have hPpos := zero_lt_two.trans_le hP
  have hJ₀ := zero_le_one.trans hJ
  have hK₀ := zero_le_one.trans hK
  have hA₁ : 1 ≤ A := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hc : 0 ≤ 8+Real.log A := by linarith only [Real.log_nonneg hA₁]
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hPpos.le _) (Real.exp_pos _).le
  have hmθ : Monotone θ := by
    intro r s hrs
    have h : (r:ℝ) ≤ s := Nat.cast_le.mpr hrs
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [h]) _)
      (max_le_max le_rfl (Real.log_le_log (by positivity) (by linarith only [h])))
      (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hμ : densityMeasure (fun x : Space => (conjugatingWeight 0 1 x)^2) = volume := by
    change (volume : Measure Space).withDensity _ = volume
    simp [conjugatingWeight]
  have hCost (r : ℕ) (hr : r ≤ m) (hr₂ : 2 ≤ r) :
      let z := r-1
      let c := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^z)*max 1 ‖spatialOperatorEntries‖
      let S := (univ : Finset (OrderedFinpartition r)).filter (fun k => 2 ≤ k.length)
      (S.card:ℝ)*(J^(1/2:ℝ)*c^(r+1)*(2*(z:ℝ))^((z:ℝ)^2/2)*K^r) ≤ B := by
    intro z c S
    have hC : c = A*(3:ℝ)^z := by dsimp only [c,A]; ring
    rw [hC]
    exact (completeFlow_composition_factor_cubicLog hP hK hJ₀ hJK hr₂ hKa).trans
      (mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr)))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmθ hr) hc)) (Real.exp_pos _).le (by positivity))
  have atOrder (r : ℕ) (hr : r ≤ m) :
      MemLp (iteratedFDeriv ℝ r (f ∘ Y)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ r (f ∘ Y)) 2 volume ≤ (1+2*K*J+B)*(D+L*N) := by
    by_cases hr₂ : 2 ≤ r
    · have hwm (j : ℕ) (hj : j ≤ r-1) := hmW j (Nat.le_trans hj (Nat.sub_le_sub_right hr 1))
      have hwn (j : ℕ) (hj : j ≤ r-1) := hNW j (Nat.le_trans hj (Nat.sub_le_sub_right hr 1))
      have hj (j : ℕ) (hh : j ≤ r-1) : j+1 ≤ m := by omega
      have H := weightedScalarComposition_iteratedFDeriv_tame hf hy hr₂ (weightExponent := 0) (R := 1)
        zero_lt_one hJ hL hK hD hN hLx (fun x => (hFirst x).1) (fun x => (hFirst x).2)
        (hμ.symm ▸ hMap) (fun j hh => hμ.symm ▸ And.intro (hData _ (hj j hh)).1 (hwm j hh))
        (fun j hh => hμ.symm ▸ And.intro (hData _ (hj j hh)).2 (hwn j hh))
      simp only [hμ,abs_zero,zero_div,add_zero] at H
      refine ⟨H.1,H.2.trans ?_⟩
      have hLN := mul_nonneg hL.le hN.le
      calc
        _ ≤ L*N+B*(D+L*N) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hCost r hr hr₂) (add_nonneg hD hLN))
        _ ≤ (1+B)*(D+L*N) := by rw [add_mul,one_mul]; linarith only [hD]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg (mul_nonneg zero_le_two hK₀) hJ₀]) (add_nonneg hD hLN)
    · have hr₁ : r ≤ 1 := by omega
      have hYD (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) (x : Space) : ‖iteratedFDeriv ℝ i Y x‖ ≤ K^i := by
        have hi₁ : i = 1 := by omega
        subst i
        simpa only [pow_one,norm_iteratedFDeriv_one] using (hFirst x).1
      obtain ⟨hm,hb⟩ := weighted_lpNorm_iteratedFDeriv_comp_of_map_le hy hf hJ₀ hK₀ hMap r hYD
        (fun i hi => (hData i (hi.trans hr)).1)
      have hNorm : (∑ i : Fin (r+1), lpNorm (iteratedFDeriv ℝ i.val f) 2 volume) ≤ 2*D := calc
        _ ≤ ∑ _i : Fin (r+1), D := Finset.sum_le_sum fun i _ => (hData _ ((Nat.le_of_lt_succ i.isLt).trans hr)).2
        _ = (r+1:ℕ)*D := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r+1 ≤ 2)) hD
      have hfac : (r.factorial:ℝ) ≤ 1 := by interval_cases r <;> norm_num
      have hKpow : K^r ≤ K := (pow_le_pow_right₀ hK hr₁).trans_eq (pow_one K)
      have hroot : J^(1/2:ℝ) ≤ J := by
        simpa only [Real.sqrt_eq_rpow] using Real.sqrt_le_self_iff.mpr (Or.inr hJ)
      have hF : (r.factorial:ℝ)*K^r ≤ K := (mul_le_mul hfac hKpow (pow_nonneg hK₀ _) zero_le_one).trans_eq (one_mul _)
      refine ⟨hm,hb.trans ?_⟩
      calc
        _ ≤ K*J*(2*D) := mul_le_mul (mul_le_mul hF hroot (Real.rpow_nonneg hJ₀ _) hK₀) hNorm
          (Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (mul_nonneg hK₀ hJ₀)
        _ = (2*K*J)*D := by ring
        _ ≤ _ := mul_le_mul (by linarith only [hB]) (le_add_of_nonneg_right (mul_nonneg hL.le hN.le))
          hD (by positivity)
  intro l hl
  obtain ⟨hm,hb⟩ := atOrder l.length hl
  have h := orderedCoordinate_norm_le_iterated (hf.comp hy) l hm
  exact ⟨h.1,h.2.trans hb⟩

theorem exists_scalarGradient_sup_of_physicalWords :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Space → ℝ}, ContDiff ℝ ∞ f → ∀ {N : ℝ}, CoordinateL2Bound f 3 N →
    ∀ x, ‖fderiv ℝ f x‖ ≤ C*N := by
  obtain ⟨A,hA,hSup⟩ := exists_scalar_sup_bound_of_two_derivatives
  refine ⟨36*A,by positivity,?_⟩
  intro f hf N hN x
  let g (i : Fin 3) := directional (axis i) f
  have hAxis (i : Fin 3) : ‖g i x‖ ≤ A*(12*N) := by
    have h₀ := hN [i] (by change 1 ≤ 3; decide)
    have h₁ (j : Fin 3) := hN [j,i] (by change 2 ≤ 3; decide)
    have h₂ (j : Fin 3) := hN [j,j,i] (by change 3 ≤ 3; decide)
    have hs : ContDiff ℝ ∞ (g i) := contDiffOn_univ.mp
      (directional_contDiffOn isOpen_univ (axis i) hf.contDiffOn)
    have Q := hSup (g i) hs h₀.1 (fun j => (h₁ j).1) (fun j => (h₂ j).1) x
    refine Q.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    calc
      _ ≤ ∑ _j : Fin 3, (N+2*N+N) := Finset.sum_le_sum fun j _ =>
        add_le_add (add_le_add h₀.2 (mul_le_mul_of_nonneg_left (h₁ j).2 zero_le_two)) (h₂ j).2
      _ = _ := by simp [nsmul_eq_mul]; ring
  refine (opNorm_le_sum_axis (fderiv ℝ f x)).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, A*(12*N) := Finset.sum_le_sum fun i _ => hAxis i
    _ = _ := by simp [nsmul_eq_mul]; ring

set_option maxHeartbeats 3000000 in
theorem exists_scalarComposition_of_fixed_and_high_physicalWords :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ} (hP : 2 ≤ P) {a m : ℕ} {Y : Space → Space}
    {d J K L N B₀ B₁ : ℝ}, hasPhysicalCompositionBounds Y m d J K L N → 1 ≤ J → 1 ≤ K →
    K ≤ P^a → J ≤ 6*K^6 → 0 < N → 0 < B₀ → 0 ≤ B₁ →
    ∀ (f : Space → ℝ), ContDiff ℝ ∞ f → CoordinateL2Bound f 3 B₀ → CoordinateL2Bound f m B₁ →
    let A := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let θ := ((m:ℝ)+1)^3*max 1 (Real.log ((m:ℝ)+2))
    let E := 1+2*K*J+P^((6*a+3)*(m+1))*Real.exp ((8+Real.log A)*θ)
    CoordinateL2Bound (f ∘ Y) m (E*((3:ℝ)^m*B₁+C*B₀*N)) := by
  obtain ⟨C,hC,hGrad⟩ := exists_scalarGradient_sup_of_physicalWords
  refine ⟨C,hC,?_⟩
  intro P hP a m Y d J K L N B₀ B₁ hY hJ hK hKa hJK hN hB₀ hB₁ f hf hLo hHi A θ E
  have hd (j : ℕ) (hj : j ≤ m) :
      MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space) ∧ lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ (3:ℝ)^m*B₁ := by
    have h := lpNorm_iteratedFDeriv_le_coordinateWords hf j volume hB₁ (fun w hw => hHi w (hw.le.trans hj))
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB₁)⟩
  exact physicalScalarComposition_coordinateL2_of_flow hP hY hJ hK hKa hJK hN (by positivity) (mul_pos hC hB₀)
    f hf (hGrad hf hLo) hd

/-- Apply the same flow to the nine entries of a physical coefficient
matrix. The bound contains one high-order norm even after reassembly. -/
theorem exists_matrixComposition_of_fixed_and_high_physicalWords :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ} (hP : 2 ≤ P) {a m : ℕ} {Y : Space → Space}
    {d J K L N B₀ B₁ : ℝ}, hasPhysicalCompositionBounds Y m d J K L N → 1 ≤ J → 1 ≤ K →
    K ≤ P^a → J ≤ 6*K^6 → 0 < N → 0 < B₀ → 0 ≤ B₁ →
    ∀ (f : Space → SpatialMatrixEntries), ContDiff ℝ ∞ f →
    CoordinateL2Bound f 3 B₀ → CoordinateL2Bound f m B₁ →
    let A := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let θ := ((m:ℝ)+1)^3*max 1 (Real.log ((m:ℝ)+2))
    let E := 1+2*K*J+P^((6*a+3)*(m+1))*Real.exp ((8+Real.log A)*θ)
    CoordinateL2Bound (f ∘ Y) m (9*(E*((3:ℝ)^m*B₁+C*B₀*N))) := by
  obtain ⟨C,hC,hComp⟩ := exists_scalarComposition_of_fixed_and_high_physicalWords
  refine ⟨C,hC,?_⟩
  intro P hP a m Y d J K L N B₀ B₁ hY hJ hK hKa hJK hN hB₀ hB₁ f hf hLo hHi A θ E
  let I := Fin 3 × Fin 3
  let Q (i : I) : SpatialMatrixEntries →L[ℝ] ℝ := EuclideanSpace.proj i
  have hQ (i : I) : ‖Q i‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖v i‖ ≤ 1*‖v‖
    rw [one_mul]
    exact PiLp.norm_apply_le v i
  have component {j : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : CoordinateL2Bound f j B) (i : I) :
      CoordinateL2Bound (Q i ∘ f) j B := by
    intro l hl
    have H := (h.map (Q i) hf) l hl
    exact ⟨H.1,H.2.trans ((mul_le_mul_of_nonneg_right (hQ i) hB).trans_eq (one_mul _))⟩
  intro l hl
  let g := orderedDerivative (l.map axis) (f ∘ Y)
  let v (i : I) (x : Space) := ‖Q i (g x)‖
  let B := E*((3:ℝ)^m*B₁+C*B₀*N)
  have hg : Continuous g := continuousOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ _ (hf.comp hY.1).contDiffOn).continuousOn
  have hPart (i : I) : MemLp (v i) 2 (volume : Measure Space) ∧ lpNorm (v i) 2 volume ≤ B := by
    have H := hComp hP hY hJ hK hKa hJK hN hB₀ hB₁ (Q i ∘ f) ((Q i).contDiff.comp hf)
      (component hB₀.le hLo i) (component hB₁ hHi i) l hl
    have eq : orderedDerivative (l.map axis) ((Q i ∘ f) ∘ Y) = Q i ∘ g :=
      funext fun x => orderedDerivative_map isOpen_univ _ (Q i) (hf.comp hY.1).contDiffOn (mem_univ x)
    rw [eq] at H
    exact ⟨H.1.norm,(lpNorm_norm H.1.1 2).trans_le H.2⟩
  let s : Space → ℝ := ∑ i, v i
  have hs : MemLp s 2 (volume : Measure Space) :=
    memLp_finsetSum' _ (fun i _ => (hPart i).1)
  have hPoint (x : Space) : ‖g x‖ ≤ s x := by
    let u := EuclideanSpace.basisFun I ℝ
    calc
      _ = ‖∑ i, (u.repr (g x) i) • u i‖ := congrArg norm (u.sum_repr (g x)).symm
      _ ≤ ∑ i, ‖(u.repr (g x) i) • u i‖ := norm_sum_le _ _
      _ = s x := by simp only [s,v,Q,u,Finset.sum_apply,norm_smul,
        OrthonormalBasis.norm_eq_one,mul_one,EuclideanSpace.basisFun_repr] <;> rfl
  refine ⟨hs.mono hg.aestronglyMeasurable (Eventually.of_forall fun x =>
    (hPoint x).trans (le_abs_self _)), (lpNorm_mono_real hs hPoint).trans ?_⟩
  calc
    _ ≤ ∑ i : I, lpNorm (v i) 2 volume := lpNorm_sum_le (fun i _ => (hPart i).1) (by norm_num)
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => (hPart i).2
    _ = 9*B := by norm_num [I,nsmul_eq_mul]

end ChaplyginBlowup.Acoustic
