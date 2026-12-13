import ChaplyginBlowup.SlabFinitePullbackSpatialJetsC1
import ChaplyginBlowup.WeakFlowCompositionTime
import ChaplyginBlowup.CompleteFlowOrderCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pull back a physical Jacobi source along the actual particle map.
The two orders use the same transformed source, and the high flow norm
appears with the fixed Sobolev norm of the source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap Finset
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 23000000 in
theorem exists_finite_piolaSource_pullbackSobolev_of_weakJets (b a : ℕ) (hb : 3 ≤ b)
    (θ : ℕ → ℝ) (hθ₀ : ∀ j, 0 ≤ θ j)
    (hθ : ∀ j, b ≤ j → ((j:ℝ)+1)^3*max 1 (Real.log ((j:ℝ)+2)) ≤ θ j) :
    ∃ d₀ d₁ : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X : ℝ → Space ≃ₜ Space),
    ∀ {d J K H₀ H₁ L : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (d⁻¹) ≤ P^a → H₀ ≤ P^a →
    ∀ {B : ℝ}, 0 ≤ B → H₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*(θ m))*B →
    let Geom (n : ℕ) (H : ℝ) := ∀ᵐ t ∂timeMeasure T, let W (x : Space) := X t x-x
      ContDiff ℝ ∞ (X t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (X t : Space → Space) x).det) ∧
      (volume : Measure Space).map (X t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (X t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (X t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H
    Geom b H₀ → Geom m H₁ →
    (∀ U : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m U →
      ∃ V : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧
        ∀ᵐ t ∂timeMeasure T, ((slabSpatialSlices T).symm (V []) t : Space → Space) =ᵐ[volume]
          ((slabSpatialSlices T).symm (U []) t : Space → Space) ∘ (X t)) →
    ∀ (U : List Space → spaceFirstL2 T) (G : SpaceTime → Space),
    HasSpatialWeakDerivativesTo m U →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U []) t x = G (t,x)) →
    ∃ V : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (V []) t x = G (t,X t x)) ∧
      labelTimeSobolevNorm V b ≤ P^d₀*labelTimeSobolevNorm U b ∧
      labelTimeSobolevNorm V m ≤ P^(d₁*(m+1))*Real.exp ((d₁:ℝ)*(θ m))*
        (labelTimeSobolevNorm U m+B*labelTimeSobolevNorm U b) := by
  obtain ⟨c,hc,hTame⟩ := exists_tame_flowComposition_timeSobolev_bound
  let dim := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
  obtain ⟨k,hk⟩ := exists_nat_ge (8+Real.log dim)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  let e := 6*a+3+k+l+a+2
  let d₁ := 8*e
  let dLow := 9*e
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt
    (Real.exp ((dLow:ℝ)*(θ b))) (by norm_num : (1:ℝ) < 2)
  refine ⟨dLow*(b+1)+r,d₁,?_⟩
  intro T P hP m hbm X d J K H₀ H₁ L hd hJ hK hH₀ hH₁ hL hJK hKP hSqrt hH₀P
    B hB hH₁P Geom hGeom₀ hGeom₁ hPull U G hU hURep
  obtain ⟨V,hV,hComp⟩ := hPull U hU
  let S := slabSpatialSlices T
  let Ut (j : List Space) := S.symm (U j)
  let Vt (j : List Space) := S.symm (V j)
  have hVRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Vt [] t x = G (t,X t x) := by
    filter_upwards [hComp,hURep,hGeom₁] with t ht hu hg
    have hMap : Measure.QuasiMeasurePreserving (X t : Space → Space) volume volume := by
      refine ⟨(X t).continuous.measurable,?_⟩
      exact Measure.absolutelyContinuous_of_le_smul hg.2.2.1
    exact ht.trans (hMap.ae_eq_comp hu)
  have hTimeJets (W : List Space → spaceFirstL2 T) (hW : HasSpatialWeakDerivativesTo m W) :
      HasTimeL2SpatialWeakDerivativesTo m (fun j => S.symm (W j)) := by
    intro j v hj
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [S,LinearIsometryEquiv.apply_symm_apply] using hW j v hj
  have hUt : HasTimeL2SpatialWeakDerivativesTo m Ut := hTimeJets U hU
  have hVt : HasTimeL2SpatialWeakDerivativesTo m Vt := hTimeJets V hV
  let N (j : ℕ) := labelTimeSobolevNorm U j
  let D (j : ℕ) := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^(j-1))*max 1 ‖spatialOperatorEntries‖
  let F (j : ℕ) := (((univ : Finset (OrderedFinpartition j)).filter (fun p => 2 ≤ p.length)).card:ℝ)*
      (J^(1/2:ℝ)*(D j)^(j+1)*(2*((j-1:ℕ):ℝ))^(((j-1:ℕ):ℝ)^2/2)*K^j)
  let z (j : ℕ) := P^(j+1)*Real.exp ((θ j))
  let E (j : ℕ) := (z j)^e
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hF₀ (j : ℕ) : 0 ≤ F j := by dsimp only [F,D]; positivity
  have hN (j : ℕ) : 0 ≤ N j := labelTimeSobolevNorm_nonneg _ _
  have hzP (j : ℕ) : P^(j+1) ≤ z j :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (hθ₀ j))
  have hPz (j : ℕ) : P ≤ z j :=
    (by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ j+1 by omega) :
      P ≤ P^(j+1)).trans (hzP j)
  have hz₂ (j : ℕ) : 2 ≤ z j := hP.trans (hPz j)
  have hz₁ (j : ℕ) := one_le_two.trans (hz₂ j)
  have hPow (j n : ℕ) :
      (z j)^n = P^(n*(j+1))*Real.exp ((n:ℝ)*(θ j)) := by
    dsimp only [z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (j+1) n]
  have hLift (j : ℕ) {n : ℕ} (hn : n ≤ e) : (z j)^n ≤ E j := pow_le_pow_right₀ (hz₁ j) hn
  have hE₄ (j : ℕ) : 4 ≤ E j := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ (z j)^2 := pow_le_pow_left₀ zero_le_two (hz₂ j) _
    _ ≤ _ := hLift j (by dsimp only [e]; omega)
  have hE₁ (j : ℕ) : 1 ≤ E j := (by norm_num : (1:ℝ) ≤ 4).trans (hE₄ j)
  have hE₀ (j : ℕ) : 0 ≤ E j := zero_le_one.trans (hE₁ j)
  have hPa (j : ℕ) : P^a ≤ E j :=
    (pow_le_pow_left₀ hP₀ (hPz j) _).trans (hLift j (by dsimp only [e]; omega))
  have hcE (j : ℕ) : c ≤ E j :=
    hl.le.trans ((pow_le_pow_left₀ zero_le_two (hz₂ j) _).trans
      (hLift j (by dsimp only [e]; omega)))
  have hThree (j n : ℕ) (hn : n ≤ j+1) : (3:ℝ)^n ≤ E j := calc
    _ ≤ (P^2)^n := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP _)) _
    _ ≤ (P^2)^(j+1) := pow_le_pow_right₀ (one_le_pow₀ hP₁) hn
    _ = (P^(j+1))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (j+1)]
    _ ≤ (z j)^2 := pow_le_pow_left₀ (by positivity) (hzP j) _
    _ ≤ _ := hLift j (by dsimp only [e]; omega)
  have hPart (j : ℕ) (hbj : b ≤ j) (hj : 2 ≤ j) : F j ≤ E j := by
    have hCost := completeFlow_composition_factor_cubicLog hP hK (zero_le_one.trans hJ) hJK hj hKP
    have hDim : D j = dim*(3:ℝ)^(j-1) := by dsimp only [D,dim]; ring
    dsimp only [F]
    rw [hDim]
    apply hCost.trans
    dsimp only [E]
    rw [hPow]
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _
      (show 6*a+3 ≤ e by dsimp only [e]; omega)))
      (Real.exp_le_exp.mpr (mul_le_mul
        (hk.trans (by exact_mod_cast (show k ≤ e by dsimp only [e]; omega))) (hθ j hbj)
        (mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (by positivity)
  have hEstimate (j : ℕ) (hbj : b ≤ j) (hjm : j ≤ m) {H B' : ℝ}
      (hH : 0 < H) (hB' : 0 ≤ B') (hHE : H ≤ E j*B') (hGeom : Geom j H) :
      labelTimeSobolevNorm V j ≤ E j^8*(N j+B'*N b) := by
    have hUj : HasTimeL2SpatialWeakDerivativesTo j Ut := fun i x hi => hUt i x (hi.trans_le hjm)
    have hVj : HasTimeL2SpatialWeakDerivativesTo j Vt := fun i x hi => hVt i x (hi.trans_le hjm)
    have hRaw : labelTimeSobolevNorm V j ≤
        (2:ℝ)^j*(Real.sqrt (d⁻¹)*N j+
          2*(c*(1+F j)*H*((3:ℝ)^(b+1)*N b)+F j*(3:ℝ)^j*((3:ℝ)^(j+1)*N j))) := by
      simpa only [Ut,Vt,S,N,F,D,LinearIsometryEquiv.apply_symm_apply] using
        hTame hb hbj X hd hJ hK hH hL hGeom Ut Vt hUj hVj hComp
    let A := E j
    let W := N j+B'*N b
    have hA₀ : 0 ≤ A := hE₀ j
    have hA₁ : 1 ≤ A := hE₁ j
    have hA₄ : 4 ≤ A := hE₄ j
    have hW : 0 ≤ W := add_nonneg (hN j) (mul_nonneg hB' (hN b))
    have hWN : N j ≤ W := le_add_of_nonneg_right (mul_nonneg hB' (hN b))
    have hWB : B'*N b ≤ W := le_add_of_nonneg_left (hN j)
    have hF : F j ≤ A := hPart j hbj (by omega)
    have hPlus : 1+F j ≤ A^2 := calc
      _ ≤ 1+A := add_le_add le_rfl hF
      _ ≤ A*A := by nlinarith only [hA₄, sq_nonneg (A-2)]
      _ = _ := by ring
    have hFirst : Real.sqrt (d⁻¹)*N j ≤ A^5*W := by
      have h := mul_le_mul (hSqrt.trans (hPa j)) hWN (hN j) hA₀
      exact h.trans (mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using pow_le_pow_right₀ hA₁ (show 1 ≤ 5 by omega)) hW)
    have hMiddle : c*(1+F j)*H*((3:ℝ)^(b+1)*N b) ≤ A^5*W := calc
      _ ≤ A*A^2*(A*B')*(A*N b) := mul_le_mul
        (mul_le_mul (mul_le_mul (hcE j) hPlus (by linarith only [hF₀ j]) (by positivity))
          hHE hH.le (by positivity))
        (mul_le_mul_of_nonneg_right (hThree j (b+1) (Nat.succ_le_succ hbj)) (hN b))
        (mul_nonneg (by positivity) (hN b))
        (mul_nonneg (mul_nonneg hA₀ (pow_nonneg hA₀ _)) (mul_nonneg hA₀ hB'))
      _ = A^5*(B'*N b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWB (by positivity)
    have hLast : F j*(3:ℝ)^j*((3:ℝ)^(j+1)*N j) ≤ A^5*W := calc
      _ ≤ A*A*(A*N j) := mul_le_mul (mul_le_mul hF (hThree j j (Nat.le_succ _))
        (by positivity) hA₀) (mul_le_mul_of_nonneg_right (hThree j (j+1) le_rfl) (hN j))
        (mul_nonneg (by positivity) (hN j)) (mul_nonneg hA₀ hA₀)
      _ = A^3*N j := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hA₁ (by omega)) hWN (hN j) (by positivity)
    have hFive : 5 ≤ A^2 := calc
      _ ≤ (4:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hE₄ j) _
    have hTwo : (2:ℝ)^j ≤ A :=
      (pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 3) _).trans
        (hThree j j (Nat.le_succ _))
    calc
      _ ≤ (2:ℝ)^j*(5*(A^5*W)) := hRaw.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hFirst,hMiddle,hLast]) (by positivity))
      _ ≤ A*(A^2*(A^5*W)) := mul_le_mul hTwo
        (mul_le_mul_of_nonneg_right hFive (by positivity)) (by positivity) hA₀
      _ = _ := by ring
  refine ⟨V,hV,hVRep,?_,?_⟩
  · have hLo := hEstimate b le_rfl hbm hH₀ zero_le_one
      (by simpa only [mul_one] using hH₀P.trans (hPa b)) hGeom₀
    have hTwice : 2 ≤ E b := (by norm_num : (2:ℝ) ≤ 4).trans (hE₄ b)
    have hExp : Real.exp ((dLow:ℝ)*(θ b)) ≤ P^r :=
      hr.le.trans (pow_le_pow_left₀ zero_le_two hP _)
    calc
      _ ≤ E b^8*(N b+1*N b) := hLo
      _ = E b^8*(2*N b) := by ring
      _ ≤ E b^8*(E b*N b) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hTwice (hN b)) (by positivity)
      _ = (E b)^9*N b := by
        rw [show (9:ℕ) = 8+1 by norm_num,pow_succ]
        ring
      _ = (z b)^dLow*N b := by
        dsimp only [E,dLow]
        rw [← pow_mul,Nat.mul_comm e 9]
      _ ≤ _ := by
        rw [hPow,pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (hN b)
  · have hH : H₁ ≤ E m*B := by
      rw [← hPow] at hH₁P
      exact hH₁P.trans (mul_le_mul_of_nonneg_right (hLift m (by dsimp only [e]; omega)) hB)
    have h := hEstimate m hbm le_rfl hH₁ hB hH hGeom₁
    change labelTimeSobolevNorm V m ≤ ((z m)^e)^8*(N m+B*N b) at h
    rw [← pow_mul,Nat.mul_comm e 8,hPow] at h
    exact h

set_option maxHeartbeats 23000000 in
theorem exists_finite_piolaSource_pullbackSobolev_of_C1 (b a : ℕ) (hb : 3 ≤ b)
    (θ : ℕ → ℝ) (hθ₀ : ∀ j, 0 ≤ θ j)
    (hθ : ∀ j, b ≤ j → ((j:ℝ)+1)^3*max 1 (Real.log ((j:ℝ)+2)) ≤ θ j) :
    ∃ d₀ d₁ : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X : ℝ → Space ≃ₜ Space),
    (∀ z ∈ (slabInterior T : Set SpaceTime), DifferentiableAt ℝ (fun z : SpaceTime => X z.1 z.2) z) →
    Measurable (fun z : SpaceTime => X z.1 z.2) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (X t : Space → Space)) →
    ∀ {d J K H₀ H₁ L : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (d⁻¹) ≤ P^a → H₀ ≤ P^a →
    ∀ {B : ℝ}, 0 ≤ B → H₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*(θ m))*B →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ (Piola.jacobian (X t : Space → Space) x).det) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det) →
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian (fun w : SpaceTime => X w.1 w.2) z) e i) • ContinuousLinearMap.id ℝ Space
    let C (e : Space) (i : Fin 3) (l : List Space) :=
      orderedDerivative (l.map fun v => ((0,v) : SpaceTime)) (A e i)
    (∀ e i l, ContDiffOn ℝ 1 (C e i l) (slabInterior T)) →
    (∀ e i (l : List Space), l.length ≤ m-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖C e i l z‖ ≤ M) →
    (∀ e i (l : List Space), l.length < m-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖(fderiv ℝ (C e i l) z).comp (inr ℝ ℝ Space)‖ ≤ M) →
    let Geom (n : ℕ) (H : ℝ) := ∀ᵐ t ∂timeMeasure T, let W (x : Space) := X t x-x
      ContDiff ℝ ∞ (X t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (X t : Space → Space) x).det) ∧
      (volume : Measure Space).map (X t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (X t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (X t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H
    Geom b H₀ → Geom m H₁ →
    ∀ (U : List Space → spaceFirstL2 T) (G : SpaceTime → Space),
    HasSpatialWeakDerivativesTo m U →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U []) t x = G (t,x)) →
    ∃ V : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (V []) t x = G (t,X t x)) ∧
      labelTimeSobolevNorm V b ≤ P^d₀*labelTimeSobolevNorm U b ∧
      labelTimeSobolevNorm V m ≤ P^(d₁*(m+1))*Real.exp ((d₁:ℝ)*(θ m))*
        (labelTimeSobolevNorm U m+B*labelTimeSobolevNorm U b) := by
  obtain ⟨d₀,d₁,hBound⟩ := exists_finite_piolaSource_pullbackSobolev_of_weakJets b a hb θ hθ₀ hθ
  refine ⟨d₀,d₁,?_⟩
  intro T P hP m hbm X hX hXm hXs d J K H₀ H₁ L hd hJ hK hH₀ hH₁ hL hJK hKP hSqrt hH₀P
    B hB hH₁P hDet hInv A C hWord hCap hSlope Geom hGeom₀ hGeom₁
  obtain ⟨Q,_,hQ,hJets⟩ :=
    exists_finite_slabPullback_spatialJets_of_C1 m X hX hXm hXs hd hDet hInv hWord hCap hSlope
  apply hBound hP hbm X hd hJ hK hH₀ hH₁ hL hJK hKP hSqrt hH₀P hB hH₁P hGeom₀ hGeom₁
  intro U hU
  obtain ⟨V,hVBase,hV⟩ := hJets U hU
  refine ⟨V,hV,?_⟩
  rw [hVBase,(slabSpatialSlices T).symm_apply_apply]
  exact hQ ((slabSpatialSlices T).symm (U []))


theorem exists_finite_piolaSource_pullbackSobolev_cubicLog_of_C1 (b a : ℕ) (hb : 3 ≤ b) :
    ∃ d₀ d₁ : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X : ℝ → Space ≃ₜ Space),
    (∀ z ∈ (slabInterior T : Set SpaceTime), DifferentiableAt ℝ (fun z : SpaceTime => X z.1 z.2) z) →
    Measurable (fun z : SpaceTime => X z.1 z.2) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (X t : Space → Space)) →
    ∀ {d J K H₀ H₁ L : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (d⁻¹) ≤ P^a → H₀ ≤ P^a →
    ∀ {B : ℝ}, 0 ≤ B → H₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*B →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ (Piola.jacobian (X t : Space → Space) x).det) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det) →
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian (fun w : SpaceTime => X w.1 w.2) z) e i) • ContinuousLinearMap.id ℝ Space
    let C (e : Space) (i : Fin 3) (l : List Space) :=
      orderedDerivative (l.map fun v => ((0,v) : SpaceTime)) (A e i)
    (∀ e i l, ContDiffOn ℝ 1 (C e i l) (slabInterior T)) →
    (∀ e i (l : List Space), l.length ≤ m-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖C e i l z‖ ≤ M) →
    (∀ e i (l : List Space), l.length < m-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖(fderiv ℝ (C e i l) z).comp (inr ℝ ℝ Space)‖ ≤ M) →
    let Geom (n : ℕ) (H : ℝ) := ∀ᵐ t ∂timeMeasure T, let W (x : Space) := X t x-x
      ContDiff ℝ ∞ (X t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (X t : Space → Space) x).det) ∧
      (volume : Measure Space).map (X t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (X t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (X t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H
    Geom b H₀ → Geom m H₁ →
    ∀ (U : List Space → spaceFirstL2 T) (G : SpaceTime → Space),
    HasSpatialWeakDerivativesTo m U →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U []) t x = G (t,x)) →
    ∃ V : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (V []) t x = G (t,X t x)) ∧
      labelTimeSobolevNorm V b ≤ P^d₀*labelTimeSobolevNorm U b ∧
      labelTimeSobolevNorm V m ≤ P^(d₁*(m+1))*Real.exp ((d₁:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*
        (labelTimeSobolevNorm U m+B*labelTimeSobolevNorm U b) := by
  apply exists_finite_piolaSource_pullbackSobolev_of_C1 b a hb
    (fun j => ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2))
    (fun j => mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j])))
  intro j hj
  have h₃ : (3:ℝ) ≤ (j:ℝ)+2 := by
    have h : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    linarith only [h]
  have hlog : 1 ≤ Real.log ((j:ℝ)+2) := (Real.le_log_iff_exp_le (by linarith only [h₃])).mpr
    (Real.exp_one_lt_three.le.trans h₃)
  rw [max_eq_right hlog]


end ChaplyginBlowup.Acoustic
