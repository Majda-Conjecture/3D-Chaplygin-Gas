import ChaplyginBlowup.PiolaFiniteSourceSlabCoefficientsC1

/-! Construct the two Sobolev multipliers on the actual particle flow.
The bounds on the high coefficient depend linearly on the common high
Sobolev norm of the flow differential and the pulled-back velocity
Jacobian. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 23500000 in
theorem exists_finite_piolaSourceMatrices_data_of_spatialSlices (b a : ℕ) (hb : 4 ≤ b)
    (θ : ℕ → ℝ := fun j => ((j:ℝ)+1)^4) (hθ : ∀ j, 0 ≤ θ j := by intro j; positivity) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    let I := Icc (0:ℝ) T
    let S : Set SpaceTime := slabInterior T
    ∀ (X v : SpaceTime → Space),
    let F := velocityJacobian X
    let J := velocityJacobian v ∘ flowLift X
    (∀ t : I, ContDiff ℝ ∞ (fun x => F (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => J (t,x))) →
    ∀ {N₀ N₁ Bkg : ℝ}, 0 < N₀ → 0 ≤ N₁ → 0 ≤ Bkg → N₀ ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(θ m))
    N₁ ≤ Z a*Bkg →
    let Bound (t : I) (k : ℕ) (N : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-1)) k N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (J (t,x))) k N
    (∀ t, Bound t (b+2) N₀) → (∀ t, Bound t m N₁) →
    let C (z : SpaceTime) := (F z).adjoint
    let D (z : SpaceTime) := (C z).comp (J z).adjoint
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) C) S) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) D) S) →
    ∃ (A A' B B' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hA : FinitePiolaSpatialCoefficients T m A)
      (hB : FinitePiolaSpatialCoefficients T m B)
      (hAb : ∀ l : List Space, l.length ≤ b → MemLp (A l) ∞ (labelSlabMeasure T))
      (hBb : ∀ l : List Space, l.length ≤ b → MemLp (B l) ∞ (labelSlabMeasure T)),
      EqOn (A []) C S ∧ EqOn (B []) D S ∧
      let L := piolaSlabMultiplierTo b hAb
      let M := piolaSlabMultiplierTo b hBb
      (∀ l : List (Fin 3), l.length ≤ b → ‖L (l.map axis)‖ ≤ P^d ∧ ‖M (l.map axis)‖ ≤ P^d) ∧
      ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 ≤ K₁ ∧ K₀ ≤ P^d ∧ K₁ ≤ Z d*Bkg ∧
      let Estimates (U U' : List Space → SpaceTime → Space →L[ℝ] Space) (t : ℝ) :=
        let f (l : List Space) (x : Space) := spatialOperatorEntries (U' l (t,x))
        (∀ l ≠ [], ∀ x, U' l (t,x) = U l (t,x)) ∧
        (∀ l, ContDiff ℝ ∞ (f l)) ∧ (∀ l u x, fderiv ℝ (f l) x u = f (u::l) x) ∧
        (∀ l : List Space, l.length ≤ m → MemLp (f l) 2 (volume : Measure Space)) ∧
        (∀ l : List (Fin 3), l.length ≤ b → lpNorm (f (l.map axis)) 2 volume ≤ K₀) ∧
        ∀ l : List (Fin 3), l.length ≤ m → lpNorm (f (l.map axis)) 2 volume ≤ K₁
      (∀ᵐ t ∂timeMeasure T, Estimates A A' t) ∧ (∀ᵐ t ∂timeMeasure T, Estimates B B' t) := by
  obtain ⟨K,hK,hMatrix⟩ := exists_piolaSourceMatrix_coordinateL2_bounds
  obtain ⟨Aop,hAop,hMultipliers⟩ := exists_finite_piolaSourceSlabMultiplier_data_of_spatialSlices
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max K Aop) (by norm_num : (1:ℝ) < 2)
  let d := 2*k+b+4+2*a
  refine ⟨d,?_⟩
  intro T P hP m hbm I S X v F J hFs hJs
    N₀ N₁ Bkg hN₀ hN₁ hBkg hN₀P Z hN₁P Bound hRawLow hRawHigh C D hC hD
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hAdj {W : Space → Space →L[ℝ] Space} (hW : ContDiff ℝ ∞ W) :
      ContDiff ℝ ∞ (fun z => (W z).adjoint) := adj.toContinuousLinearEquiv.contDiff.comp hW
  have hCs (t : I) : ContDiff ℝ ∞ (fun x => C (t,x)) := hAdj (hFs t)
  have hDs (t : I) : ContDiff ℝ ∞ (fun x => D (t,x)) := (hCs t).mul (hAdj (hJs t))
  let N := K*(1+(2:ℝ)^(b+2)*N₀)*N₀
  let K₁ := K*(1+(2:ℝ)^m*N₀)*N₁
  have hN : 0 < N := mul_pos (mul_pos hK (by positivity)) hN₀
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hBounds (t : I) {n : ℕ} (hn : b ≤ n) {M : ℝ} (hM : 0 ≤ M) (hRaw : Bound t n M) :
      let S₁ := K*(1+(2:ℝ)^n*N₀)*M
      CoordinateL2Bound (fun x => spatialOperatorEntries (C (t,x)-1)) n S₁ ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (D (t,x))) n S₁ := by
    let atTime (x : Space) : SpaceTime := (t,x)
    have hFt : ContDiff ℝ ∞ (F ∘ atTime) := hFs t
    have hJt : ContDiff ℝ ∞ (J ∘ atTime) := hJs t
    have hLow := hRawLow t
    exact hMatrix (F ∘ atTime) (J ∘ atTime) hFt hJt hb hn hN₀ hM
      (fun l hl => hLow.1 l (by omega)) (fun l hl => hLow.2 l (by omega)) hRaw.1 hRaw.2
  have hLow (t : I) := hBounds t (show b ≤ b+2 by omega) hN₀.le (hRawLow t)
  have hHigh (t : I) := hBounds t hbm hN₁ (hRawHigh t)
  have hOne : ‖(1 : Space →L[ℝ] Space)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simp
  obtain ⟨A,A',hA,hAb,hA₀,hAcap,hAest⟩ := hMultipliers hb hbm hN.le hK₁ C 1 hCs hC hOne
    (fun t => (hLow t).1) (fun t l hl => (hLow t).1 l (by omega)) (fun t => (hHigh t).1)
  obtain ⟨B,B',hB,hBb,hB₀,hBcap,hBest⟩ := hMultipliers hb hbm hN.le hK₁ D 0 hDs hD (by simp)
    (fun t => by simpa only [sub_zero] using (hLow t).2)
    (fun t l hl => by simpa only [sub_zero] using (hLow t).2 l (show l.length ≤ b+2 by omega))
    (fun t => by simpa only [sub_zero] using (hHigh t).2)
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hConst : max K Aop ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hKp : K ≤ P^k := (le_max_left _ _).trans hConst
  have hOpP : Aop ≤ P^k := (le_max_right _ _).trans hConst
  have hSucc {x y : ℝ} (hx : 2 ≤ x) {n : ℕ} (hy : y ≤ x^n) : 1+y ≤ x^(n+1) := calc
    _ ≤ x^n+x^n := add_le_add (one_le_pow₀ (one_le_two.trans hx)) hy
    _ = 2*x^n := by ring
    _ ≤ x*x^n := mul_le_mul_of_nonneg_right hx (pow_nonneg (zero_le_two.trans hx) _)
    _ = _ := (pow_succ' _ _).symm
  let c := k+b+3+2*a
  have hNa : N ≤ P^c := by
    have hA : (2:ℝ)^(b+2)*N₀ ≤ P^(b+2+a) := by
      rw [pow_add P (b+2) a]
      exact mul_le_mul (pow_le_pow_left₀ zero_le_two hP _) hN₀P hN₀.le (by positivity)
    calc
      _ ≤ (P^k*P^(b+2+a+1))*P^a := mul_le_mul
        (mul_le_mul hKp (hSucc hP hA) (by positivity) (by positivity)) hN₀P hN₀.le (by positivity)
      _ = P^(k+(b+2+a+1)+a) := by rw [pow_add P (k+(b+2+a+1)) a,pow_add P k (b+2+a+1)]
      _ = P^c := congrArg (fun n : ℕ => P^n) (by dsimp only [c]; omega)
  have hOp : 1+Aop*N ≤ P^d := by
    have h := mul_le_mul hOpP hNa hN.le (by positivity : 0 ≤ P^k)
    rw [← pow_add] at h
    have he : k+c+1 = d := by dsimp only [c,d]; omega
    rw [← he]
    exact hSucc hP h
  have hNp : N ≤ P^d := hNa.trans (pow_le_pow_right₀ hP₁ (by dsimp only [c,d]; omega))
  have hθm := hθ m
  let z := P^(m+1)*Real.exp (θ m)
  have hZ (i : ℕ) : z^i = Z i := by
    dsimp only [z,Z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (m+1) i]
  have hPz : P ≤ z := calc
    _ ≤ P^(m+1) := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hθm)
  have hZ₂ := hP.trans hPz
  have hZ₁ := one_le_two.trans hZ₂
  have hZ₀ := zero_le_one.trans hZ₁
  have hPow (k : ℕ) : P^k ≤ z^k := pow_le_pow_left₀ hP₀ hPz k
  have hTwo : (2:ℝ)^m ≤ z := calc
    _ ≤ P^m := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ P^(m+1) := pow_le_pow_right₀ hP₁ (Nat.le_succ _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hθm)
  have hK₁p : K₁ ≤ Z d*Bkg := by
    have hCap : (2:ℝ)^m*N₀ ≤ z^(a+1) := by
      rw [pow_succ']
      exact mul_le_mul hTwo (hN₀P.trans (hPow a)) hN₀.le hZ₀
    rw [← hZ d]
    calc
      _ ≤ (z^k*z^(a+1+1))*(z^a*Bkg) := mul_le_mul
        (mul_le_mul (hKp.trans (hPow k)) (hSucc hZ₂ hCap) (by positivity) (by positivity))
        (hN₁P.trans_eq (congrArg (fun s : ℝ => s*Bkg) (hZ a).symm)) hN₁ (by positivity)
      _ = z^(k+(a+1+1)+a)*Bkg := by
        rw [pow_add z (k+(a+1+1)) a,pow_add z k (a+1+1)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ₁ (by dsimp only [d]; omega)) hBkg
  exact ⟨A,A',B,B',hA,hB,hAb,hBb,hA₀,hB₀,
    fun l hl => ⟨(hAcap l hl).trans hOp,(hBcap l hl).trans hOp⟩, N,K₁,hN,hK₁,hNp,hK₁p,hAest,hBest⟩

end ChaplyginBlowup.Acoustic
