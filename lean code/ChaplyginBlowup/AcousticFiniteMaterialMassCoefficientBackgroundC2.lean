import ChaplyginBlowup.MeasurableTimeSpatialWords
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.AcousticMaterialMassCoefficientBounds
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.PhysicalMassProjection
import ChaplyginBlowup.PiolaSpaceSliceDerivative
import ChaplyginBlowup.AcousticOrderedEquations
import ChaplyginBlowup.AcousticCommutatorPotentials

/-! Use the physical background norm for the scalar remainder, with
order n+1 in that norm when the remainder uses n derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem materialMassCoefficient_factor_le {X V V₀ U J W C L N : ℝ}
    (hX : 5 ≤ X) (hV : V ∈ Icc 0 X) (hV₀ : V₀ ∈ Icc 0 X) (hU : U ∈ Icc 0 X)
    (hJ : J ∈ Icc 0 X) (hW : W ∈ Icc 0 X) (hC : C ∈ Icc 0 X) (hL : L ∈ Icc 0 X)
    (hN : N ∈ Icc 0 X) :
    V+(1+U*J*W)+(1+U*C*L*(V+V₀)*N) ≤ X^7 := by
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 5).trans hX
  have hX₀ : 0 ≤ X := zero_le_one.trans hX₁
  have hX₂ : 2 ≤ X := (by norm_num : (2:ℝ) ≤ 5).trans hX
  have hSum : V+V₀ ≤ X^2 := calc
    _ ≤ X+X := add_le_add hV.2 hV₀.2
    _ = 2*X := (two_mul _).symm
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hX₂ hX₀
  have hPair : U*J*W ≤ X^3 := calc
    _ ≤ X*X*X := mul_le_mul (mul_le_mul hU.2 hJ.2 hJ.1 hX₀) hW.2 hW.1 (by positivity)
    _ = _ := by ring
  have hMain : U*C*L*(V+V₀)*N ≤ X^6 := calc
    _ ≤ X*X*X*X^2*X := mul_le_mul (mul_le_mul
      (mul_le_mul (mul_le_mul hU.2 hC.2 hC.1 hX₀) hL.2 hL.1 (by positivity))
      hSum (add_nonneg hV.1 hV₀.1) (by positivity)) hN.2 hN.1 (by positivity)
    _ = _ := by ring
  have hOne : 1 ≤ X^6 := one_le_pow₀ hX₁
  have hVa : V ≤ X^6 := hV.2.trans (le_self_pow₀ hX₁ (by decide : (6:ℕ) ≠ 0))
  have hPa : U*J*W ≤ X^6 := hPair.trans (pow_le_pow_right₀ hX₁ (by decide))
  calc
    _ ≤ X^6+(X^6+X^6)+(X^6+X^6) := add_le_add (add_le_add hVa (add_le_add hOne hPa)) (add_le_add hOne hMain)
    _ = 5*X^6 := by ring
    _ ≤ X*X^6 := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 24000000 in
theorem exists_finiteMaterialMassCoefficient_jets_of_backgroundC2 (b a₀ : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ d₀ d₁ : ℕ, ∀ {T P a R : ℝ}, 0 < T → 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, b ≤ n → ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let J := Ioo (0:ℝ) T
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ 2 c (J ×ˢ (univ : Set Space)) →
    ContinuousOn v (J ×ˢ (univ : Set Space)) →
    ContinuousOn γ (J ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let H (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ B
    (3:ℝ)^(b+2)*H (b+1) ≤ P^a₀ →
    let g := conjugatingLogGradient a R
    let A (i : Fin 3 ⊕ Bool) (t : ℝ) (x : Space) : ℂ :=
      match i with
      | .inl j => (-((c (t,x))⁻¹)*spatialGradient c (t,x) j : ℝ)
      | .inr false => ((c (t,x))⁻¹-1 : ℝ)
      | .inr true => (⟪v (t,x),g x⟫_ℝ+γ (t,x) : ℝ)
    let W (i : Fin 3) (x : Space) : ℂ := (-g x i : ℝ)
    let growth := P^(d₁*(n+2))*Real.exp ((d₁:ℝ)*((n:ℝ)+2)^orderPower)
    let high := growth*H (n+1)
    (∀ i t, t ∈ J → ContDiff ℝ ∞ (A i t)) ∧
    (∀ i t, t ∈ J → MemLp (A i t) ⊤ (volume : Measure Space)) ∧
    (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) ∧
    ∃ (s : (Fin 3 ⊕ Bool) → List Space → ℝ) (weightCap : List Space → ℝ)
      (E : (Fin 3 ⊕ Bool) → ℝ → List Space → Sobolev.SpatialL2),
      (∀ i l, 0 ≤ s i l) ∧
      (∀ i t l x, t ∈ J → l.length ≤ n-2 → ‖orderedDerivative l (A i t) x‖ ≤ s i l) ∧
      (∀ i l, l.length ≤ n-2 → MemLp (fun z : SpaceTime => orderedDerivative l (A i z.1) z.2)
        ⊤ ((timeMeasure T).prod (volume : Measure Space))) ∧
      (∀ i, ContDiff ℝ ∞ (W i) ∧ MemLp (W i) ⊤ (volume : Measure Space)) ∧
      (∀ i l x, ‖orderedDerivative l (W i) x‖ ≤ weightCap l) ∧
      (∀ (l : List (Fin 3)), l.length ≤ n → weightCap (l.map axis) ≤ growth) ∧
      ∀ i, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n → (E i t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i t)) ∧
        HasSpatialWeakDerivativesTo n (E i t) ∧
        (∀ k ≤ b, spatialWordMaximum (E i t) k ≤ P^d₀) ∧
        ∀ k ≤ n, spatialWordMaximum (E i t) k ≤ high := by
  obtain ⟨C,hC,hCoefficients⟩ := exists_materialMassCoefficient_wordLp_bounds
  let cost := 5+C+‖innerSL ℝ (E := Space)‖+‖ContinuousLinearMap.mul ℝ ℝ‖
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt cost (by norm_num : (1:ℝ) < 2)
  let e := l+a₀+8
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (Real.exp (((e*7:ℕ):ℝ)*((b:ℝ)+2)^orderPower))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨(e*7)*(b+2)+w+a₀,e*8,?_⟩
  intro T P a R hT hP hR ha n hbn c γ v I J hRange hcJoint hvJoint hγJoint hc hv hγ G Γ B hG hΓ hG₀ hΓ₀ H hBase g A
    fixedWeight growth high
  classical
  let N₀ := (3:ℝ)^(b+2)*H (b+1)
  let N (k : ℕ) := (3:ℝ)^(k+2)*H (k+1)
  have hBackground (k : ℕ) (hk : k ≤ n+1) := pressureBackground_derivative_norms_of_SobolevTrace k G Γ B
    (fun t l e hl => hG t l e (hl.trans_le (by omega)))
    (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀ hv hc hγ
  have hHone (k : ℕ) : 1 ≤ H k := by
    dsimp only [H,weightedInverseBackgroundSobolevNorm]
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hN₀ : 0 < N₀ := mul_pos (by positivity) (zero_lt_one.trans_le (hHone (b+1)))
  have hN (k : ℕ) : 0 < N k := mul_pos (by positivity) (zero_lt_one.trans_le (hHone (k+1)))
  have hAt (k : ℕ) (hbk : b ≤ k) (hkn : k ≤ n) (t : J) := by
    let t₀ : I := ⟨t,Ioo_subset_Icc_self t.property⟩
    have hD (x : Space) : DifferentiableAt ℝ c ((t:ℝ),x) :=
      (hcJoint.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨t.property,mem_univ x⟩)).differentiableAt
        (by simp)
    obtain ⟨hv₀,hc₀,hγ₀⟩ := (hBackground (b+1) (by omega)).2 t₀
    obtain ⟨hv₁,hc₁,hγ₁⟩ := (hBackground (k+1) (by omega)).2 t₀
    have hSmall (k : ℕ) : (3:ℝ)^(k+1)*H (k+1) ≤ (3:ℝ)^(k+2)*H (k+1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
        (zero_le_one.trans (hHone (k+1)))
    exact hCoefficients (a := a) hP (zero_lt_one.trans_le hR) hb hbk (t:ℝ) c γ v hD (hRange t₀)
      (hc t₀) (hv t₀) (hγ t₀) hN₀ (hN k) (fun j hj => (hc₁ j hj).1)
      (fun j hj => (hc₀ j hj).2.trans (hSmall b)) (fun j hj => (hc₁ j hj).2.trans (hSmall k))
      (fun j hj => ⟨(hv₀ j (by omega)).1,(hv₀ j (by omega)).2,(hγ₀ j (by omega)).1,
        (hγ₀ j (by omega)).2.trans (hSmall b)⟩)
      (fun j hj => ⟨(hv₁ j (by omega)).1,(hv₁ j (by omega)).2,(hγ₁ j (by omega)).1,
        (hγ₁ j (by omega)).2.trans (hSmall k)⟩)
  let z (k : ℕ) := P^(k+2)*Real.exp (((k:ℝ)+2)^orderPower)
  let X (k : ℕ) := z k^e
  let V (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)
  let W (k : ℕ) := |a| *(max 1 (R⁻¹))^(k+1)*(2:ℝ)^((k+1)^2)
  let K (k : ℕ) := V k+(1+(2:ℝ)^k*‖innerSL ℝ (E := Space)‖*W k)+
    (1+(2:ℝ)^k*C*‖ContinuousLinearMap.mul ℝ ℝ‖*(V k+V b)*N₀)
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hzLarge (k : ℕ) : P^(k+2) ≤ z k :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hzP (k : ℕ) : P ≤ z k :=
    (by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ k+2 by omega) : P ≤ P^(k+2)).trans
      (hzLarge k)
  have hz₁ (k : ℕ) : 1 ≤ z k := hP₁.trans (hzP k)
  have hX₀ (k : ℕ) : 0 ≤ X k := pow_nonneg (zero_le_one.trans (hz₁ k)) _
  have hCap (k : ℕ) {i : ℕ} (hi : i ≤ e) : P^i ≤ X k :=
    (pow_le_pow_left₀ hP₀ (hzP k) i).trans (pow_le_pow_right₀ (hz₁ k) hi)
  have hPower (k i : ℕ) : z k^i = P^(i*(k+2))*Real.exp ((i:ℝ)*((k:ℝ)+2)^orderPower) := by
    dsimp only [z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (k+2) i]
  have hExc (k : ℕ) : cost ≤ X k :=
    hl.le.trans ((pow_le_pow_left₀ zero_le_two hP l).trans (hCap k (by dsimp only [e]; omega)))
  have hIcap (k : ℕ) {x : ℝ} (hx : x ≤ cost) : x ≤ X k := hx.trans (hExc k)
  have hInner₀ := norm_nonneg (innerSL ℝ (E := Space))
  have hMul₀ := norm_nonneg (ContinuousLinearMap.mul ℝ ℝ)
  have h₈ : 8 ≤ e := by dsimp only [e]; omega
  have hPExp (k : ℕ) : P^(e*(k+2)) ≤ X k := by
    dsimp only [X]
    rw [hPower]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hTwo (k : ℕ) : (2:ℝ)^k ≤ X k :=
    (pow_le_pow_left₀ zero_le_two hP k).trans ((pow_le_pow_right₀ hP₁ (by
      calc
        k ≤ 1*(k+2) := by omega
        _ ≤ e*(k+2) := Nat.mul_le_mul_right _ (by omega))).trans (hPExp k))
  have hThree (k : ℕ) : (3:ℝ)^(k+2) ≤ X k := calc
    _ ≤ (P^2)^(k+2) := pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ zero_le_two hP 2)) _
    _ = P^(2*(k+2)) := (pow_mul _ _ _).symm
    _ ≤ _ := (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ (by omega))).trans (hPExp k)
  have hV (k j : ℕ) (hj : j ≤ k) : V j ≤ X k := by
    have hLen : (j:ℝ)+1 ≤ (k:ℝ)+2 := by exact_mod_cast (show j+1 ≤ k+2 by omega)
    have hLarge : (1:ℝ) ≤ (k:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hPow : ((j:ℝ)+1)^3 ≤ ((k:ℝ)+2)^orderPower :=
      (pow_le_pow_left₀ (by positivity) hLen 3).trans (pow_le_pow_right₀ hLarge hOrderPower)
    dsimp only [V,X]
    rw [hPower]
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul (by omega) (by omega)))
      (Real.exp_le_exp.mpr (mul_le_mul (by exact_mod_cast h₈) hPow (by positivity) (by positivity)))
      (Real.exp_pos _).le (by positivity)
  have hW (k : ℕ) : W k ≤ X k := by
    have hRi : max 1 R⁻¹ = 1 := max_eq_left (by
      simpa only [inv_one] using inv_anti₀ (by norm_num : (0:ℝ)<1) hR)
    have hTwoE : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have hFirst : (2:ℝ)^((k+1)^2) ≤ Real.exp (((k:ℝ)+1)^2) := by
      refine (pow_le_pow_left₀ zero_le_two hTwoE _).trans_eq ?_
      rw [← Real.exp_nat_mul,mul_one,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    have hLarge : (1:ℝ) ≤ (k:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hPow : ((k:ℝ)+1)^2 ≤ ((k:ℝ)+2)^orderPower :=
      (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)+1 ≤ (k:ℝ)+2) 2).trans
        (pow_le_pow_right₀ hLarge (show 2 ≤ orderPower by omega))
    dsimp only [W,X]
    rw [hRi,one_pow,mul_one,hPower]
    exact mul_le_mul ((ha.trans ((by norm_num : (3:ℝ)/2 ≤ 2).trans hP)).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ e*(k+2) by
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)))))
      (hFirst.trans (Real.exp_le_exp.mpr (hPow.trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ e by omega))))))
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (by positivity)
  have hK (k : ℕ) (hk : b ≤ k) : K k ≤ X k^7 := by
    have hPos : 5 ≤ X k := hIcap k (by dsimp only [cost]; linarith only [hC,hInner₀,hMul₀])
    exact materialMassCoefficient_factor_le (V := V k) (V₀ := V b) (U := (2:ℝ)^k)
      (J := ‖innerSL ℝ (E := Space)‖) (W := W k) (C := C) (L := ‖ContinuousLinearMap.mul ℝ ℝ‖) (N := N₀) hPos
      ⟨by dsimp only [V]; positivity,hV k k le_rfl⟩ ⟨by dsimp only [V]; positivity,hV k b hk⟩
      ⟨by positivity,hTwo k⟩ ⟨hInner₀,hIcap k (by dsimp only [cost]; linarith only [hC,hMul₀])⟩
      ⟨by dsimp only [W]; positivity,hW k⟩ ⟨hC.le,hIcap k (by dsimp only [cost]; linarith only [hInner₀,hMul₀])⟩
      ⟨hMul₀,hIcap k (by dsimp only [cost]; linarith only [hC,hInner₀])⟩
      ⟨hN₀.le,hBase.trans (hCap k (by dsimp only [e]; omega))⟩
  have hK₀ : K b*N₀ ≤ P^((e*7)*(b+2)+w+a₀) := calc
    _ ≤ X b^7*P^a₀ := mul_le_mul (hK b le_rfl) hBase hN₀.le (by positivity)
    _ = P^((e*7)*(b+2))*Real.exp (((e*7:ℕ):ℝ)*((b:ℝ)+2)^orderPower)*P^a₀ := by
      dsimp only [X]
      rw [← pow_mul,hPower]
    _ ≤ P^((e*7)*(b+2))*P^w*P^a₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity)) (by positivity)
    _ = _ := by rw [pow_add,pow_add]
  have hK₁ : K n*N n ≤ high := calc
    _ ≤ X n^7*(X n*H (n+1)) := mul_le_mul (hK n hbn)
      (mul_le_mul_of_nonneg_right (hThree n) (zero_le_one.trans (hHone (n+1))))
      (hN n).le (by positivity)
    _ = high := by
      rw [← mul_assoc,← pow_succ]
      dsimp only [X,high,growth]
      rw [← pow_mul,hPower]
  let toClosed (t : J) : I := ⟨t,Ioo_subset_Icc_self t.property⟩
  let c₀ (t : I) (x : Space) := c (t,x)-1
  let Vₛ (t : I) (x : Space) := v (t,x)
  let Γₛ (t : I) (x : Space) := γ (t,x)
  let F (t : I) (x : Space) := energyPairMap (c₀ t x,Vₛ t x)
  let ρ (t : I) (x : Space) := (c (t,x))⁻¹
  let D (i : Fin 3) : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (axis i)
  let ξ (i : Fin 3) (t : I) := directional (axis i) (c₀ t)
  let neg : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  let Q (i : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℝ :=
    match i with
    | .inl j => neg (ρ t x*ξ j t x)
    | .inr false => ρ t x-1
    | .inr true => ⟪Vₛ t x,g x⟫_ℝ+Γₛ t x
  let Qc (i : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ := (Q i t x:ℂ)
  have hc₀ (t : I) : ContDiff ℝ ∞ (c₀ t) := (hc t).sub contDiff_const
  have hf (t : I) : ContDiff ℝ ∞ (F t) := energyPairMap.contDiff.comp ((hc₀ t).prodMk (hv t))
  have hPpos := zero_lt_two.trans_le hP
  have hρSmooth (t : I) : ContDiff ℝ ∞ (ρ t) := (hc t).inv fun x =>
    ((inv_pos.mpr hPpos).trans_le (hRange t x).1).ne'
  have hξSmooth (i : Fin 3) (t : I) : ContDiff ℝ ∞ (ξ i t) :=
    (D i).contDiff.comp ((hc₀ t).fderiv_right (by simp))
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a (zero_lt_one.trans_le hR)
  have hFtrace (k : ℕ) (hk : k ≤ n-1) : HasContinuousBoundedSpatialDerivativesTo k F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) G F hf hG hG₀
  have hc₀Trace (k : ℕ) (hk : k ≤ n-1) : HasContinuousBoundedSpatialDerivativesTo k c₀ :=
    (hFtrace k hk).map (WithLp.fstL 2 ℝ ℝ Space) hf
  have hcTrace (k : ℕ) (hk : k ≤ n-1) : HasContinuousBoundedSpatialDerivativesTo k (fun t : I => fun x => c (t,x)) := by
    have h := (hc₀Trace k hk).add (HasContinuousBoundedSpatialDerivativesTo.const (T := T) (n := k) (1:ℝ))
      hc₀ (fun _ => contDiff_const)
    simpa only [c₀,sub_add_cancel] using h
  have hVtrace (k : ℕ) (hk : k ≤ n-1) : HasContinuousBoundedSpatialDerivativesTo k Vₛ :=
    (hFtrace k hk).map (WithLp.sndL 2 ℝ ℝ Space) hf
  have hΓtrace (k : ℕ) (hk : k ≤ n-2) : HasContinuousBoundedSpatialDerivativesTo k Γₛ :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) Γ Γₛ hγ hΓ hΓ₀
  have hρTrace (k : ℕ) (hk : k ≤ n-1) : HasContinuousBoundedSpatialDerivativesTo k ρ :=
    (hcTrace k hk).inv (inv_pos.mpr hPpos) hc (fun t x => (hRange t x).1)
  have hξTrace (k : ℕ) (hk : k ≤ n-2) (i : Fin 3) : HasContinuousBoundedSpatialDerivativesTo k (ξ i) :=
    ((hc₀Trace (k+1) (by omega)).fderiv hc₀).map (D i) (fun t => (hc₀ t).fderiv_right (by simp))
  obtain ⟨Bg,hBg,hBgAxis⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a (zero_lt_one.trans_le hR)
  have hgTrace (k : ℕ) : HasContinuousBoundedSpatialDerivativesTo (T := T) k (fun _ => g) :=
    HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg (fun l _ => ⟨Bg l,hBg l⟩)
  have hQsmooth (i : Fin 3 ⊕ Bool) (t : I) : ContDiff ℝ ∞ (Q i t) := by
    cases i with
    | inl j => exact neg.contDiff.comp ((hρSmooth t).mul (hξSmooth j t))
    | inr j =>
      cases j
      · exact (hρSmooth t).sub contDiff_const
      · exact ((hv t).inner ℝ hg).add (hγ t)
  have hQtrace (i : Fin 3 ⊕ Bool) (k : ℕ) (hk : k ≤ n-2) : HasContinuousBoundedSpatialDerivativesTo k (Q i) := by
    cases i with
    | inl j => exact ((hρTrace k (by omega)).bilinear (ContinuousLinearMap.mul ℝ ℝ) (hξTrace k hk j)
        hρSmooth (hξSmooth j)).map neg (fun t => (hρSmooth t).mul (hξSmooth j t))
    | inr j =>
      cases j
      · exact (hρTrace k (by omega)).sub (HasContinuousBoundedSpatialDerivativesTo.const (T := T) (n := k) (1:ℝ))
          hρSmooth (fun _ => contDiff_const)
      · exact ((hVtrace k (by omega)).bilinear (innerSL ℝ (E := Space)) (hgTrace k) hv (fun _ => hg)).add
          (hΓtrace k hk) (fun t => (hv t).inner ℝ hg) hγ
  have hQcTrace (i : Fin 3 ⊕ Bool) : HasContinuousBoundedSpatialDerivativesTo (n-2) (Qc i) :=
    (hQtrace i (n-2) le_rfl).map Complex.ofRealCLM (hQsmooth i)
  have hIdentify (i : Fin 3 ⊕ Bool) (t : J) : A i t = Qc i (toClosed t) := by
    funext x
    cases i with
    | inl j =>
      have hD (x : Space) : DifferentiableAt ℝ c ((t:ℝ),x) :=
        (hcJoint.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨t.property,mem_univ x⟩)).differentiableAt
          (by simp)
      have hXi : ξ j (toClosed t) x = spatialGradient c ((t:ℝ),x) j := by
        change directional (axis j) (fun y => c ((t:ℝ),y)-1) x = _
        rw [directional,fderiv_sub_const,spatialGradient_slice (hD x),← inner_gradient_left,Newtonian.inner_axis]
      change ((-ρ (toClosed t) x*spatialGradient c ((t:ℝ),x) j : ℝ):ℂ) =
        ((neg (ρ (toClosed t) x*ξ j (toClosed t) x) : ℝ):ℂ)
      simp only [hXi,neg,neg_apply,id_apply,neg_mul]
    | inr j => cases j <;> rfl
  have hSmooth (i : Fin 3 ⊕ Bool) (t : J) : ContDiff ℝ ∞ (A i t) := by
    rw [hIdentify i t]
    exact Complex.ofRealCLM.contDiff.comp (hQsmooth i (toClosed t))
  have hCaps (i : Fin 3 ⊕ Bool) (l : List Space) (hl : l.length ≤ n-2) :
      ∃ N : ℝ, 0 ≤ N ∧ ∀ t : I, ∀ x, ‖orderedDerivative l (Qc i t) x‖ ≤ N := by
    obtain ⟨M,hM,hRep⟩ := hQcTrace i l hl
    obtain ⟨N,hN⟩ := (isCompact_range hM.norm).bddAbove
    refine ⟨max 0 N,le_max_left _ _,fun t x => ?_⟩
    rw [← hRep t x]
    exact ((M t).norm_coe_le_norm x).trans ((hN (mem_range_self t)).trans (le_max_right _ _))
  let s (i : Fin 3 ⊕ Bool) (l : List Space) : ℝ := if hl : l.length ≤ n-2 then (hCaps i l hl).choose else 0
  have hS₀ (i : Fin 3 ⊕ Bool) (l : List Space) : 0 ≤ s i l := by
    by_cases hl : l.length ≤ n-2
    · simpa only [s,dif_pos hl] using (hCaps i l hl).choose_spec.1
    · simp only [s,dif_neg hl,le_refl]
  have hSup (i : Fin 3 ⊕ Bool) (t : J) (l : List Space) (x : Space) (hl : l.length ≤ n-2) :
      ‖orderedDerivative l (A i t) x‖ ≤ s i l := by
    rw [hIdentify i t]
    simp only [s,dif_pos hl]
    exact (hCaps i l hl).choose_spec.2 (toClosed t) x
  have hMA (i : Fin 3 ⊕ Bool) (t : J) : MemLp (A i t) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound (hSmooth i t).continuous.aestronglyMeasurable (s i [])
      (Eventually.of_forall (fun x => hSup i t [] x (Nat.zero_le _)))
  let O : Set SpaceTime := J ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hCne (z : SpaceTime) (hz : z ∈ O) : c z ≠ 0 :=
    ((inv_pos.mpr hPpos).trans_le (hRange (toClosed ⟨z.1,hz.1⟩) z.2).1).ne'
  have hGjoint (i : Fin 3 ⊕ Bool) : ContinuousOn (fun z : SpaceTime => A i z.1 z.2) O := by
    cases i with
    | inl j =>
      have hGrad := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp_continuousOn
        (spatialGradient_contDiffOn_one_of_two hO hcJoint).continuousOn
      exact Complex.ofRealCLM.continuous.comp_continuousOn (((hcJoint.continuousOn.inv₀ hCne).neg).mul hGrad)
    | inr j =>
      cases j
      · exact Complex.ofRealCLM.continuous.comp_continuousOn
          ((hcJoint.continuousOn.inv₀ hCne).sub continuousOn_const)
      · exact Complex.ofRealCLM.continuous.comp_continuousOn
          ((hvJoint.inner (hg.continuous.comp continuous_snd).continuousOn).add hγJoint)
  have hInterior : ∀ᵐ z ∂((timeMeasure T).prod (volume : Measure Space)), z ∈ O :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod MeasurableSet.univ)).2
      ((ae_timeInterior T).mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩)
  have hMeas (i : Fin 3 ⊕ Bool) (l : List Space) :
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space)) := by
    exact aestronglyMeasurable_spatialWord_on_timeCylinder (hGjoint i)
      (fun t ht => hSmooth i ⟨t,ht⟩) l
  have hLp (i : Fin 3 ⊕ Bool) (l : List Space) (hl : l.length ≤ n-2) :
      MemLp (fun z : SpaceTime => orderedDerivative l (A i z.1) z.2)
        ⊤ ((timeMeasure T).prod (volume : Measure Space)) :=
    memLp_top_of_bound (hMeas i l) (s i l)
      (hInterior.mono fun z hz => hSup i ⟨z.1,hz.1⟩ l z.2 hl)
  let coord (i : Fin 3) : Space →L[ℝ] ℂ :=
    -(Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ))
  have hWeight (i : Fin 3) : fixedWeight i = coord i ∘ g := by
    funext x
    simp only [fixedWeight,coord,Function.comp_apply,neg_apply,comp_apply,PiLp.proj_apply,
      Complex.ofRealCLM_apply,Complex.ofReal_neg]
  have hCoord (i : Fin 3) : ‖coord i‖ ≤ 1 := by
    apply (coord i).opNorm_le_bound zero_le_one
    intro x
    simpa only [coord,neg_apply,norm_neg,comp_apply,PiLp.proj_apply,Complex.ofRealCLM_apply,
      Complex.norm_real,one_mul] using PiLp.norm_apply_le x i
  have hWeightWord (i : Fin 3) (l : List Space) (x : Space) :
      ‖orderedDerivative l (fixedWeight i) x‖ ≤ Bg l := by
    rw [hWeight i,orderedDerivative_map isOpen_univ l (coord i) hg.contDiffOn (mem_univ x)]
    exact (((coord i).le_of_opNorm_le (hCoord i) _).trans_eq (one_mul _)).trans (hBg l x)
  have hWeightRegular (i : Fin 3) : ContDiff ℝ ∞ (fixedWeight i) ∧
      MemLp (fixedWeight i) ⊤ (volume : Measure Space) := by
    have h : ContDiff ℝ ∞ (fixedWeight i) := by rw [hWeight i]; exact (coord i).contDiff.comp hg
    exact ⟨h,memLp_top_of_bound h.continuous.aestronglyMeasurable (Bg [])
      (Eventually.of_forall (hWeightWord i []))⟩
  have hWeightCap (l : List (Fin 3)) (hl : l.length ≤ n) : Bg (l.map axis) ≤ growth := by
    have hDirection : ∀ x ∈ l.map axis, ‖x‖ ≤ 1 := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      simp [axis,PiLp.norm_single]
    rw [hBgAxis _ hDirection,List.length_map]
    refine ((conjugatingLogGradient_coordinate_growth_le a (zero_lt_one.trans_le hR) hl).trans (hW n)).trans ?_
    dsimp only [growth,X]
    rw [← hPower n (e*8)]
    exact pow_le_pow_right₀ (hz₁ n) (by omega)
  choose E hE₀ hE hElo hEhi using fun t : J => (hAt n hbn le_rfl t).2.2.2
  let S (i : Fin 3 ⊕ Bool) (t : ℝ) : List Space → Sobolev.SpatialL2 :=
    if ht : t ∈ J then E ⟨t,ht⟩ i else 0
  refine ⟨fun i t ht => hSmooth i ⟨t,ht⟩,fun i t ht => hMA i ⟨t,ht⟩,hMeas,
    s,Bg,S,hS₀,fun i t l x ht hl => hSup i ⟨t,ht⟩ l x hl,hLp,hWeightRegular,hWeightWord,hWeightCap,?_⟩
  intro i
  filter_upwards [ae_timeInterior T] with t ht
  change t ∈ J at ht
  have hEq : S i t = E ⟨t,ht⟩ i := dif_pos ht
  rw [hEq]
  exact ⟨hE₀ ⟨t,ht⟩ i,hE ⟨t,ht⟩ i,fun k hk => (hElo ⟨t,ht⟩ i k hk).trans hK₀,
    fun k hk => (hEhi ⟨t,ht⟩ i k hk).trans hK₁⟩

end ChaplyginBlowup.Acoustic
