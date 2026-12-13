import ChaplyginBlowup.PiolaActualFiniteFixedSobolevC1
import ChaplyginBlowup.PiolaActualFixedSobolev
import ChaplyginBlowup.PiolaSobolevOrderCost
import ChaplyginBlowup.PiolaOrderEnvelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two estimates for the same fixed-coordinate solution: the forced
estimate at the fixed low order and its use in the higher-order estimate
with the logarithmic-cubic cost of the fixed-projection estimate in the supplement. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 26000000 in
theorem exists_piolaFiniteLabelSobolev_twoOrders_of_envelope_of_spatialSlices (b a : ℕ) (hb : 4 ≤ b)
    (θ : ℕ → ℝ) (hθ₀ : ∀ j, 0 ≤ θ j) (hθ : ∀ j, b ≤ j → ((j:ℝ)+1)^2 ≤ θ j) :
    ∃ dFixed d : ℕ, ∀ {T P κ : ℝ} (hT : 0 < T), 2 ≤ P → 0 < κ →
    κ⁻¹ ≤ P^a → 1+T/Real.pi ≤ P^a →
    ∀ {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ},
    (∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z) →
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let A (z : SpaceTime) := spatialOperatorEntries (massScaledFlowJacobian X ρ z-1)
    let L (z : SpaceTime) := spatialOperatorEntries ((velocityJacobian v (flowLift X z))-
      (velocityJacobian v (flowLift X z)).adjoint+β (flowLift X z) • 1)
    let dj (Q : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) Q
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => A (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => L (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => G (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => D (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj G l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj D l) (slabInterior T)) →
    ∀ {m : ℕ}, b ≤ m → ∀ {B₀ B₁ Bsup B : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup → 1 ≤ B →
    B₀ ≤ P^a → Bsup ≤ P^a →
    let C (j k : ℕ) := P^(k*(j+1))*Real.exp ((k:ℝ)*(θ j))
    B₁ ≤ C m a*B →
    (∀ᵐ t ∂timeMeasure T,
      let h (j : ℕ) (E : ℝ) := ∀ I : List (Fin 3), I.length ≤ j →
        let u := orderedDerivative (I.map axis) (fun x => A (t,x))
        let w := orderedDerivative (I.map axis) (fun x => L (t,x))
        MemLp u 2 (volume : Measure Space) ∧ MemLp w 2 (volume : Measure Space) ∧
          lpNorm u 2 volume ≤ E ∧ lpNorm w 2 volume ≤ E
      h b B₀ ∧ h m B₁) →
    ∀ (G' D' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG' : FinitePiolaSpatialCoefficients T m G')
      (hD' : FinitePiolaSpatialCoefficients T m D')
      (hGbase : ∀ l : List Space, l.length ≤ b → MemLp (G' l) ∞ (labelSlabMeasure T))
      (hDbase : ∀ l : List Space, l.length ≤ b → MemLp (D' l) ∞ (labelSlabMeasure T)),
    (∀ l, EqOn (G' l) (dj G l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D' l) (dj D l) (slabInterior T : Set SpaceTime)) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G' (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D' (I.map axis) z‖ ≤ Bsup) →
    ∀ (p d₀ d₁ : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m p →
    (∀ l : List Space, l.length ≤ m → κ*‖p l‖ ≤
      ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G' j)) p l‖+
      (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D' j)) p l‖) →
    let S (j : ℕ) := labelTimeSobolevNorm d₀ j+labelTimeSobolevNorm d₁ j
    ∀ {F₀ F : ℝ}, 0 ≤ F₀ → 0 ≤ F →
    S b ≤ P^a*F₀ → S m ≤ C m a*(F+B*F₀) →
    labelTimeSobolevNorm p b ≤ P^dFixed*F₀ ∧
      labelTimeSobolevNorm p m ≤ C m d*(F+B*F₀) := by
  obtain ⟨c,k,hc,hk,hEst⟩ := exists_piolaActualFiniteFixedSobolev_bound_of_spatialSlices
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (max c k) (by norm_num : (1:ℝ) < 2)
  let e := u+2*b+3*a+4
  let d₀Cost := (3*e+b)*(1+2*b)+e
  let dCost := 12*e+d₀Cost+2*(b+1)+13
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (Real.exp ((dCost:ℝ)*(θ b)))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨dCost*(b+1)+w+2*a+1,dCost+2*a+1,?_⟩
  intro T P κ hT hP hκ hκP hTP X v ρ β hMass G D A L dj hAs hLs hGs hDs hGw hDw
    m hbm B₀ B₁ Bsup B hB₀ hB₁ hBsup hB hB₀P hBsupP C hB₁P hCoefficients
    G' D' hG' hD' hGbase hDbase hG hD hGsup hDsup p d₀ d₁ hp hEq S₀ F₀ F hF₀ hF hLow₀ hHigh₀
  let S (j : ℕ) := labelTimeSobolevNorm d₀ j+(T/Real.pi)*labelTimeSobolevNorm d₁ j
  have hRaw₀ := hEst hT.le hκ hMass hAs hLs hGs hDs hGw hDw (r := b) (m := b) (n := m)
    hb le_rfl hbm hB₀ hB₀.le hBsup (hCoefficients.mono fun _ h => ⟨h.1,h.1⟩)
    G' D' hG' hD' hGbase hDbase hG hD hGsup hDsup p d₀ d₁ hp (fun l hl => hEq l (hl.trans hbm))
  have hRaw₁ := hEst hT.le hκ hMass hAs hLs hGs hDs hGw hDw (r := b) (m := m) (n := m)
    hb hbm le_rfl hB₀ hB₁ hBsup hCoefficients
    G' D' hG' hD' hGbase hDbase hG hD hGsup hDsup p d₀ d₁ hp hEq
  let z (j : ℕ) := P^(j+1)*Real.exp ((θ j))
  let K₀ := c*((2:ℝ)^b*B₀+1)^2*B₀
  let K₁ (j : ℕ) (B' : ℝ) := c*((2:ℝ)^j*B₀+1)^2*B'
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hPz (j : ℕ) : P ≤ z j := calc
    _ ≤ P^(j+1) := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ j+1 by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (hθ₀ j))
  have hz₂ (j : ℕ) : 2 ≤ z j := hP.trans (hPz j)
  have hz₁ (j : ℕ) : 1 ≤ z j := one_le_two.trans (hz₂ j)
  have hz₀ (j : ℕ) : 0 ≤ z j := hP₀.trans (hPz j)
  have hPow (j i : ℕ) : (z j)^i = C j i := by
    dsimp only [z,C]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (j+1) i]
  have hRatio : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
  have hWeighted (j : ℕ) : S j ≤ P^a*S₀ j := by
    dsimp only [S,S₀]
    rw [mul_add]
    exact add_le_add
      (le_mul_of_one_le_left (labelTimeSobolevNorm_nonneg _ _)
        ((le_add_of_nonneg_right hRatio).trans hTP))
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left zero_le_one).trans hTP) (labelTimeSobolevNorm_nonneg _ _))
  have hLow : S b ≤ P^(2*a)*F₀ := calc
    _ ≤ P^a*(P^a*F₀) := (hWeighted b).trans (mul_le_mul_of_nonneg_left hLow₀ (by positivity))
    _ = _ := by rw [show 2*a = a+a by omega,pow_add]; ring
  have hHigh : S m ≤ C m (2*a)*(F+B*F₀) := calc
    _ ≤ P^a*(C m a*(F+B*F₀)) := (hWeighted m).trans (mul_le_mul_of_nonneg_left hHigh₀ (by positivity))
    _ ≤ (z m)^a*((z m)^a*(F+B*F₀)) := by
      rw [← hPow m a]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP₀ (hPz m) a)
        (mul_nonneg (pow_nonneg (hz₀ m) _) (add_nonneg hF (mul_nonneg (zero_le_one.trans hB) hF₀)))
    _ = _ := by rw [← hPow,show 2*a = a+a by omega,pow_add (z m) a a]; ring
  have hElem : max c k ≤ P^u := hu.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hcP : c ≤ P^u := (le_max_left _ _).trans hElem
  have hkP : k ≤ P^u := (le_max_right _ _).trans hElem
  have hLift {j : ℕ} (hj : j ≤ e) {x : ℝ} (hx : x ≤ P^j) : x ≤ P^e :=
    hx.trans (pow_le_pow_right₀ hP₁ hj)
  have hAe : a ≤ e := by dsimp only [e]; omega
  have hUe : u ≤ e := by dsimp only [e]; omega
  have hAdd {z x : ℝ} (hz : 2 ≤ z) {k : ℕ} (hx : x ≤ z^k) : x+1 ≤ z^(k+1) := calc
    _ ≤ z^k+z^k := add_le_add hx (one_le_pow₀ (one_le_two.trans hz))
    _ = 2*z^k := by ring
    _ ≤ z*z^k := mul_le_mul_of_nonneg_right hz (pow_nonneg (zero_le_two.trans hz) _)
    _ = _ := (pow_succ' _ _).symm
  have hK₀₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hK₁₀ (j : ℕ) {B' : ℝ} (hB' : 0 ≤ B') : 0 ≤ K₁ j B' := by dsimp only [K₁]; positivity
  have hK₀P : K₀ ≤ P^e := by
    have hMat : (2:ℝ)^b*B₀+1 ≤ P^(b+a+1) := hAdd hP (by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ zero_le_two hP _) hB₀P hB₀.le (by positivity))
    calc
      _ ≤ P^u*(P^(b+a+1))^2*P^a :=
        mul_le_mul (mul_le_mul hcP (pow_le_pow_left₀ (by positivity) hMat 2) (by positivity) (by positivity))
          hB₀P hB₀.le (by positivity)
      _ = P^(u+2*(b+a+1)+a) := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact congrArg (fun j : ℕ => P^j) (by omega)
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega)
  have hK₁P (j : ℕ) {B' H : ℝ} (hB' : 0 ≤ B') (hH : 0 ≤ H) (hB'P : B' ≤ C j a*H) :
      K₁ j B' ≤ C j e*H := by
    have hTwo : (2:ℝ)^j ≤ z j := calc
      _ ≤ P^j := pow_le_pow_left₀ zero_le_two hP _
      _ ≤ P^(j+1) := pow_le_pow_right₀ hP₁ (Nat.le_succ _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (hθ₀ j))
    have hMat : (2:ℝ)^j*B₀+1 ≤ (z j)^(a+1+1) := hAdd (hz₂ j) (by
      rw [pow_succ']
      exact mul_le_mul hTwo (hB₀P.trans (pow_le_pow_left₀ hP₀ (hPz j) _)) hB₀.le (hz₀ _))
    rw [← hPow] at hB'P ⊢
    calc
      _ ≤ (z j)^u*((z j)^(a+1+1))^2*((z j)^a*H) :=
        mul_le_mul (mul_le_mul (hcP.trans (pow_le_pow_left₀ hP₀ (hPz j) _))
          (pow_le_pow_left₀ (by positivity) hMat 2) (by positivity) (by positivity)) hB'P hB' (by positivity)
      _ = (z j)^(u+2*(a+1+1)+a)*H := by
        rw [← pow_mul,← pow_add]
        rw [show u+(a+1+1)*2 = u+2*(a+1+1) by omega,pow_add (z j) (u+2*(a+1+1)) a]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hz₁ _) (by dsimp only [e]; omega)) hH
  have hK₁b : K₁ b B₀ ≤ C b e*1 := hK₁P b hB₀.le zero_le_one (by
    rw [mul_one,← hPow]
    exact hB₀P.trans (pow_le_pow_left₀ hP₀ (hPz b) _))
  have hS₀ (j : ℕ) : 0 ≤ S j := add_nonneg (labelTimeSobolevNorm_nonneg _ _)
    (mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (labelTimeSobolevNorm_nonneg _ _))
  have hSb : S b ≤ S m := add_le_add (labelTimeSobolevNorm_monotone d₀ hbm)
    (mul_le_mul_of_nonneg_left (labelTimeSobolevNorm_monotone d₁ hbm) (div_nonneg hT.le Real.pi_pos.le))
  have hCostb := piolaFixedOrder_Sobolev_coefficientGrowth_of_envelope (a := e) (b := b) (m := b)
    (B₁ := K₁ b B₀) (F₀ := S b) (F := S b) (H := 1) hT.le hκ hP hk.le
    hK₀₀ (hK₁₀ b hB₀.le) hBsup (hS₀ b) le_rfl zero_le_one (hθ b le_rfl) (by dsimp only [e]; omega)
    (hLift hAe hTP) (hLift hAe hκP) (hLift hUe hkP) hK₀P (hLift hAe hBsupP) hK₁b
  have hCostm := piolaFixedOrder_Sobolev_coefficientGrowth_of_envelope (a := e) (b := b) (m := m)
    (B₁ := K₁ m B₁) (F₀ := S b) (F := S m) (H := B) hT.le hκ hP hk.le
    hK₀₀ (hK₁₀ m hB₁) hBsup (hS₀ b) hSb (zero_le_one.trans hB) (hθ m hbm) (by dsimp only [e]; omega)
    (hLift hAe hTP) (hLift hAe hκP) (hLift hUe hkP) hK₀P (hLift hAe hBsupP)
    (hK₁P m hB₁ (zero_le_one.trans hB) hB₁P)
  have hPb : labelTimeSobolevNorm p b ≤ C b dCost*(S b+1*S b) := hRaw₀.trans hCostb
  have hPm : labelTimeSobolevNorm p m ≤ C m dCost*(S m+B*S b) := hRaw₁.trans hCostm
  have hFix : C b dCost ≤ P^(dCost*(b+1)+w) := by
    dsimp only [C]
    rw [pow_add P (dCost*(b+1)) w]
    exact mul_le_mul_of_nonneg_left (hw.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity)
  constructor
  · calc
      _ ≤ P^(dCost*(b+1)+w)*(P^(2*a)*F₀+1*(P^(2*a)*F₀)) :=
        hPb.trans (mul_le_mul hFix (add_le_add hLow (mul_le_mul_of_nonneg_left hLow zero_le_one))
          (add_nonneg (hS₀ b) (mul_nonneg zero_le_one (hS₀ b))) (by positivity))
      _ = 2*(P^(dCost*(b+1)+w+2*a)*F₀) := by rw [pow_add P (dCost*(b+1)+w) (2*a)]; ring
      _ ≤ P*(P^(dCost*(b+1)+w+2*a)*F₀) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by rw [pow_succ']; ring
  · let F₁ := F+B*F₀
    have hF₁ : 0 ≤ F₁ := add_nonneg hF (mul_nonneg (zero_le_one.trans hB) hF₀)
    have hBF : B*F₀ ≤ F₁ := le_add_of_nonneg_left hF
    have hBase : B*S b ≤ (z m)^(2*a)*F₁ := calc
      _ ≤ B*(P^(2*a)*F₀) := mul_le_mul_of_nonneg_left hLow (zero_le_one.trans hB)
      _ = P^(2*a)*(B*F₀) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hP₀ (hPz m) _) hBF
        (mul_nonneg (zero_le_one.trans hB) hF₀) (pow_nonneg (hz₀ _) _)
    rw [← hPow] at hHigh hPm ⊢
    calc
      _ ≤ (z m)^dCost*((z m)^(2*a)*F₁+(z m)^(2*a)*F₁) :=
        hPm.trans (mul_le_mul_of_nonneg_left (add_le_add hHigh hBase) (pow_nonneg (hz₀ _) _))
      _ = 2*((z m)^(dCost+2*a)*F₁) := by rw [pow_add (z m) dCost (2*a)]; ring
      _ ≤ z m*((z m)^(dCost+2*a)*F₁) := mul_le_mul_of_nonneg_right (hz₂ m) (by positivity)
      _ = _ := by rw [pow_succ']; ring


set_option maxHeartbeats 26000000 in
theorem exists_piolaFiniteLabelSobolev_twoOrders_cubicLog_of_spatialSlices (b a : ℕ) (hb : 4 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P κ : ℝ} (hT : 0 < T), 2 ≤ P → 0 < κ →
    κ⁻¹ ≤ P^a → 1+T/Real.pi ≤ P^a →
    ∀ {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ},
    (∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z) →
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let A (z : SpaceTime) := spatialOperatorEntries (massScaledFlowJacobian X ρ z-1)
    let L (z : SpaceTime) := spatialOperatorEntries ((velocityJacobian v (flowLift X z))-
      (velocityJacobian v (flowLift X z)).adjoint+β (flowLift X z) • 1)
    let dj (Q : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) Q
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => A (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => L (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => G (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => D (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj G l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj D l) (slabInterior T)) →
    ∀ {m : ℕ}, b ≤ m → ∀ {B₀ B₁ Bsup B : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup → 1 ≤ B →
    B₀ ≤ P^a → Bsup ≤ P^a →
    let C (j k : ℕ) := P^(k*(j+1))*Real.exp ((k:ℝ)*(((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)))
    B₁ ≤ C m a*B →
    (∀ᵐ t ∂timeMeasure T,
      let h (j : ℕ) (E : ℝ) := ∀ I : List (Fin 3), I.length ≤ j →
        let u := orderedDerivative (I.map axis) (fun x => A (t,x))
        let w := orderedDerivative (I.map axis) (fun x => L (t,x))
        MemLp u 2 (volume : Measure Space) ∧ MemLp w 2 (volume : Measure Space) ∧
          lpNorm u 2 volume ≤ E ∧ lpNorm w 2 volume ≤ E
      h b B₀ ∧ h m B₁) →
    ∀ (G' D' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG' : FinitePiolaSpatialCoefficients T m G')
      (hD' : FinitePiolaSpatialCoefficients T m D')
      (hGbase : ∀ l : List Space, l.length ≤ b → MemLp (G' l) ∞ (labelSlabMeasure T))
      (hDbase : ∀ l : List Space, l.length ≤ b → MemLp (D' l) ∞ (labelSlabMeasure T)),
    (∀ l, EqOn (G' l) (dj G l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D' l) (dj D l) (slabInterior T : Set SpaceTime)) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G' (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D' (I.map axis) z‖ ≤ Bsup) →
    ∀ (p d₀ d₁ : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m p →
    (∀ l : List Space, l.length ≤ m → κ*‖p l‖ ≤
      ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G' j)) p l‖+
      (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D' j)) p l‖) →
    let S (j : ℕ) := labelTimeSobolevNorm d₀ j+labelTimeSobolevNorm d₁ j
    ∀ {F₀ F : ℝ}, 0 ≤ F₀ → 0 ≤ F →
    S b ≤ P^a*F₀ → S m ≤ C m a*(F+B*F₀) →
    labelTimeSobolevNorm p b ≤ P^dFixed*F₀ ∧
      labelTimeSobolevNorm p m ≤ C m d*(F+B*F₀) := by
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  have hlog (j : ℕ) : 0 ≤ Real.log ((j:ℝ)+2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  apply exists_piolaFiniteLabelSobolev_twoOrders_of_envelope_of_spatialSlices b a hb θ
    (fun j => mul_nonneg (by positivity) (hlog j))
  intro j hj
  have h₁ : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have h₃ : (3:ℝ) ≤ (j:ℝ)+2 := by
    have h : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    linarith only [h]
  have hL : 1 ≤ Real.log ((j:ℝ)+2) := (Real.le_log_iff_exp_le (by linarith only [h₃])).mpr
    (Real.exp_one_lt_three.le.trans h₃)
  exact (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_right (by positivity) hL)

end ChaplyginBlowup.Acoustic
