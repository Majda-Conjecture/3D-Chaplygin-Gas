import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticPredecessorPressureBound
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Insert the kinetic-to-physical comparison and the fixed low-order
estimate before using the two raw source norms in the pressure bound. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 6000000 in
/-- Use the same pressure and source on a smaller set of derivative orders. -/
def AcousticFinitePressureSpatialData.restrictOrder {T κ : ℝ} {n m : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {G : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H S G)
    (hmn : m ≤ n) : AcousticFinitePressureSpatialData T m κ ρ hρ
      (fun l hl => H l (hl.trans hmn)) S G := {
  potential := Y.potential
  raw := Y.raw
  gradient := Y.gradient
  potential_base := Y.potential_base
  raw_base := Y.raw_base
  raw_spatial := fun l e hl => Y.raw_spatial l e (hl.trans_le hmn)
  gradient_spatial := fun l e hl => Y.gradient_spatial l e (hl.trans_le hmn)
  sobolev := fun l hl => Y.sobolev l (hl.trans hmn)
  gradient_integrable := Y.gradient_integrable
  gradient_represents := Y.gradient_represents
  potential_spatial := fun l e hl => Y.potential_spatial l e (hl.trans_le hmn)
  density_equation := by
    intro l hl
    let Hm (j : List Space) (hj : j.length ≤ m) := H j (hj.trans hmn)
    have hEq (j : List Space) (hj : j.length ≤ m) :
        piolaSlabMultiplierTo m Hm j = piolaSlabMultiplierTo n H j := by
      simp only [piolaSlabMultiplierTo,dif_pos hj,dif_pos (hj.trans hmn)]
    have hComm : spatialWeakCommutator (piolaSlabMultiplierTo m Hm)
        (fun j => Y.raw j-Y.gradient j) l =
        spatialWeakCommutator (piolaSlabMultiplierTo n H)
          (fun j => Y.raw j-Y.gradient j) l := by
      unfold spatialWeakCommutator
      congr 1
      apply List.map_congr_left
      intro p hp
      have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
      rw [hEq p.1 (by omega)]
    change κ*‖Y.gradient l‖ ≤ ‖piolaSlabMultiplierTo m Hm [] (Y.raw l)+
      spatialWeakCommutator (piolaSlabMultiplierTo m Hm) (fun j => Y.raw j-Y.gradient j) l‖ ∧ _
    rw [hEq [] (Nat.zero_le _),hComm]
    exact Y.density_equation l (hl.trans hmn) }

set_option maxHeartbeats 16000000 in
theorem AcousticFinitePressureSpatialData.raw_and_gradient_predecessor_bound_at_order_cost
    {T κ P r : ℝ} (hT : 0 ≤ T) (hP : 2 ≤ P) {n b m a : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {G : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H S G)
    (J : List Space → TimeL2 T EnergySpace)
    (U : List Space → Trace T SpatialL2) (W Wk : List Space → Trace T EnergySpace)
    (rate displacement : List Space → spaceFirstL2 T)
    (background : List Space → Trace T EnergySpace)
    (massResidual : List Space → Trace T (HilbertSpatialL2 ℝ))
    (residualGradient : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) {θ : ℝ} (hθ : 0 ≤ θ) :
    let B := weightedInverseBackgroundSobolevNorm (m+1) background massResidual residualGradient
    let F := weightedInverseSourceSobolevNorm J
    let V (k : ℕ) := weightedInversePhysicalSobolevNorm k r U W rate displacement
    let K (k : ℕ) := ‖coupledSobolevTraceSize k U Wk‖
    let L (k : ℕ) := ‖coupledSobolevTraceSize k U W‖
    let A := P^(a*(m+1))*Real.exp ((a:ℝ)*θ)
    V b ≤ A*F b →
    K b ≤ A*L b → K m ≤ A*(L m+B*L b) →
    labelTimeSobolevNorm Y.raw b ≤ A*(F b+K b) →
    labelTimeSobolevNorm Y.raw m ≤ A*(F m+K m+B*K b) →
    labelTimeSobolevNorm Y.gradient m ≤ A*(labelTimeSobolevNorm Y.raw m+B*labelTimeSobolevNorm Y.raw b) →
    let C := P^((4*a+2)*(m+1))*Real.exp (((4*a+2:ℕ):ℝ)*θ)
    labelTimeSobolevNorm Y.raw m ≤ C*(F m+V m+B*F b) ∧
      labelTimeSobolevNorm Y.gradient m ≤ C*(F m+V m+B*F b) := by
  intro B F V K L A hBase hK₀ hK₁ hLow hHigh hGradient C
  let D := F m+V m+B*F b
  have hP₁ := one_le_two.trans hP
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁)
    (Real.one_le_exp (by positivity))
  have hA₀ := zero_le_one.trans hA
  have hB : 0 ≤ B := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hF (k : ℕ) : 0 ≤ F k := weightedInverseSourceSobolevNorm_nonneg J k
  have hV (k : ℕ) : 0 ≤ V k := weightedInversePhysicalSobolevNorm_nonneg hT k U W rate displacement
  have hLV (k : ℕ) : L k ≤ V k := by
    change L k ≤ L k+labelTimeSobolevNorm rate k+
      (Real.pi/T*Real.exp (-r/2))*labelTimeSobolevNorm displacement k
    exact (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (div_nonneg Real.pi_pos.le hT) (Real.exp_pos _).le)
        (labelTimeSobolevNorm_nonneg _ _)))
  have hLB : L b ≤ A*F b := (hLV b).trans hBase
  have hD : 0 ≤ D := add_nonneg (add_nonneg (hF m) (hV m)) (mul_nonneg hB (hF b))
  have hFB : F b ≤ A^2*F b := le_mul_of_one_le_left (hF b) (one_le_pow₀ hA)
  have hKB : K b ≤ A^2*F b := hK₀.trans
    ((mul_le_mul_of_nonneg_left hLB hA₀).trans_eq (by ring))
  have hKM : K m ≤ A*(V m+B*(A*F b)) := hK₁.trans
    (mul_le_mul_of_nonneg_left (add_le_add (hLV m) (mul_le_mul_of_nonneg_left hLB hB)) hA₀)
  have hR₀ : labelTimeSobolevNorm Y.raw b ≤ 2*A^3*F b := calc
    _ ≤ A*(F b+K b) := hLow
    _ ≤ A*(A^2*F b+A^2*F b) := mul_le_mul_of_nonneg_left (add_le_add hFB hKB) hA₀
    _ = _ := by ring
  have hA₁₃ : A ≤ 2*A^3 := by
    have h : A ≤ A^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : (1:ℕ) ≤ 3)
    exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hA₂₃ : A^2 ≤ 2*A^3 :=
    (pow_le_pow_right₀ hA (by decide : (2:ℕ) ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hR₁ : labelTimeSobolevNorm Y.raw m ≤ 2*A^3*D := calc
    _ ≤ A*(F m+K m+B*K b) := hHigh
    _ ≤ A*(F m+A*(V m+B*(A*F b))+B*(A^2*F b)) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hKM) (mul_le_mul_of_nonneg_left hKB hB)) hA₀
    _ = A*F m+A^2*V m+2*A^3*(B*F b) := by ring
    _ ≤ (2*A^3)*F m+(2*A^3)*V m+2*A^3*(B*F b) := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hA₁₃ (hF m))
        (mul_le_mul_of_nonneg_right hA₂₃ (hV m))) le_rfl
    _ = _ := by dsimp only [D]; ring
  have hSmall : B*F b ≤ D :=
    le_add_of_nonneg_left (add_nonneg (hF m) (hV m))
  have hFour : (4:ℝ) ≤ P^(2*(m+1)) := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ P^2 := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
  have hPower : A^4 = P^(4*a*(m+1))*Real.exp ((4*(a:ℝ))*θ) := by
    dsimp only [A]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  have hEnvelope : (4:ℝ)*A^4 ≤ C := calc
    _ ≤ P^(2*(m+1))*A^4 := mul_le_mul_of_nonneg_right hFour (by positivity)
    _ = P^((4*a+2)*(m+1))*Real.exp ((4*(a:ℝ))*θ) := by
      rw [hPower,show (4*a+2)*(m+1) = 2*(m+1)+4*a*(m+1) by ring,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      push_cast
      nlinarith only [hθ])) (by positivity)
  have hRawEnvelope : (2:ℝ)*A^3 ≤ C := calc
    _ ≤ 2*A^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : (3:ℕ) ≤ 4)) (by norm_num)
    _ ≤ 4*A^4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := hEnvelope
  refine ⟨hR₁.trans (mul_le_mul_of_nonneg_right hRawEnvelope hD),?_⟩
  calc
    _ ≤ A*(labelTimeSobolevNorm Y.raw m+B*labelTimeSobolevNorm Y.raw b) := hGradient
    _ ≤ A*(2*A^3*D+B*(2*A^3*F b)) := mul_le_mul_of_nonneg_left
      (add_le_add hR₁ (mul_le_mul_of_nonneg_left hR₀ hB)) hA₀
    _ = A*(2*A^3*D+2*A^3*(B*F b)) := by ring
    _ ≤ A*(2*A^3*D+2*A^3*D) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSmall (by positivity))) hA₀
    _ = 4*A^4*D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hEnvelope hD

theorem AcousticFinitePressureSpatialData.raw_and_gradient_predecessor_bound
    {T κ P r : ℝ} (hT : 0 ≤ T) (hP : 2 ≤ P) {n b m a : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {G : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H S G)
    (J : List Space → TimeL2 T EnergySpace)
    (U : List Space → Trace T SpatialL2) (W Wk : List Space → Trace T EnergySpace)
    (rate displacement : List Space → spaceFirstL2 T)
    (background : List Space → Trace T EnergySpace)
    (massResidual : List Space → Trace T (HilbertSpatialL2 ℝ))
    (residualGradient : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) :
    let B := weightedInverseBackgroundSobolevNorm (m+1) background massResidual residualGradient
    let F := weightedInverseSourceSobolevNorm J
    let V (k : ℕ) := weightedInversePhysicalSobolevNorm k r U W rate displacement
    let K (k : ℕ) := ‖coupledSobolevTraceSize k U Wk‖
    let L (k : ℕ) := ‖coupledSobolevTraceSize k U W‖
    let A := P^(a*(m+1))*Real.exp ((a:ℝ)*((m:ℝ)+1)^4)
    V b ≤ A*F b →
    K b ≤ A*L b → K m ≤ A*(L m+B*L b) →
    labelTimeSobolevNorm Y.raw b ≤ A*(F b+K b) →
    labelTimeSobolevNorm Y.raw m ≤ A*(F m+K m+B*K b) →
    labelTimeSobolevNorm Y.gradient m ≤ A*(labelTimeSobolevNorm Y.raw m+B*labelTimeSobolevNorm Y.raw b) →
    let C := P^((4*a+2)*(m+1))*Real.exp (((4*a+2:ℕ):ℝ)*((m:ℝ)+1)^4)
    labelTimeSobolevNorm Y.raw m ≤ C*(F m+V m+B*F b) ∧
      labelTimeSobolevNorm Y.gradient m ≤ C*(F m+V m+B*F b) := by
  exact Y.raw_and_gradient_predecessor_bound_at_order_cost (a := a) (r := r) (b := b) (m := m)
    hT hP J U W Wk rate displacement background massResidual residualGradient
    (θ := ((m:ℝ)+1)^4) (by positivity)

end ChaplyginBlowup.Acoustic
