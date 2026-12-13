import ChaplyginBlowup.FlowGradientInterpolation
import ChaplyginBlowup.FlowPartitionLpBound
import ChaplyginBlowup.WeightedFlowMeasure
import ChaplyginBlowup.CompleteParticleFlowVariation
import ChaplyginBlowup.FlowJetEvolution
import Mathlib.Analysis.MeanInequalities

/-! Weighted Hölder on one actual Faà di Bruno term of the flow.
The only change of measure is on the outer velocity derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev

private theorem memLp_lpNorm_top_of_uniform {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Space} {f : Space → E} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) :
    MemLp f ∞ μ ∧ lpNorm f ∞ μ ≤ C := by
  have hB : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := Eventually.of_forall h
  have hF := memLp_top_of_bound hf.aestronglyMeasurable C hB
  refine ⟨hF,?_⟩
  have he := eLpNormEssSup_le_of_ae_bound hB
  rw [← eLpNorm_exponent_top,← ofReal_lpNorm hF] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp he

set_option maxHeartbeats 700000 in
theorem completeFlow_weightedPartition_slice_bound
    {v Y : Space → Space} (hv : ContDiff ℝ ∞ v) (hY : ContDiff ℝ ∞ Y)
    {n r : ℕ} (hn : 0 < n) (hr : n ≤ r) (hr₂ : 2 ≤ r)
    (c : OrderedFinpartition n) (hc : 2 ≤ c.length)
    {weightExponent R J : ℝ} (hR : 0 < R) (hJ : 0 ≤ J)
    {L U D B : ℝ} (hL : 0 < L) (hU : 0 < U) (hD : 0 ≤ D) (hB : 0 < B)
    (hv₀ : ∀ x, ‖fderiv ℝ v x‖ ≤ L) (hY₀ : ∀ x, ‖fderiv ℝ Y x‖ ≤ U) :
    let W (x : Space) := Y x-x
    let μ := densityMeasure (fun x => (conjugatingWeight weightExponent R x)^2)
    let m := r-1
    let a := c.length-1+(r-n)
    let θ := (a:ℝ)/m
    let C := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
    let K := 2*(m:ℝ)+|weightExponent|/R
    let F (x : Space) := c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length v (Y x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
    (∀ x, ‖fderiv ℝ W x‖ ≤ U) →
    μ.map Y ≤ ENNReal.ofReal J • μ →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) v) 2 μ ∧ MemLp (iteratedFDeriv ℝ (j+1) W) 2 μ) →
    (∀ j ≤ m, lpNorm (iteratedFDeriv ℝ (j+1) v) 2 μ ≤ D ∧
      lpNorm (iteratedFDeriv ℝ (j+1) W) 2 μ ≤ B) →
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤
      ((J^(1/2:ℝ))^θ*C^(c.length+1)*K^((m:ℝ)^2/2)*
        L^(1-θ)*U^((c.length:ℝ)-1+θ)*B^(1-θ))*D^θ := by
  intro W μ m a θ C K F hW₀ hMeasure h₂ hHigh
  let b (i : Fin c.length) := c.partSize i-1
  let cost (j : ℕ) := K^((j:ℝ)*((m:ℝ)-j)/2)
  let α (i : Fin c.length) := (b i:ℝ)/m
  have hm : 0 < m := by dsimp only [m]; omega
  have ha : a ≤ m := by
    have hl := c.length_le
    dsimp only [a,m]
    omega
  have hb (i : Fin c.length) : b i ≤ m := by
    have hi := c.partSize_le i
    dsimp only [b,m]
    omega
  have hna : c.length-1 ≤ a := Nat.le_add_right ..
  have hA : c.length-1+1 = c.length := Nat.sub_add_cancel (by omega)
  have hK : 1 ≤ K := by
    have h₁ : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have h₂ := div_nonneg (abs_nonneg weightExponent) hR.le
    dsimp only [K]
    linarith
  have hC : 1 ≤ C := by
    dsimp only [C]
    have hmPow : (1:ℝ) ≤ (3:ℝ)^m := one_le_pow₀ (by norm_num)
    have hA := one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖spatialMatrixAction‖) hmPow
    exact one_le_mul_of_one_le_of_one_le hA (le_max_left _ _)
  have hC₀ := zero_lt_one.trans_le hC
  have hW : ContDiff ℝ ∞ W := hY.sub contDiff_id
  obtain ⟨hV₀,hVLo⟩ := memLp_lpNorm_top_of_uniform (μ := μ)
    (hv.fderiv_right (m := ∞) (by simp)).continuous hL.le hv₀
  obtain ⟨hWd,hWLo⟩ := memLp_lpNorm_top_of_uniform (μ := μ)
    (hW.fderiv_right (m := ∞) (by simp)).continuous hU.le hW₀
  obtain ⟨hVp,hVl⟩ := lpNorm_flowGradient_interpolation_uniform
    (f := v) (a := weightExponent) (R := R) (m := m) (k := a) (n := c.length-1)
    hv hR hm ha hna hL hD hV₀ hVLo (fun j hj => (h₂ j hj).1) (fun j hj => (hHigh j hj).1)
  rw [hA] at hVp hVl
  obtain ⟨hG,hGbound⟩ := weighted_lpNorm_comp_at_interpolationExponent
    (Y := Y) (μ := μ) (C := J) (m := m) (j := a) (f := iteratedFDeriv ℝ c.length v)
    hY.continuous.measurable hJ hMeasure hm hVp
  let P (i : Fin c.length) := spatialInterpolationExponent m (b i)
  have hInner (i : Fin c.length) : MemLp (iteratedFDeriv ℝ (c.partSize i) Y) (P i) μ ∧
      lpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (P i) μ ≤
        cost (b i)*((C*U)^(1-α i)*(C*B)^(α i)) := by
    by_cases hi : c.partSize i = 1
    · have hb₀ : b i = 0 := by simp [b,hi]
      have hP : P i = (⊤ : ℝ≥0∞) := by simp [P,hb₀,spatialInterpolationExponent]
      obtain ⟨hMem,hBound⟩ := memLp_lpNorm_top_of_uniform (μ := μ)
        (f := iteratedFDeriv ℝ 1 Y)
        (contDiff_infty.mp hY 1).continuous_iteratedFDeriv' hU.le
        (fun x => by simpa only [norm_iteratedFDeriv_one] using hY₀ x)
      rw [hi,hP]
      refine ⟨hMem,hBound.trans ?_⟩
      simpa only [hb₀,α,cost,Nat.cast_zero,zero_mul,zero_div,sub_zero,Real.rpow_zero,
        Real.rpow_one,mul_one,one_mul] using mul_le_mul_of_nonneg_right hC hU.le
    · have hi₂ : 2 ≤ c.partSize i := by have := c.partSize_pos i; omega
      have hbn : b i+1 = c.partSize i := Nat.sub_add_cancel (c.partSize_pos i)
      have hEq : iteratedFDeriv ℝ (c.partSize i) W = iteratedFDeriv ℝ (c.partSize i) Y := by
        change iteratedFDeriv ℝ (c.partSize i) (Y-id) = _
        rw [iteratedFDeriv_sub (contDiff_infty.mp hY (c.partSize i)) (contDiff_id : ContDiff ℝ (c.partSize i) id)]
        funext x
        rw [Pi.sub_apply,iteratedFDeriv_spaceId_eq_zero hi₂,sub_zero]
      obtain ⟨hMem,hBound⟩ := lpNorm_flowGradient_interpolation_uniform
        (f := W) (a := weightExponent) (R := R) (m := m) (k := b i) (n := b i)
        hW hR hm (hb i) le_rfl hU hB.le hWd hWLo (fun j hj => (h₂ j hj).2) (fun j hj => (hHigh j hj).2)
      rw [hbn,hEq] at hMem hBound
      exact ⟨hMem,hBound⟩
  have hFm : AEStronglyMeasurable F μ := by
    have hG₀ := (contDiff_infty.mp hv c.length).continuous_iteratedFDeriv'.comp hY.continuous
    have hJ₀ : Continuous (fun x i => iteratedFDeriv ℝ (c.partSize i) Y x) :=
      continuous_pi (fun i => (contDiff_infty.mp hY (c.partSize i)).continuous_iteratedFDeriv')
    exact ((c.compAlongOrderedFinpartitionL ℝ Space Space Space).continuous_uncurry_of_multilinear.comp
      (hG₀.prodMk hJ₀)).aestronglyMeasurable
  let A := (J^(1/2:ℝ))^θ*((C*L)^(1-θ)*(C*D)^θ)
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hOut : lpNorm ((iteratedFDeriv ℝ c.length v) ∘ Y) (spatialInterpolationExponent m a) μ ≤
      A*cost a := by
    refine hGbound.trans ?_
    calc
      _ ≤ (J^(1/2:ℝ))^θ*(cost a*((C*L)^(1-θ)*(C*D)^θ)) :=
        mul_le_mul_of_nonneg_left hVl (by positivity)
      _ = _ := by dsimp only [A]; ring
  obtain ⟨hF,hNorm⟩ := lpNorm_flowPartition_le_counted
    (g := v) (Y := Y) (n := n) (r := r) (C := K) (U := C*U) (V := C*B) (A := A) hn hr hr₂ c hc μ hK
    (mul_pos hC₀ hU) (mul_pos hC₀ hB) hA₀
    hFm hG (fun i => (hInner i).1) hOut (fun i => (hInner i).2)
  refine ⟨hF, hNorm.trans_eq ?_⟩
  let ℓ : ℝ := c.length
  have hCPow : ((C^(1-θ)*C^θ)*C^(ℓ-1+θ))*C^(1-θ) = C^(c.length+1) := by
    rw [← Real.rpow_add hC₀,← Real.rpow_add hC₀,← Real.rpow_add hC₀,
      ← Real.rpow_natCast]
    congr 1
    push_cast
    dsimp only [ℓ]
    ring
  dsimp only [A]
  rw [Real.mul_rpow hC₀.le hL.le,Real.mul_rpow hC₀.le hD,Real.mul_rpow hC₀.le hU.le,
    Real.mul_rpow hC₀.le hB.le,← hCPow]
  change _ = (J^(1/2:ℝ))^θ * (((C^(1-θ)*C^θ)*C^(ℓ-1+θ))*C^(1-θ))*
    K^((m:ℝ)^2/2)*L^(1-θ)*U^(ℓ-1+θ)*B^(1-θ)*D^θ
  ring

private theorem flowPartition_interpolationCost_le {J C K L U B D θ : ℝ} {m k r : ℕ}
    (hJ : 1 ≤ J) (hC : 1 ≤ C) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hL : 0 < L) (hB : 0 < B) (hD : 0 ≤ D) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hkr : k ≤ r) :
    ((J^(1/2:ℝ))^θ*C^(k+1)*K^((m:ℝ)^2/2)*L^(1-θ)*U^((k:ℝ)-1+θ)*B^(1-θ))*D^θ ≤
      (J^(1/2:ℝ)*C^(r+1)*K^((m:ℝ)^2/2)*U^r)*(D+L*B) := by
  let N := J^(1/2:ℝ)*C^(r+1)*K^((m:ℝ)^2/2)*U^r
  have hJ' : 1 ≤ J^(1/2:ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hJb : (J^(1/2:ℝ))^θ ≤ J^(1/2:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hJ' hθ₁).trans_eq (Real.rpow_one _)
  have hCb : C^(k+1) ≤ C^(r+1) :=
    pow_le_pow_right₀ hC (Nat.succ_le_succ hkr)
  have hcR : (k:ℝ) ≤ r := by exact_mod_cast hkr
  have hUb : U^((k:ℝ)-1+θ) ≤ U^r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hI : D^θ*(L*B)^(1-θ) ≤ D+L*B := by
    refine (Real.geom_mean_le_arith_mean2_weighted hθ₀ (sub_nonneg.mpr hθ₁)
      hD (mul_nonneg hL.le hB.le) (by ring : θ+(1-θ) = 1)).trans ?_
    exact add_le_add (mul_le_of_le_one_left hD hθ₁)
      (mul_le_of_le_one_left (mul_nonneg hL.le hB.le) (by linarith))
  have hP : (J^(1/2:ℝ))^θ*C^(k+1)*K^((m:ℝ)^2/2)*U^((k:ℝ)-1+θ) ≤ N := by
    have hJb₀ : 0 ≤ (J^(1/2:ℝ))^θ := by positivity
    have hCb₀ : 0 ≤ C^(k+1) := pow_nonneg (zero_le_one.trans hC) _
    have hKr : 0 ≤ K^((m:ℝ)^2/2) := Real.rpow_nonneg (zero_le_one.trans hK) _
    have hUr : 0 ≤ U^((k:ℝ)-1+θ) := Real.rpow_nonneg (zero_le_one.trans hU) _
    dsimp only [N]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul hJb hCb hCb₀ (zero_le_one.trans hJ')) hKr) hUb hUr (by positivity)
  calc
    _ = ((J^(1/2:ℝ))^θ*C^(k+1)*K^((m:ℝ)^2/2)*U^((k:ℝ)-1+θ))*
        (D^θ*(L*B)^(1-θ)) := by
      rw [Real.mul_rpow hL.le hB.le]
      ring
    _ ≤ N*(D+L*B) := mul_le_mul hP hI (by positivity) (by dsimp only [N]; positivity)

private theorem memLp_add_finite_sum_of_bounds {ι Z : Type*} [NormedAddCommGroup Z]
    {μ : Measure Space} (s : Finset ι) (base : Space → Z) (terms : ι → Space → Z) (L Q : ℝ)
    (hBase : MemLp base 2 μ) (hBaseBound : lpNorm base 2 μ ≤ L)
    (hTerm : ∀ i ∈ s, MemLp (terms i) 2 μ ∧ lpNorm (terms i) 2 μ ≤ Q) :
    MemLp (base+∑ i ∈ s,terms i) 2 μ ∧ lpNorm (base+∑ i ∈ s,terms i) 2 μ ≤ L+(s.card:ℝ)*Q := by
  have hSum : MemLp (∑ i ∈ s,terms i) 2 μ :=
    memLp_finsetSum' s (f := terms) (fun i hi => (hTerm i hi).1)
  have hAdd := MemLp.add (f := base) (g := ∑ i ∈ s,terms i) (p := 2) (μ := μ) hBase hSum
  have hB : lpNorm (∑ i ∈ s,terms i) 2 μ ≤ (s.card:ℝ)*Q := calc
    _ ≤ ∑ i ∈ s,lpNorm (terms i) 2 μ :=
      lpNorm_sum_le (f := terms) (s := s) (fun i hi => (hTerm i hi).1) (by norm_num)
    _ ≤ ∑ _i ∈ s,Q := Finset.sum_le_sum (fun i hi => (hTerm i hi).2)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  exact ⟨hAdd,(lpNorm_add_le (g := ∑ i ∈ s,terms i) hBase (by norm_num)).trans
    (add_le_add hBaseBound hB)⟩

set_option maxHeartbeats 700000 in
/-- Sum the exact chain rule. A first derivative of the outer field
multiplies the highest derivative of the inner displacement. -/
private theorem lpNorm_flowComposition_of_partition_bounds
    {μ : Measure Space} {r : ℕ} (hr : 2 ≤ r) {v Y : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hY : ContDiff ℝ ∞ Y) {L B Q : ℝ}
    (hL : 0 ≤ L) (hv₀ : ∀ x, ‖fderiv ℝ v x‖ ≤ L)
    (hDrep : MemLp (iteratedFDeriv ℝ r (fun x => Y x-x)) 2 μ)
    (hDn : lpNorm (iteratedFDeriv ℝ r (fun x => Y x-x)) 2 μ ≤ B) :
    let P := (Finset.univ : Finset (OrderedFinpartition r)).filter (fun c => 2 ≤ c.length)
    let F (c : OrderedFinpartition r) (x : Space) := c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length v (Y x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
    (∀ c ∈ P, MemLp (F c) 2 μ ∧ lpNorm (F c) 2 μ ≤ Q) →
    MemLp (iteratedFDeriv ℝ r (v ∘ Y)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ r (v ∘ Y)) 2 μ ≤ L*B+(P.card:ℝ)*Q := by
  classical
  intro P F hTerm
  let W (x : Space) := Y x-x
  let E (x : Space) := (fderiv ℝ v (Y x)).compContinuousMultilinearMap (iteratedFDeriv ℝ r Y x)
  have hYS : iteratedFDeriv ℝ r W = iteratedFDeriv ℝ r Y := by
    change iteratedFDeriv ℝ r (Y-id) = _
    rw [iteratedFDeriv_sub (contDiff_infty.mp hY r) (contDiff_id : ContDiff ℝ r (id : Space → Space))]
    funext x
    simp only [Pi.sub_apply,iteratedFDeriv_spaceId_eq_zero hr,sub_zero]
  have hE : Continuous E := by
    change Continuous (fun x => EulerLinearDuhamel.jetPostcomposition (E := Space) r (fderiv ℝ v (Y x))
      (iteratedFDeriv ℝ r Y x))
    exact ((EulerLinearDuhamel.jetPostcomposition (E := Space) r).continuous.comp
      ((hv.fderiv_right (m := ∞) (by simp)).continuous.comp hY.continuous)).clm_apply
      (contDiff_infty.mp hY r).continuous_iteratedFDeriv'
  have hDom (x : Space) : ‖E x‖ ≤ L*‖iteratedFDeriv ℝ r W x‖ := by
    rw [hYS]
    exact ((fderiv ℝ v (Y x)).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_right (hv₀ (Y x)) (norm_nonneg _))
  let weightBound : Space → ℝ := L • (fun x => ‖iteratedFDeriv ℝ r W x‖)
  have hMajor : MemLp weightBound 2 μ := hDrep.norm.const_smul L
  have hEm : MemLp E 2 μ :=
    hMajor.mono' hE.aestronglyMeasurable (Eventually.of_forall hDom)
  have hEn : lpNorm E 2 μ ≤ L*B := calc
    _ ≤ lpNorm weightBound 2 μ := lpNorm_mono_real (f := E) (g := weightBound) hMajor hDom
    _ = L*lpNorm (iteratedFDeriv ℝ r W) 2 μ := by
      simp only [weightBound,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hL]
      exact congrArg (fun a : ℝ => L*a) (lpNorm_norm (f := iteratedFDeriv ℝ r W) hDrep.1 2)
    _ ≤ _ := mul_le_mul_of_nonneg_left hDn hL
  have hEq : iteratedFDeriv ℝ r (v ∘ Y) = E+∑ c ∈ P,F c := by
    funext x
    simp only [Pi.add_apply,Finset.sum_apply]
    exact iteratedFDeriv_comp_eq_linear_add_rest (n := r) (x := x) (f := Y) (g := v) (by omega)
      ((contDiff_infty.mp hY r).contDiffAt) ((contDiff_infty.mp hv r).contDiffAt)
  have total := memLp_add_finite_sum_of_bounds (μ := μ) P E F (L*B) Q hEm hEn hTerm
  exact (congrArg (fun expression : Space → (Space [×r]→L[ℝ] Space) =>
    MemLp expression 2 μ ∧ lpNorm expression 2 μ ≤ L*B+(P.card:ℝ)*Q) hEq).mpr total

set_option maxHeartbeats 700000 in
/-- The full composition uses one high norm, either on the transported
field or on the displacement of the change of variables. -/
theorem weightedComposition_iteratedFDeriv_tame {v Y : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hY : ContDiff ℝ ∞ Y) {r : ℕ} (hr : 2 ≤ r)
    {weightExponent R J : ℝ} (hR : 0 < R) (hJ : 1 ≤ J)
    {L U D B : ℝ} (hL : 0 < L) (hU : 1 ≤ U) (hD : 0 ≤ D) (hB : 0 < B)
    (hv₀ : ∀ x, ‖fderiv ℝ v x‖ ≤ L) (hY₀ : ∀ x, ‖fderiv ℝ Y x‖ ≤ U) :
    let W (x : Space) := Y x-x
    let μ := densityMeasure (fun x => (conjugatingWeight weightExponent R x)^2)
    let m := r-1
    let C := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
    let K := 2*(m:ℝ)+|weightExponent|/R
    let P := (Finset.univ : Finset (OrderedFinpartition r)).filter (fun c => 2 ≤ c.length)
    (∀ x, ‖fderiv ℝ W x‖ ≤ U) →
    μ.map Y ≤ ENNReal.ofReal J • μ →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) v) 2 μ ∧ MemLp (iteratedFDeriv ℝ (j+1) W) 2 μ) →
    (∀ j ≤ m, lpNorm (iteratedFDeriv ℝ (j+1) v) 2 μ ≤ D ∧
      lpNorm (iteratedFDeriv ℝ (j+1) W) 2 μ ≤ B) →
    MemLp (iteratedFDeriv ℝ r (v ∘ Y)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ r (v ∘ Y)) 2 μ ≤
        L*B+(P.card:ℝ)*(J^(1/2:ℝ)*C^(r+1)*K^((m:ℝ)^2/2)*U^r)*(D+L*B) := by
  classical
  intro W μ m C K P hW₀ hMeasure h₂ hHigh
  let F (c : OrderedFinpartition r) (x : Space) := c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length v (Y x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
  let N := J^(1/2:ℝ)*C^(r+1)*K^((m:ℝ)^2/2)*U^r
  have hm : 0 < m := by dsimp only [m]; omega
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))) (le_max_left _ _)
  have hK : 1 ≤ K := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [K]
    linarith [div_nonneg (abs_nonneg weightExponent) hR.le]
  have hTerm (c : OrderedFinpartition r) (hc : c ∈ P) :
      MemLp (F c) 2 μ ∧ lpNorm (F c) 2 μ ≤ N*(D+L*B) := by
    have hc' := (Finset.mem_filter.mp hc).2
    let θ := ((c.length-1:ℕ):ℝ)/m
    have hθ₀ : 0 ≤ θ := by dsimp only [θ]; positivity
    have hθ₁ : θ ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hm : (0:ℝ) < m)).2
      exact_mod_cast (show c.length-1 ≤ m from Nat.sub_le_sub_right c.length_le 1)
    have h := completeFlow_weightedPartition_slice_bound (v := v) (Y := Y) (n := r) (r := r)
      (weightExponent := weightExponent) (R := R) (J := J) (L := L) (U := U) (D := D) (B := B) hv hY (by omega : 0 < r) le_rfl hr c hc'
      hR (zero_le_one.trans hJ) hL hU₀ hD hB hv₀ hY₀ hW₀ hMeasure h₂ hHigh
    obtain ⟨hF,hFbd⟩ := h
    simp only [Nat.sub_self,add_zero] at hFbd
    refine ⟨hF,hFbd.trans ?_⟩
    change ((J^(1/2:ℝ))^θ*C^(c.length+1)*K^((m:ℝ)^2/2)*
      L^(1-θ)*U^((c.length:ℝ)-1+θ)*B^(1-θ))*D^θ ≤ _
    exact flowPartition_interpolationCost_le hJ hC hK hU hL hB hD hθ₀ hθ₁ c.length_le
  have hm₁ : m+1 = r := Nat.sub_add_cancel (by omega : 1 ≤ r)
  have hDrep : MemLp (iteratedFDeriv ℝ r W) 2 μ := by
    exact (congrArg (fun j : ℕ => MemLp (iteratedFDeriv ℝ j W) 2 μ) hm₁).mp (h₂ m le_rfl).2
  have hDn : lpNorm (iteratedFDeriv ℝ r W) 2 μ ≤ B := by
    exact (congrArg (fun j : ℕ => lpNorm (iteratedFDeriv ℝ j W) 2 μ ≤ B) hm₁).mp (hHigh m le_rfl).2
  obtain ⟨hMem,hNorm⟩ := lpNorm_flowComposition_of_partition_bounds
    (μ := μ) (r := r) (v := v) (Y := Y) (L := L) (B := B) (Q := N*(D+L*B))
    hr hv hY hL.le hv₀ hDrep hDn hTerm
  exact ⟨hMem,by simpa only [N,mul_assoc] using hNorm⟩

set_option maxHeartbeats 700000 in
theorem weightedScalarComposition_iteratedFDeriv_tame {f : Space → ℝ} {Y : Space → Space}
    (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y) {r : ℕ} (hr : 2 ≤ r)
    {weightExponent R J : ℝ} (hR : 0 < R) (hJ : 1 ≤ J)
    {L U D B : ℝ} (hL : 0 < L) (hU : 1 ≤ U) (hD : 0 ≤ D) (hB : 0 < B)
    (hf₀ : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (hY₀ : ∀ x, ‖fderiv ℝ Y x‖ ≤ U) :
    let W (x : Space) := Y x-x
    let μ := densityMeasure (fun x => (conjugatingWeight weightExponent R x)^2)
    let m := r-1
    let C := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
    let K := 2*(m:ℝ)+|weightExponent|/R
    let P := (Finset.univ : Finset (OrderedFinpartition r)).filter (fun c => 2 ≤ c.length)
    (∀ x, ‖fderiv ℝ W x‖ ≤ U) →
    μ.map Y ≤ ENNReal.ofReal J • μ →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) f) 2 μ ∧ MemLp (iteratedFDeriv ℝ (j+1) W) 2 μ) →
    (∀ j ≤ m, lpNorm (iteratedFDeriv ℝ (j+1) f) 2 μ ≤ D ∧
      lpNorm (iteratedFDeriv ℝ (j+1) W) 2 μ ≤ B) →
    MemLp (iteratedFDeriv ℝ r (f ∘ Y)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ r (f ∘ Y)) 2 μ ≤
        L*B+(P.card:ℝ)*(J^(1/2:ℝ)*C^(r+1)*K^((m:ℝ)^2/2)*U^r)*(D+L*B) := by
  intro W μ m C K P hW₀ hMeasure h₂ hHigh
  let A : ℝ →ₗᵢ[ℝ] Space := LinearIsometry.toSpanSingleton ℝ Space
    (v := axis 0) (by simp [axis,PiLp.norm_single])
  let V := A ∘ f
  have hSmooth {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (A ∘ g) :=
    A.toContinuousLinearMap.contDiff.comp hg
  have hPoint {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ j (A ∘ g) x‖ = ‖iteratedFDeriv ℝ j g x‖ :=
    A.norm_iteratedFDeriv_comp_left ((contDiff_infty.mp hg j).contDiffAt) (i := j) le_rfl
  have hLp {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
      lpNorm (iteratedFDeriv ℝ j (A ∘ g)) 2 μ = lpNorm (iteratedFDeriv ℝ j g) 2 μ := by
    have hEq : (fun x => ‖iteratedFDeriv ℝ j (A ∘ g) x‖) = fun x => ‖iteratedFDeriv ℝ j g x‖ :=
      funext (hPoint hg j)
    rw [← lpNorm_norm (contDiff_infty.mp (hSmooth hg) j).continuous_iteratedFDeriv'.aestronglyMeasurable 2,
      ← lpNorm_norm (contDiff_infty.mp hg j).continuous_iteratedFDeriv'.aestronglyMeasurable 2,hEq]
  have hV₀ (x : Space) : ‖fderiv ℝ V x‖ ≤ L := by
    have he : ‖fderiv ℝ V x‖ = ‖fderiv ℝ f x‖ := by
      simpa only [norm_iteratedFDeriv_one] using hPoint hf 1 x
    exact he.trans_le (hf₀ x)
  have hMem (j : ℕ) (hj : j ≤ m) : MemLp (iteratedFDeriv ℝ (j+1) V) 2 μ :=
    (h₂ j hj).1.congr_norm (contDiff_infty.mp (hSmooth hf) (j+1)).continuous_iteratedFDeriv'.aestronglyMeasurable
      (Eventually.of_forall fun x => (hPoint hf (j+1) x).symm)
  obtain ⟨hV,hBound⟩ := weightedComposition_iteratedFDeriv_tame
    (v := V) (Y := Y) (r := r) (weightExponent := weightExponent) (R := R) (J := J) (L := L) (U := U) (D := D) (B := B) (hSmooth hf)
    hY hr hR hJ hL hU hD hB hV₀ hY₀ hW₀ hMeasure (fun j hj => ⟨hMem j hj,(h₂ j hj).2⟩)
    (fun j hj => ⟨(hLp hf (j+1)).trans_le (hHigh j hj).1,(hHigh j hj).2⟩)
  have hComp : ContDiff ℝ ∞ (f ∘ Y) := hf.comp hY
  change MemLp (iteratedFDeriv ℝ r (A ∘ (f ∘ Y))) 2 μ at hV
  change lpNorm (iteratedFDeriv ℝ r (A ∘ (f ∘ Y))) 2 μ ≤ _ at hBound
  rw [hLp hComp r] at hBound
  exact ⟨hV.congr_norm (contDiff_infty.mp hComp r).continuous_iteratedFDeriv'.aestronglyMeasurable
    (Eventually.of_forall (hPoint hComp r)),hBound⟩

end ChaplyginBlowup.Acoustic
