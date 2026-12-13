import ChaplyginBlowup.FlowVariationalPartition
import ChaplyginBlowup.SpatialInterpolationProduct

/-! Estimate one actual term of the flow variation with a single
interpolation budget across all its factors. This uses the partition
term estimate from OpenAI's GevreyJetCompositionLp.lean, with varying
spatial integrability on the inner factors. -/

noncomputable section

open Finset Filter MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open Sobolev

set_option maxHeartbeats 6500000 in
/-- The remainder term in the differentiated flow is in the weighted
space controlled by the different Hölder exponents of its factors. -/
theorem eLpNorm_flowPartition_le {g Y : Space → Space} {n r : ℕ}
    (hn : 0 < n) (hr : n ≤ r) (hr₂ : 2 ≤ r)
    (c : OrderedFinpartition n) (μ : Measure Space)
    (hG : MemLp (fun x => iteratedFDeriv ℝ c.length g (Y x))
      (spatialInterpolationExponent (r-1) (c.length-1+(r-n))) μ)
    (hY : ∀ i : Fin c.length, MemLp (iteratedFDeriv ℝ (c.partSize i) Y)
      (spatialInterpolationExponent (r-1) (c.partSize i-1)) μ) :
    eLpNorm (fun x =>
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (Y x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)) 2 μ ≤
      eLpNorm (fun x => iteratedFDeriv ℝ c.length g (Y x))
        (spatialInterpolationExponent (r-1) (c.length-1+(r-n))) μ*
      ∏ i : Fin c.length, eLpNorm (iteratedFDeriv ℝ (c.partSize i) Y)
        (spatialInterpolationExponent (r-1) (c.partSize i-1)) μ := by
  let I := (univ : Finset (Option (Fin c.length)))
  let order : Option (Fin c.length) → ℕ
    | none => c.length-1+(r-n)
    | some i => c.partSize i-1
  let f : Option (Fin c.length) → Space → ℝ
    | none => fun x => ‖iteratedFDeriv ℝ c.length g (Y x)‖
    | some i => fun x => ‖iteratedFDeriv ℝ (c.partSize i) Y x‖
  have hSum : ∑ i ∈ I, order i = r-1 := by
    simpa only [I,Fintype.sum_option,order] using flowPartition_derivative_count hn hr c
  have hMem (i : Option (Fin c.length)) :
      MemLp (f i) (spatialInterpolationExponent (r-1) (order i)) μ := by
    cases i with
    | none => exact hG.norm
    | some i => exact (hY i).norm
  have hProduct := weighted_interpolationProduct_le I f μ (by omega : 0 < r-1) order hSum
    (fun i _ => hMem i)
  refine (eLpNorm_mono_ae_real (Eventually.of_forall fun x => ?_)).trans (hProduct.trans_eq ?_)
  · simpa only [I,prod_apply,Fintype.prod_option,f] using c.norm_compAlongOrderedFinpartition_le
      (iteratedFDeriv ℝ c.length g (Y x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
  · simp only [I,Fintype.prod_option,f,order,eLpNorm_norm]

set_option maxHeartbeats 7400000 in
theorem lpNorm_flowPartition_le {g Y : Space → Space} {n r : ℕ}
    (hn : 0 < n) (hr : n ≤ r) (hr₂ : 2 ≤ r)
    (c : OrderedFinpartition n) (μ : Measure Space) :
    let F (x : Space) := c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length g (Y x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
    let G (x : Space) := iteratedFDeriv ℝ c.length g (Y x)
    let p := spatialInterpolationExponent (r-1) (c.length-1+(r-n))
    let q (i : Fin c.length) := spatialInterpolationExponent (r-1) (c.partSize i-1)
    AEStronglyMeasurable F μ → MemLp G p μ →
    (∀ i : Fin c.length, MemLp (iteratedFDeriv ℝ (c.partSize i) Y) (q i) μ) →
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤
      lpNorm G p μ*∏ i : Fin c.length, lpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (q i) μ := by
  intro F G p q hF hG hY
  have hE : eLpNorm F 2 μ ≤ eLpNorm G p μ*
      ∏ i : Fin c.length, eLpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (q i) μ :=
    eLpNorm_flowPartition_le hn hr hr₂ c μ hG hY
  have hTop : eLpNorm G p μ*
      (∏ i : Fin c.length, eLpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (q i) μ) < (⊤ : ℝ≥0∞) :=
    ENNReal.mul_lt_top hG.eLpNorm_lt_top
    (ENNReal.prod_lt_top (fun i _ => (hY i).eLpNorm_lt_top))
  refine ⟨⟨hF,hE.trans_lt hTop⟩,?_⟩
  have h := ENNReal.toReal_mono hTop.ne hE
  rw [ENNReal.toReal_mul,ENNReal.toReal_prod] at h
  simp_rw [toReal_eLpNorm hF,toReal_eLpNorm hG.1,
    fun i => toReal_eLpNorm (hY i).1] at h
  exact h

set_option maxHeartbeats 9500000 in
/-- Collect the interpolation constants from the actual factors of
one differentiated flow term. The outer source consumes the power θ,
and the higher flow norm consumes the complementary power. -/
theorem lpNorm_flowPartition_le_counted {g Y : Space → Space} {n r : ℕ}
    (hn : 0 < n) (hr : n ≤ r) (hr₂ : 2 ≤ r)
    (c : OrderedFinpartition n) (hc : 2 ≤ c.length) (μ : Measure Space)
    {C U V A : ℝ} (hC : 1 ≤ C) (hU : 0 < U) (hV : 0 < V) (hA : 0 ≤ A) :
    let m := r-1
    let a := c.length-1+(r-n)
    let b (i : Fin c.length) := c.partSize i-1
    let θ := (a:ℝ)/(m:ℝ)
    let α (i : Fin c.length) := (b i:ℝ)/(m:ℝ)
    let cost (k : ℕ) := C^((k:ℝ)*((m:ℝ)-k)/2)
    let F (x : Space) := c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length g (Y x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
    let G (x : Space) := iteratedFDeriv ℝ c.length g (Y x)
    let p := spatialInterpolationExponent m a
    let q (i : Fin c.length) := spatialInterpolationExponent m (b i)
    AEStronglyMeasurable F μ → MemLp G p μ →
    (∀ i : Fin c.length, MemLp (iteratedFDeriv ℝ (c.partSize i) Y) (q i) μ) →
    lpNorm G p μ ≤ A*cost a →
    (∀ i, lpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (q i) μ ≤
      cost (b i)*(U^(1-α i)*V^(α i))) →
    MemLp F 2 μ ∧
      lpNorm F 2 μ ≤ A*C^((m:ℝ)^2/2)*(U^((c.length:ℝ)-1+θ)*V^(1-θ)) := by
  intro m a b θ α cost F G p q hF hG hY hGbound hYbound
  have hPart := lpNorm_flowPartition_le hn hr hr₂ c μ hF hG hY
  let order : Option (Fin c.length) → ℕ
    | none => a
    | some i => b i
  have hCount : ∑ i : Option (Fin c.length), order i = m := by
    simpa only [Fintype.sum_option,order,a,b,m] using flowPartition_derivative_count hn hr c
  have hCost : cost a*(∏ i, cost (b i)) ≤ C^((m:ℝ)^2/2) := by
    have h := prod_countedInterpolationCost_le (univ : Finset (Option (Fin c.length))) order hCount hC
    simpa only [Fintype.prod_option,order,cost] using h
  let POW := U^((c.length:ℝ)-1+θ)*V^(1-θ)
  have hPow : (∏ i : Fin c.length, U^(1-α i)*V^(α i)) = POW :=
    flowPartition_product_of_norm_powers hn hr hr₂ c hc hU hV
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hPOW : 0 ≤ POW := mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hV.le _)
  have hB : 0 ≤ A*cost a := mul_nonneg hA (Real.rpow_nonneg h0 _)
  refine ⟨hPart.1,hPart.2.trans ?_⟩
  calc
    _ ≤ (A*cost a)*(∏ i : Fin c.length, cost (b i)*(U^(1-α i)*V^(α i))) :=
      mul_le_mul hGbound (prod_le_prod (fun _ _ => lpNorm_nonneg) (fun i _ => hYbound i))
        (prod_nonneg fun _ _ => lpNorm_nonneg) hB
    _ = (A*(cost a*∏ i, cost (b i)))*POW := by rw [prod_mul_distrib,hPow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hA) hPOW

set_option maxHeartbeats 7900000 in
theorem eLpNorm_flowRemainder_le {g Y : Space → Space} {n r : ℕ}
    (hn : 0 < n) (hr : n ≤ r) (hr₂ : 2 ≤ r) (μ : Measure Space) :
    let F (c : OrderedFinpartition n) (x : Space) :=
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (Y x))
        (fun i => iteratedFDeriv ℝ (c.partSize i) Y x)
    let G (c : OrderedFinpartition n) := fun x => iteratedFDeriv ℝ c.length g (Y x)
    let P (c : OrderedFinpartition n) := spatialInterpolationExponent (r-1) (c.length-1+(r-n))
    let Q (c : OrderedFinpartition n) (i : Fin c.length) :=
      spatialInterpolationExponent (r-1) (c.partSize i-1)
    let I := (univ : Finset (OrderedFinpartition n)).filter (fun c => 2 ≤ c.length)
    (∀ c ∈ I, AEStronglyMeasurable (F c) μ) →
    (∀ c ∈ I, MemLp (G c) (P c) μ) →
    (∀ c ∈ I, ∀ i : Fin c.length, MemLp (iteratedFDeriv ℝ (c.partSize i) Y) (Q c i) μ) →
    MemLp (fun x => ∑ c ∈ I, F c x) 2 μ ∧
      eLpNorm (fun x => ∑ c ∈ I, F c x) 2 μ ≤
        ∑ c ∈ I, eLpNorm (G c) (P c) μ*
          ∏ i : Fin c.length, eLpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (Q c i) μ := by
  classical
  intro F G P Q I hM hG hY
  have hOne (c : OrderedFinpartition n) (hc : c ∈ I) :
      eLpNorm (F c) 2 μ ≤ eLpNorm (G c) (P c) μ*
        ∏ i : Fin c.length, eLpNorm (iteratedFDeriv ℝ (c.partSize i) Y) (Q c i) μ :=
    eLpNorm_flowPartition_le hn hr hr₂ c μ (hG c hc) (hY c hc)
  have hLp (c : OrderedFinpartition n) (hc : c ∈ I) : MemLp (F c) 2 μ := by
    refine ⟨hM c hc,(hOne c hc).trans_lt (ENNReal.mul_lt_top (hG c hc).2 ?_)⟩
    exact ENNReal.prod_lt_top (fun i _ => (hY c hc i).eLpNorm_lt_top)
  have hEq : (fun x => ∑ c ∈ I, F c x) = ∑ c ∈ I, F c := by
    funext x
    rw [Finset.sum_apply]
  refine ⟨memLp_finsetSum _ hLp,?_⟩
  rw [hEq]
  exact (eLpNorm_sum_le hM (by norm_num)).trans (sum_le_sum hOne)

end ChaplyginBlowup.Acoustic
