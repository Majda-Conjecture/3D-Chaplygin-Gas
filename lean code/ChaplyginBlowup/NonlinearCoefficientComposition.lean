import ChaplyginBlowup.OpenAIGeometry.GevreyComposition
import ChaplyginBlowup.SpatialInterpolationProduct
import ChaplyginBlowup.WeightedSpatialInterpolationLimit
import ChaplyginBlowup.CoordinateJetNorm

/-! A smooth function of the actual coefficient fields uses one high
Sobolev norm. Each Faà di Bruno partition uses exactly one full share
of the high norm across its inner factors. The partition estimate
adapts Euler/GevreyCompositionLp.lean from OpenAI's
NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 5000000 in
theorem lpNorm_iteratedFDeriv_countedInterpolation
    {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 ≤ L) (hDw : ∀ i : Fin 3, ∀ x, ‖directional (axis i) w x‖ ≤ L*w x)
    {m : ℕ} (hm : 0 < m) {U V : ℝ} (hU : 0 < U) (hV : 0 ≤ V) :
    let μ := densityMeasure w
    MemLp f ∞ μ → lpNorm f ∞ μ ≤ U →
    (∀ n ≤ m, MemLp (iteratedFDeriv ℝ n f) 2 μ) →
    (∀ n ≤ m, lpNorm (iteratedFDeriv ℝ n f) 2 μ ≤ V) →
    ∀ j ≤ m, let p := spatialInterpolationExponent m j
      MemLp (iteratedFDeriv ℝ j f) p μ ∧
      lpNorm (iteratedFDeriv ℝ j f) p μ ≤
        (3:ℝ)^j*(2*(m:ℝ)+L)^((j:ℝ)*((m:ℝ)-j)/2)*U^(1-(j:ℝ)/m)*V^((j:ℝ)/m) := by
  intro μ hfBoundedLp hfU hf₂ hfV j hj p
  let C := (2*(m:ℝ)+L)^((j:ℝ)*((m:ℝ)-j)/2)*U^(1-(j:ℝ)/m)*V^((j:ℝ)/m)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hV' (l : List (Fin 3)) (hl : l.length ≤ m) :
      eLpNorm (coordinateJet f l) 2 μ ≤ ENNReal.ofReal V := by
    have h := norm_coordinateJet_le_iteratedFDeriv hf l.length l.get
    simp only [List.ofFn_get] at h
    refine (eLpNorm_mono_ae (Eventually.of_forall h)).trans ?_
    rw [← ofReal_lpNorm (hf₂ l.length hl)]
    exact ENNReal.ofReal_le_ofReal (hfV l.length hl)
  have hWord (l : Fin j → Fin 3) :
      eLpNorm (coordinateJet f (List.ofFn l)) p μ ≤ ENNReal.ofReal C :=
    weighted_coordinateJet_interpolation_of_memLp hf hw hw₀ hL hDw hm hU hV hfBoundedLp hfU hf₂ hV'
      hj (by simp)
  have hNorm := eLpNorm_iteratedFDeriv_le_coordinateJets hf j
    (one_le_spatialInterpolationExponent hm hj) μ hWord
  have hNorm' : eLpNorm (iteratedFDeriv ℝ j f) p μ ≤ ENNReal.ofReal ((3:ℝ)^j*C) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
    simpa only [ENNReal.ofReal_ofNat] using hNorm
  have hMem : MemLp (iteratedFDeriv ℝ j f) p μ :=
    ⟨(hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).aestronglyMeasurable,
      hNorm'.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hMem,?_⟩
  rw [← ofReal_lpNorm hMem,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hNorm'
  simpa only [C,mul_assoc] using hNorm'

set_option maxHeartbeats 16600000 in
theorem lpNorm_nonlinearCoefficient_iteratedFDeriv
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (φ : E → F)
    (hφ : ∀ x, ContDiffAt ℝ ∞ φ (f x))
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 ≤ L) (hDw : ∀ i : Fin 3, ∀ x, ‖directional (axis i) w x‖ ≤ L*w x)
    {m : ℕ} (hm : 0 < m) {U V A : ℝ} (hU : 1 ≤ U) (hV : 0 < V) (hA : 0 ≤ A) :
    let μ := densityMeasure w
    MemLp f ∞ μ → lpNorm f ∞ μ ≤ U →
    (∀ n ≤ m, MemLp (iteratedFDeriv ℝ n f) 2 μ) →
    (∀ n ≤ m, lpNorm (iteratedFDeriv ℝ n f) 2 μ ≤ V) →
    (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j φ (f x)‖ ≤ A) →
    MemLp (iteratedFDeriv ℝ m (φ ∘ f)) 2 μ ∧
    lpNorm (iteratedFDeriv ℝ m (φ ∘ f)) 2 μ ≤
      (Fintype.card (OrderedFinpartition m):ℝ)*A*(3:ℝ)^m*(2*(m:ℝ)+L)^((m:ℝ)^2/2)*U^m*V := by
  classical
  intro μ hfBoundedLp hfU hf₂ hfV hOuter
  let K := 2*(m:ℝ)+L
  let C := A*(3:ℝ)^m*K^((m:ℝ)^2/2)*U^m*V
  let F₀ (c : OrderedFinpartition m) (x : Space) := c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length φ (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x)
  have hU₀ := zero_lt_one.trans_le hU
  have hK : 1 ≤ K := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [K]
    linarith
  have hInterp := lpNorm_iteratedFDeriv_countedInterpolation hf hw hw₀ hL hDw hm hU₀ hV.le
    hfBoundedLp hfU hf₂ hfV
  have hTerm (c : OrderedFinpartition m) : MemLp (F₀ c) 2 μ ∧ lpNorm (F₀ c) 2 μ ≤ C := by
    let k := c.partSize
    let p (i : Fin c.length) := spatialInterpolationExponent m (k i)
    let α (i : Fin c.length) := (k i:ℝ)/m
    let G (i : Fin c.length) (x : Space) := ‖iteratedFDeriv ℝ (k i) f x‖
    let D := iteratedFDeriv ℝ c.length φ ∘ f
    have hCount : ∑ i : Fin c.length, k i = m := EulerGevreyComposition.sum_partSize c
    have hG (i : Fin c.length) : MemLp (G i) (p i) μ := (hInterp (k i) (c.partSize_le i)).1.norm
    have hD : Continuous D := continuous_iff_continuousAt.mpr fun x =>
      ((hφ x).continuousAt_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl c.length)).comp
        hf.continuous.continuousAt
    have hFm : AEStronglyMeasurable (F₀ c) μ := by
      have hJ : Continuous (fun x i => iteratedFDeriv ℝ (k i) f x) :=
        continuous_pi fun i => hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k i))
      exact ((c.compAlongOrderedFinpartitionL ℝ Space E F).continuous_uncurry_of_multilinear.comp
        (hD.prodMk hJ)).aestronglyMeasurable
    have hNorm : eLpNorm (F₀ c) 2 μ ≤ ENNReal.ofReal A*∏ i : Fin c.length, eLpNorm (G i) (p i) μ := by
      calc
        _ ≤ eLpNorm (A • ∏ i : Fin c.length, G i) 2 μ := by
          apply eLpNorm_mono_ae_real
          exact Eventually.of_forall fun x => by
            simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_apply]
            calc
              ‖F₀ c x‖ ≤ ‖iteratedFDeriv ℝ c.length φ (f x)‖ * ∏ i, G i x :=
                c.norm_compAlongOrderedFinpartition_le (iteratedFDeriv ℝ c.length φ (f x))
                  (fun i => iteratedFDeriv ℝ (c.partSize i) f x)
              _ ≤ _ := mul_le_mul_of_nonneg_right (hOuter c.length c.length_le x)
                (prod_nonneg fun _ _ => norm_nonneg _)
        _ ≤ _ := by
          rw [eLpNorm_const_smul,Real.enorm_of_nonneg hA]
          exact mul_le_mul_right
            (weighted_interpolationProduct_le univ G μ hm k hCount (fun i _ => hG i)) _
    have hFin : ENNReal.ofReal A*(∏ i : Fin c.length, eLpNorm (G i) (p i) μ) < (⊤:ℝ≥0∞) :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top (fun i _ => (hG i).eLpNorm_lt_top))
    have hMem : MemLp (F₀ c) 2 μ := ⟨hFm,hNorm.trans_lt hFin⟩
    have hLp := ENNReal.toReal_mono hFin.ne hNorm
    rw [toReal_eLpNorm hFm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hA,ENNReal.toReal_prod] at hLp
    have hIf (i : Fin c.length) :
        (eLpNorm (G i) (p i) μ).toReal ≤
          (3:ℝ)^(k i)*K^((k i:ℝ)*((m:ℝ)-k i)/2)*(U^(1-α i)*V^(α i)) := by
      dsimp only [G]
      rw [eLpNorm_norm,toReal_eLpNorm (hInterp (k i) (c.partSize_le i)).1.1]
      simpa only [K,α,mul_assoc] using (hInterp (k i) (c.partSize_le i)).2
    have hSum : ∑ i : Fin c.length, α i = 1 := by
      have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp only [α,← sum_div,← Nat.cast_sum,hCount,div_self hm']
    have hLow : (∑ i : Fin c.length, (1-α i)) = (c.length:ℝ)-1 := by
      simp only [sum_sub_distrib,hSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hPowers : (∏ i : Fin c.length, U^(1-α i)*V^(α i)) = U^((c.length:ℝ)-1)*V := by
      rw [prod_mul_distrib,← Real.rpow_sum_of_pos hU₀,← Real.rpow_sum_of_pos hV,hLow,hSum,Real.rpow_one]
    have hCost := prod_countedInterpolationCost_le (univ : Finset (Fin c.length)) k hCount hK
    have hU₁ : U^((c.length:ℝ)-1) ≤ U^m := by
      rw [← Real.rpow_natCast]
      have hLen : (c.length:ℝ) ≤ m := by exact_mod_cast c.length_le
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    refine ⟨hMem,hLp.trans ?_⟩
    calc
      _ ≤ A*∏ i : Fin c.length,
          (3:ℝ)^(k i)*K^((k i:ℝ)*((m:ℝ)-k i)/2)*(U^(1-α i)*V^(α i)) :=
        mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
          (fun i _ => hIf i)) hA
      _ = (A*(3:ℝ)^m)*(∏ i : Fin c.length, K^((k i:ℝ)*((m:ℝ)-k i)/2))*
          (U^((c.length:ℝ)-1)*V) := by
        rw [prod_mul_distrib,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hCount,hPowers]
        ring
      _ ≤ (A*(3:ℝ)^m)*K^((m:ℝ)^2/2)*(U^m*V) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCost (by positivity))
          (mul_le_mul_of_nonneg_right hU₁ hV.le) (by positivity) (by positivity)
      _ = C := by dsimp only [C]; ring
  have he : iteratedFDeriv ℝ m (φ ∘ f) = ∑ c : OrderedFinpartition m, F₀ c := by
    funext x
    rw [Finset.sum_apply]
    exact iteratedFDeriv_comp (hφ x) hf.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  rw [he]
  refine ⟨memLp_finsetSum' _ (fun c _ => (hTerm c).1),?_⟩
  calc
    _ ≤ ∑ c : OrderedFinpartition m, lpNorm (F₀ c) 2 μ :=
      lpNorm_sum_le (fun c _ => (hTerm c).1) (by norm_num)
    _ ≤ ∑ _ : OrderedFinpartition m, C := sum_le_sum fun c _ => (hTerm c).2
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,C,K,mul_assoc]

end ChaplyginBlowup.Sobolev
