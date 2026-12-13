import ChaplyginBlowup.WeightedSpatialInterpolationLimit
import ChaplyginBlowup.ConjugatingWeightInterpolation
import ChaplyginBlowup.SpatialOperatorEntries

/-! Put the genuine gradient in the Euclidean space of its entries to
use the weighted interpolation estimate. Restoring the operator norm
costs a fixed matrix constant and the finite coordinate sum. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev

set_option maxHeartbeats 6300000 in
theorem flowGradient_entries_memLp_of_displacement {f : Space → Space}
    (hf : ContDiff ℝ ∞ f) (μ : Measure Space) (n : ℕ)
    (hn : MemLp (iteratedFDeriv ℝ (n+1) f) 2 μ) :
    let L := spatialOperatorEntries
    let g := L ∘ fderiv ℝ f
    MemLp (iteratedFDeriv ℝ n g) 2 μ ∧
      ∀ l : List (Fin 3), l.length = n →
        eLpNorm (coordinateJet g l) 2 μ ≤
          ENNReal.ofReal ‖L‖*eLpNorm (iteratedFDeriv ℝ (n+1) f) 2 μ := by
  intro L g
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ g := L.contDiff.comp hD
  have hPt (x : Space) :
      ‖iteratedFDeriv ℝ n g x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (n+1) f x‖ := by
    rw [show g = L ∘ fderiv ℝ f from rfl,L.iteratedFDeriv_comp_left ((contDiff_infty.mp hD n).contDiffAt) (i := n) le_rfl,
      ← norm_iteratedFDeriv_fderiv]
    exact L.norm_compContinuousMultilinearMap_le _
  have hNorm : eLpNorm (iteratedFDeriv ℝ n g) 2 μ ≤
      ENNReal.ofReal ‖L‖*eLpNorm (iteratedFDeriv ℝ (n+1) f) 2 μ := by
    calc
      _ ≤ eLpNorm (‖L‖ • fun x => ‖iteratedFDeriv ℝ (n+1) f x‖) 2 μ :=
        eLpNorm_mono_ae_real (Eventually.of_forall hPt)
      _ = _ := by rw [eLpNorm_const_smul,Real.enorm_of_nonneg (norm_nonneg L),eLpNorm_norm]
  refine ⟨⟨((contDiff_infty.mp hg n).continuous_iteratedFDeriv').aestronglyMeasurable,
    hNorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn.eLpNorm_lt_top)⟩,?_⟩
  intro l hl
  subst n
  have hWord := norm_coordinateJet_le_iteratedFDeriv hg l.length (List.get l)
  simp only [List.ofFn_get] at hWord
  exact (eLpNorm_mono_ae (Eventually.of_forall hWord)).trans hNorm

set_option maxHeartbeats 8100000 in
theorem eLpNorm_flowGradient_interpolation {f : Space → Space}
    (hf : ContDiff ℝ ∞ f)
    {a R : ℝ} (hR : 0 < R) {m k n : ℕ} (hm : 0 < m) (hk : k ≤ m) (hn : n ≤ k)
    {U V : ℝ} (hU : 0 < U) (hV : 0 ≤ V) :
    let g := spatialOperatorEntries ∘ fderiv ℝ f
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let p := spatialInterpolationExponent m k
    MemLp g ∞ μ →
    lpNorm g ∞ μ ≤ U →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j g) 2 μ) →
    (∀ l : List (Fin 3), l.length ≤ m → eLpNorm (coordinateJet g l) 2 μ ≤ ENNReal.ofReal V) →
    eLpNorm (iteratedFDeriv ℝ (n+1) f) p μ ≤ ENNReal.ofReal
      (‖spatialMatrixAction‖*(3:ℝ)^n*
        ((2*(m:ℝ)+|a|/R)^((k:ℝ)*((m:ℝ)-k)/2)*U^(1-(k:ℝ)/m)*V^((k:ℝ)/m))) := by
  intro g μ p hgBoundedLp hLow hg₂ hHigh
  let L := spatialMatrixAction
  let A := (2*(m:ℝ)+|a|/R)^((k:ℝ)*((m:ℝ)-k)/2)*U^(1-(k:ℝ)/m)*V^((k:ℝ)/m)
  have hDer : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ g := spatialOperatorEntries.contDiff.comp hDer
  let w (x : Space) := (conjugatingWeight a R x)^2
  have hw : ContDiff ℝ 1 w := ((conjugatingWeight_contDiff a R).pow 2).of_le (by simp)
  have hw₀ (x : Space) : 0 ≤ w x := sq_nonneg _
  have hDw (i : Fin 3) (x : Space) : ‖directional (axis i) w x‖ ≤ (|a|/R)*w x := by
    simpa only [show ‖axis i‖ = 1 by simp [axis,PiLp.norm_single],mul_one] using
      conjugatingWeight_sq_directional_le a hR (axis i) x
  have hWord (w : Fin n → Fin 3) : eLpNorm (coordinateJet g (List.ofFn w)) p μ ≤ ENNReal.ofReal A := by
    have hl : (List.ofFn w).length ≤ k := by simpa only [List.length_ofFn] using hn
    exact weighted_coordinateJet_interpolation_of_memLp hg hw hw₀
      (div_nonneg (abs_nonneg a) hR.le) hDw hm hU hV hgBoundedLp hLow hg₂ hHigh hk hl
  have hLp := eLpNorm_iteratedFDeriv_le_coordinateJets hg n (one_le_spatialInterpolationExponent hm hk) μ hWord
  have hId : fderiv ℝ f = L ∘ g := funext fun x =>
    ContinuousLinearMap.ext fun y => (spatialMatrixAction_entries_apply (fderiv ℝ f x) y).symm
  have hPt (x : Space) : ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ ‖L‖*‖iteratedFDeriv ℝ n g x‖ := by
    rw [← norm_iteratedFDeriv_fderiv,hId,L.iteratedFDeriv_comp_left ((contDiff_infty.mp hg n).contDiffAt) (i := n) le_rfl]
    exact L.norm_compContinuousMultilinearMap_le _
  have hN : 0 ≤ A := by dsimp only [A]; positivity
  calc
    _ ≤ eLpNorm (‖L‖ • fun x => ‖iteratedFDeriv ℝ n g x‖) p μ := by
      apply eLpNorm_mono_ae_real
      exact Eventually.of_forall hPt
    _ = ENNReal.ofReal ‖L‖*eLpNorm (iteratedFDeriv ℝ n g) p μ := by
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg (norm_nonneg L),eLpNorm_norm]
    _ ≤ ENNReal.ofReal ‖L‖*((3:ℝ≥0∞)^n*ENNReal.ofReal A) := mul_le_mul' le_rfl hLp
    _ = _ := by
      change ENNReal.ofReal ‖L‖*((3:ℝ≥0∞)^n*ENNReal.ofReal A) =
        ENNReal.ofReal (‖L‖*(3:ℝ)^n*A)
      have hThree : ENNReal.ofReal (3:ℝ) = (3:ℝ≥0∞) := by norm_num
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ‖L‖*(3:ℝ)^n),ENNReal.ofReal_mul (norm_nonneg L),
        ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),hThree,mul_assoc]

set_option maxHeartbeats 9400000 in
/-- Counted interpolation for genuine gradient derivatives, expressed
directly in the operator norms of the original field. -/
theorem lpNorm_flowGradient_interpolation {f : Space → Space}
    (hf : ContDiff ℝ ∞ f) {a R : ℝ} (hR : 0 < R)
    {m k n : ℕ} (hm : 0 < m) (hk : k ≤ m) (hn : n ≤ k)
    {U V : ℝ} (hU : 0 < U) (hV : 0 ≤ V) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let p := spatialInterpolationExponent m k
    let C := max 1 ‖spatialOperatorEntries‖
    MemLp (fderiv ℝ f) ∞ μ →
    lpNorm (fderiv ℝ f) ∞ μ ≤ U →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) f) 2 μ) →
    (∀ j ≤ m, lpNorm (iteratedFDeriv ℝ (j+1) f) 2 μ ≤ V) →
    MemLp (iteratedFDeriv ℝ (n+1) f) p μ ∧
      lpNorm (iteratedFDeriv ℝ (n+1) f) p μ ≤ ‖spatialMatrixAction‖*(3:ℝ)^n*
        ((2*(m:ℝ)+|a|/R)^((k:ℝ)*((m:ℝ)-k)/2)*(C*U)^(1-(k:ℝ)/m)*(C*V)^((k:ℝ)/m)) := by
  intro μ p C h₀ hLow h₂ hHigh
  let L := spatialOperatorEntries
  let g := L ∘ fderiv ℝ f
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hLC : ‖L‖ ≤ C := le_max_right _ _
  have hG₀ : MemLp g ∞ μ := L.comp_memLp' h₀
  have hgLo : lpNorm g ∞ μ ≤ C*U := by
    have hL : MemLp (C • fun x => ‖fderiv ℝ f x‖) ∞ μ := h₀.norm.const_smul C
    calc
      _ ≤ lpNorm (C • fun x => ‖fderiv ℝ f x‖) ∞ μ := by
        apply lpNorm_mono_real hL
        intro x
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg _))
      _ = C*lpNorm (fderiv ℝ f) ∞ μ := by
        rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC.le,lpNorm_norm h₀.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLow hC.le
  have hg₂ (j : ℕ) (hj : j ≤ m) : MemLp (iteratedFDeriv ℝ j g) 2 μ :=
    (flowGradient_entries_memLp_of_displacement hf μ j (h₂ j hj)).1
  have hgHi (s : List (Fin 3)) (hs : s.length ≤ m) :
      eLpNorm (coordinateJet g s) 2 μ ≤ ENNReal.ofReal (C*V) := by
    have h := (flowGradient_entries_memLp_of_displacement hf μ s.length (h₂ s.length hs)).2 s rfl
    change _ ≤ ENNReal.ofReal ‖L‖*eLpNorm (iteratedFDeriv ℝ (s.length+1) f) 2 μ at h
    rw [← ofReal_lpNorm (h₂ s.length hs)] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hLC) (ENNReal.ofReal_le_ofReal (hHigh s.length hs))
  have h := eLpNorm_flowGradient_interpolation hf hR hm hk hn
    (mul_pos hC hU) (mul_nonneg hC.le hV) hG₀ hgLo hg₂ hgHi
  let B := ‖spatialMatrixAction‖*(3:ℝ)^n*
    ((2*(m:ℝ)+|a|/R)^((k:ℝ)*((m:ℝ)-k)/2)*(C*U)^(1-(k:ℝ)/m)*(C*V)^((k:ℝ)/m))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hMem : MemLp (iteratedFDeriv ℝ (n+1) f) p μ :=
    ⟨((contDiff_infty.mp hf (n+1)).continuous_iteratedFDeriv').aestronglyMeasurable,
      h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hMem,?_⟩
  rw [← ofReal_lpNorm hMem] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

set_option maxHeartbeats 7900000 in
/-- The same constant works for every derivative order up to the
interpolation budget. Matrix coordinate factors are absorbed in both
endpoints of the interpolation inequality. -/
theorem lpNorm_flowGradient_interpolation_uniform {f : Space → Space}
    (hf : ContDiff ℝ ∞ f) {a R : ℝ} (hR : 0 < R)
    {m k n : ℕ} (hm : 0 < m) (hk : k ≤ m) (hn : n ≤ k)
    {U V : ℝ} (hU : 0 < U) (hV : 0 ≤ V) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let p := spatialInterpolationExponent m k
    let C := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
    let θ := (k:ℝ)/m
    MemLp (fderiv ℝ f) ∞ μ →
    lpNorm (fderiv ℝ f) ∞ μ ≤ U →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) f) 2 μ) →
    (∀ j ≤ m, lpNorm (iteratedFDeriv ℝ (j+1) f) 2 μ ≤ V) →
    MemLp (iteratedFDeriv ℝ (n+1) f) p μ ∧
      lpNorm (iteratedFDeriv ℝ (n+1) f) p μ ≤
        (2*(m:ℝ)+|a|/R)^((k:ℝ)*((m:ℝ)-k)/2)*((C*U)^(1-θ)*(C*V)^θ) := by
  intro μ p C θ h₀ hLow h₂ hHigh
  let B := max 1 ‖spatialOperatorEntries‖
  let D := max 1 ‖spatialMatrixAction‖*(3:ℝ)^m
  let W := (2*(m:ℝ)+|a|/R)^((k:ℝ)*((m:ℝ)-k)/2)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hC : C = D*B := rfl
  have ht₀ : 0 ≤ θ := by dsimp only [θ]; positivity
  have ht₁ : θ ≤ 1 := (div_le_one₀ (by exact_mod_cast hm)).mpr (by exact_mod_cast hk)
  have hFactor : ‖spatialMatrixAction‖*(3:ℝ)^n ≤ D := mul_le_mul
    (le_max_right _ _) (pow_le_pow_right₀ (by norm_num) (hn.trans hk))
    (by positivity) (zero_le_one.trans (le_max_left _ _))
  obtain ⟨hMem,hBound⟩ := lpNorm_flowGradient_interpolation hf hR hm hk hn hU hV h₀ hLow h₂ hHigh
  refine ⟨hMem,hBound.trans ?_⟩
  change ‖spatialMatrixAction‖*(3:ℝ)^n*(W*(B*U)^(1-θ)*(B*V)^θ) ≤
    W*((C*U)^(1-θ)*(C*V)^θ)
  calc
    _ ≤ D*(W*(B*U)^(1-θ)*(B*V)^θ) :=
      mul_le_mul_of_nonneg_right hFactor (by dsimp only [W]; positivity)
    _ = W*((D^(1-θ)*D^θ)*((B*U)^(1-θ)*(B*V)^θ)) := by
      rw [← Real.rpow_add_of_nonneg hD (sub_nonneg.mpr ht₁) ht₀,sub_add_cancel,Real.rpow_one]
      ring
    _ = _ := by
      rw [hC,mul_assoc D B U,mul_assoc D B V,Real.mul_rpow hD (mul_nonneg hB hU.le),
        Real.mul_rpow hD (mul_nonneg hB hV)]
      ring

end ChaplyginBlowup.Acoustic
