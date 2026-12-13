import ChaplyginBlowup.WeightedSpatialInterpolationLimit
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.WeakSobolevCommutatorSum
import ChaplyginBlowup.SymmetricSlabJetEvolution
import Mathlib.Analysis.MeanInequalities

/-! The Hölder step in the manuscript's sharp spatial commutator.
Use this with f a first derivative of a coefficient and g the field.
For j derivatives, the two remaining orders add to n = j - 1. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Sobolev

private theorem unweighted_word_interpolation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) {n : ℕ} (hn : 0 < n) {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hTopField : MemLp f ∞ (volume : Measure Space))
    (hLow : lpNorm f ∞ volume ≤ A) (h₂ : ∀ k ≤ n, MemLp (iteratedFDeriv ℝ k f) 2 volume)
    (hHigh : ∀ l : List (Fin 3), l.length ≤ n → eLpNorm (coordinateJet f l) 2 volume ≤ ENNReal.ofReal B)
    (l : List (Fin 3)) (hl : l.length ≤ n) :
    let p := spatialInterpolationExponent n l.length
    MemLp (coordinateJet f l) p volume ∧
      eLpNorm (coordinateJet f l) p volume ≤ ENNReal.ofReal
        ((2*(n:ℝ))^((l.length:ℝ)*((n:ℝ)-l.length)/2)*A^(1-(l.length:ℝ)/n)*B^((l.length:ℝ)/n)) := by
  intro p
  let w : Space → ℝ := fun _ => 1
  have hμ : densityMeasure w = (volume : Measure Space) := by
    change (volume : Measure Space).withDensity (fun _ => ENNReal.ofReal (1:ℝ)) = _
    simp only [ENNReal.ofReal_one]
    exact withDensity_one
  have hD (i : Fin 3) (x : Space) : ‖directional (axis i) w x‖ ≤ (0:ℝ)*w x := by
    simp [w,directional]
  have hBound := weighted_coordinateJet_interpolation_of_memLp hf (w := w) contDiff_const
    (fun _ => zero_le_one) le_rfl hD hn hA hB (hμ.symm ▸ hTopField) (hμ.symm ▸ hLow)
    (hμ.symm ▸ h₂) (hμ.symm ▸ hHigh) hl (l := l) le_rfl
  rw [hμ,add_zero] at hBound
  have hC : Continuous (coordinateJet f l) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuous
  exact ⟨⟨hC.aestronglyMeasurable,hBound.trans_lt ENNReal.ofReal_lt_top⟩,hBound⟩

private theorem complementary_endpoint_product {A B C D θ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (A^(1-θ)*B^θ)*(C^θ*D^(1-θ)) ≤ A*D+B*C := by
  have hAD := mul_nonneg hA hD
  have hBC := mul_nonneg hB hC
  calc
    _ = (A*D)^(1-θ)*(B*C)^θ := by rw [Real.mul_rpow hA hD,Real.mul_rpow hB hC]; ring
    _ ≤ (1-θ)*(A*D)+θ*(B*C) :=
      Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ') hθ hAD hBC (by ring)
    _ ≤ A*D+B*C := by
      simpa only [one_mul] using add_le_add
        (mul_le_mul_of_nonneg_right (show 1-θ ≤ 1 by linarith) hAD)
        (mul_le_mul_of_nonneg_right hθ' hBC)

/-- At every split, including either endpoint, keep the high coefficient
times the undifferentiated field and the low coefficient times the high field.
For a coefficient entry A, apply the theorem to f = ∂ᵢ A. -/
theorem sharp_commutator_smooth_wordProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Space → ℝ} {g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n : ℕ} (hn : 0 < n) {A B C D : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 < C) (hD : 0 ≤ D)
    (hfTop : MemLp f ∞ (volume : Measure Space)) (hgTop : MemLp g ∞ (volume : Measure Space))
    (hfLow : lpNorm f ∞ volume ≤ A) (hgLow : lpNorm g ∞ volume ≤ C)
    (hf₂ : ∀ k ≤ n, MemLp (iteratedFDeriv ℝ k f) 2 volume)
    (hg₂ : ∀ k ≤ n, MemLp (iteratedFDeriv ℝ k g) 2 volume)
    (hfHigh : ∀ l : List (Fin 3), l.length ≤ n → eLpNorm (coordinateJet f l) 2 volume ≤ ENNReal.ofReal B)
    (hgHigh : ∀ l : List (Fin 3), l.length ≤ n → eLpNorm (coordinateJet g l) 2 volume ≤ ENNReal.ofReal D)
    (r s : List (Fin 3)) (hrs : r.length+s.length = n) :
    let H := fun x => coordinateJet f r x • coordinateJet g s x
    MemLp H 2 volume ∧ eLpNorm H 2 volume ≤
      ENNReal.ofReal ((2*(n:ℝ))^((n:ℝ)^2)*(A*D+B*C)) := by
  intro H
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : (r.length:ℝ)+s.length = n := by exact_mod_cast hrs
  let θ := (r.length:ℝ)/(n:ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast (show r.length ≤ n by omega))
  have hs : (s.length:ℝ)/(n:ℝ) = 1-θ := by
    dsimp [θ]
    field_simp [hn'.ne']
    linarith
  have hc (k : ℕ) : 0 ≤ (2*(n:ℝ))^((k:ℝ)*((n:ℝ)-k)/2) :=
    Real.rpow_nonneg (by positivity) _
  have hK : 1 ≤ 2*(n:ℝ) := by
    have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hCost : (2*(n:ℝ))^((r.length:ℝ)*((n:ℝ)-r.length)/2)*
      (2*(n:ℝ))^((s.length:ℝ)*((n:ℝ)-s.length)/2) ≤ (2*(n:ℝ))^((n:ℝ)^2) := by
    rw [← Real.rpow_add (by positivity : 0 < 2*(n:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le hK
    rw [← hsum]
    nlinarith [sq_nonneg (r.length:ℝ),sq_nonneg (s.length:ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r.length) (Nat.cast_nonneg (α := ℝ) s.length)]
  have hEx : ENNReal.HolderTriple (spatialInterpolationExponent n r.length)
      (spatialInterpolationExponent n s.length) 2 := ⟨by
    simp only [spatialInterpolationExponent,inv_inv]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,hsum]
    rw [show (n:ℝ)/(2*(n:ℝ)) = (1:ℝ)/2 by field_simp [hn'.ne']]
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num⟩
  let _ := hEx
  obtain ⟨hF,hFbound⟩ := unweighted_word_interpolation hf hn hA hB hfTop hfLow hf₂ hfHigh r (by omega)
  obtain ⟨hG,hGbound⟩ := unweighted_word_interpolation hg hn hC hD hgTop hgLow hg₂ hgHigh s (by omega)
  refine ⟨hG.smul hF,?_⟩
  have hH := eLpNorm_smul_le_mul_eLpNorm (p := spatialInterpolationExponent n r.length)
    (q := spatialInterpolationExponent n s.length) (r := 2) hG.1 hF.1
  apply hH.trans ((mul_le_mul' hFbound hGbound).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (2*(n:ℝ))^((n:ℝ)^2)*(A*D+B*C)
  rw [hs,show 1-(1-θ) = θ by ring]
  change _ * A^(1-θ) * B^θ * (_ * C^θ * D^(1-θ)) ≤ _
  calc
    _ = ((2*(n:ℝ))^((r.length:ℝ)*((n:ℝ)-r.length)/2)*
      (2*(n:ℝ))^((s.length:ℝ)*((n:ℝ)-s.length)/2)) *
      ((A^(1-θ)*B^θ)*(C^θ*D^(1-θ))) := by ring
    _ ≤ _ := mul_le_mul hCost (complementary_endpoint_product hA.le hB hC.le hD hθ hθ')
      (by positivity) (by positivity)

open Acoustic

private theorem spatialMollifierField_sup_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (k : ℕ) (u : HilbertSpatialL2 E)
    {M : ℝ} (hM : ∀ᵐ x ∂(volume : Measure Space), ‖u x‖ ≤ M) (x : Space) :
    ‖spatialMollifierJetField k [] u x‖ ≤ M := by
  have he : spatialMollifierJetKernel k [] = spatialSmoothingKernel k := by
    funext y
    exact spatialSmoothingKernel_even k y
  let a (y : Space) := spatialSmoothingKernel k (x-y)
  have ha₀ (y : Space) : 0 ≤ a y := spatialSmoothingKernel_nonneg _ _
  have ha : Integrable a (volume : Measure Space) :=
    ((volume : Measure Space).measurePreserving_sub_left x).integrable_comp_of_integrable
      ((spatialSmoothingKernel_smooth k).continuous.integrable_of_hasCompactSupport (spatialSmoothingKernel_compact k))
  change ‖∫ y, spatialMollifierJetKernel k [] (x-y) • u y‖ ≤ M
  rw [he]
  calc
    _ ≤ ∫ y, a y*M := by
      apply norm_integral_le_of_norm_le (ha.mul_const M)
      filter_upwards [hM] with y hy
      change ‖a y • u y‖ ≤ a y*M
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha₀ y)]
      exact mul_le_mul_of_nonneg_left hy (ha₀ y)
    _ = M := by
      rw [integral_mul_const]
      change (∫ y, spatialSmoothingKernel k (x-y))*M = M
      rw [integral_sub_left_eq_self,spatialSmoothingKernel_mass,one_mul]

private theorem mollified_coordinateWord_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (k n : ℕ) (u : List Space → HilbertSpatialL2 E)
    (hu : HasSpatialWeakDerivativesTo n u) (l : List (Fin 3)) (hl : l.length ≤ n) :
    (spatialMollifier k (u (l.map axis)) : Space → E) =ᵐ[volume]
      coordinateJet (spatialMollifierJetField k [] (u [])) l := by
  have hId (p : List Space) : orderedDerivative p (spatialMollifierJetField k [] (u [])) =
      spatialMollifierJetField k p (u []) := by
    induction p with
    | nil => rfl
    | cons i p ih =>
      rw [orderedDerivative,ih]
      exact funext (spatialMollifierJetField_fderiv k p i (u []))
  rw [coordinateJet,hId,← SymmetricSlabCoefficients.spatialMollifierJet_eq_of_weakDerivativesTo k n u hu
    (l.map axis) (by simpa only [List.length_map] using hl)]
  exact spatialMollifierJetField_ae k (l.map axis) _

/-- The same two endpoints hold for the actual weak jets of a field in
Hⁿ ∩ L∞. Spatial convolution preserves the original L∞ bound. -/
theorem sharp_commutator_weak_wordProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (hn : 0 < n) (u : List Space → HilbertSpatialL2 E) (hu : HasSpatialWeakDerivativesTo n u)
    {A B C D : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hD : 0 ≤ D)
    (hfTop : MemLp f ∞ (volume : Measure Space)) (hfLow : lpNorm f ∞ volume ≤ A)
    (huLow : ∀ᵐ x ∂(volume : Measure Space), ‖u [] x‖ ≤ C)
    (hf₂ : ∀ k ≤ n, MemLp (iteratedFDeriv ℝ k f) 2 volume)
    (hfHigh : ∀ l : List (Fin 3), l.length ≤ n → eLpNorm (coordinateJet f l) 2 volume ≤ ENNReal.ofReal B)
    (huHigh : ∀ l : List (Fin 3), l.length ≤ n → ‖u (l.map axis)‖ ≤ D)
    (r s : List (Fin 3)) (hrs : r.length+s.length = n) :
    let H := fun x => coordinateJet f r x • u (s.map axis) x
    MemLp H 2 volume ∧ eLpNorm H 2 volume ≤
      ENNReal.ofReal ((2*(n:ℝ))^((n:ℝ)^2)*(A*D+B*C)) := by
  intro H
  let w (k : ℕ) := spatialMollifierJetField k [] (u [])
  let Y (k : ℕ) (x : Space) := coordinateJet f r x • coordinateJet (w k) s x
  let bound := ENNReal.ofReal ((2*(n:ℝ))^((n:ℝ)^2)*(A*D+B*C))
  have hEach (k : ℕ) : MemLp (Y k) 2 volume ∧ eLpNorm (Y k) 2 volume ≤ bound := by
    have hSmooth := spatialMollifierJetField_smooth k [] (u [])
    have hPoint : ∀ᵐ x ∂(volume : Measure Space), ‖w k x‖ ≤ C :=
      Eventually.of_forall (spatialMollifierField_sup_le k (u []) huLow)
    have hTop : MemLp (w k) ∞ volume := memLp_top_of_bound hSmooth.continuous.aestronglyMeasurable C hPoint
    have hL : lpNorm (w k) ∞ volume ≤ C := by
      rw [← toReal_eLpNorm hTop.1,← ENNReal.toReal_ofReal hC.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hPoint)
    apply sharp_commutator_smooth_wordProduct hf hSmooth hn hA hB hC hD hfTop hTop hfLow hL hf₂
      (fun j _ => (spatialMollifier_iteratedFDeriv_bound k n u hu).1 j) hfHigh _ r s hrs
    intro l hl
    rw [← eLpNorm_congr_ae (mollified_coordinateWord_ae k n u hu l hl),← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((spatialMollifier_norm_apply_le k _).trans (huHigh l hl))
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨τ,_,hτ⟩ := (tendstoInMeasure_of_tendsto_Lp (spatialMollifier_tendsto (u (s.map axis)))).exists_seq_tendsto_ae
  have hRep (k : ℕ) := mollified_coordinateWord_ae k n u hu s (by omega)
  have hConv : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun k => Y (τ k) x) atTop (𝓝 (H x)) := by
    filter_upwards [hτ,ae_all_iff.mpr hRep] with x hx hEq
    have hY : (fun k => Y (τ k) x) = fun k =>
        coordinateJet f r x • spatialMollifier (τ k) (u (s.map axis)) x := by
      funext k
      exact congrArg (fun v : E => coordinateJet f r x • v) (hEq (τ k)).symm
    rw [hY]
    exact (tendsto_const_nhds (x := coordinateJet f r x)).smul hx
  have hNorm : eLpNorm H 2 volume ≤ bound := Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall fun k => (hEach (τ k)).2) (fun k => (hEach (τ k)).1.1) hConv
  have hCont : Continuous (coordinateJet f r) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuous
  exact ⟨⟨hCont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _),
    hNorm.trans_lt ENNReal.ofReal_lt_top⟩,hNorm⟩

private theorem sharp_wordCost_le (n j : ℕ) (hj : j = n+1) :
    (2:ℝ)^j*(2*(n:ℝ))^((n:ℝ)^2) ≤ Real.exp (3*((j:ℝ)+1)^2*Real.log ((j:ℝ)+2)) := by
  let t := (j:ℝ)+2
  have hnj : (j:ℝ) = (n:ℝ)+1 := by exact_mod_cast hj
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hd : 2*(n:ℝ) ≤ t^2 := by
    dsimp only [t]
    rw [hnj]
    nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  have h₁ : (2:ℝ)^j ≤ t^(j:ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]) j
  have h₂ : (2*(n:ℝ))^((n:ℝ)^2) ≤ t^(2*(n:ℝ)^2) := by
    calc
      _ ≤ (t^2)^((n:ℝ)^2) := Real.rpow_le_rpow (by positivity) hd (sq_nonneg _)
      _ = _ := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul ht'.le 2 ((n:ℝ)^2)).symm
  calc
    _ ≤ t^(j:ℝ)*t^(2*(n:ℝ)^2) := mul_le_mul h₁ h₂ (by positivity) (Real.rpow_nonneg ht'.le _)
    _ = t^((j:ℝ)+2*(n:ℝ)^2) := (Real.rpow_add ht' _ _).symm
    _ ≤ t^(3*((j:ℝ)+1)^2) := by
      apply Real.rpow_le_rpow_of_exponent_le ht
      rw [hnj]
      nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
    _ = _ := (Real.rpow_def_of_pos ht' _).trans (congrArg Real.exp (mul_comm _ _))

/-- The full ordered Leibniz sum for [∂ᴵ,a]u, with the two endpoints
of the paper. A and C bound ∇a and u in L∞; B and D bound their
derivatives through n = |I| - 1 in L². Constant offsets of a disappear. -/
theorem sharp_commutator_weak_wordSum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) {n : ℕ} (hn : 0 < n)
    (u : List Space → HilbertSpatialL2 E) (hu : HasSpatialWeakDerivativesTo n u)
    {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (haLow : ∀ i : Fin 3, ∀ᵐ x ∂(volume : Measure Space), ‖directional (axis i) a x‖ ≤ A)
    (huLow : ∀ᵐ x ∂(volume : Measure Space), ‖u [] x‖ ≤ C)
    (haHigh : ∀ (i : Fin 3) (l : List (Fin 3)), l.length ≤ n →
      eLpNorm (coordinateJet (directional (axis i) a) l) 2 volume ≤ ENNReal.ofReal B)
    (huHigh : ∀ l : List (Fin 3), l.length ≤ n → ‖u (l.map axis)‖ ≤ D)
    (I : List (Fin 3)) (hI : I.length = n+1) :
    let term (J : List (Fin 3) × List (Fin 3)) (x : Space) := coordinateJet a J.1 x • u (J.2.map axis) x
    let H := ((commutatorPartitions I).map term).sum
    MemLp H 2 volume ∧ lpNorm H 2 volume ≤
      Real.exp (3*((I.length:ℝ)+1)^2*Real.log ((I.length:ℝ)+2))*(A*D+B*C) := by
  intro term H
  let K := (2*(n:ℝ))^((n:ℝ)^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBudget : 0 ≤ K*(A*D+B*C) := mul_nonneg hK (add_nonneg (mul_nonneg hA hD) (mul_nonneg hB hC))
  have hTerm (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ commutatorPartitions I) :
      MemLp (term J) 2 volume ∧ lpNorm (term J) 2 volume ≤ K*(A*D+B*C) := by
    have hLen := derivativePartitions_length (List.mem_filter.mp hJ).1
    have hShort := commutatorPartitions_right_length hJ
    have hNe : J.1 ≠ [] := by intro h; rw [h] at hLen; simp at hLen; omega
    obtain ⟨p,i,he⟩ : ∃ (p : List (Fin 3)) (i : Fin 3), J.1 = p++[i] :=
      ⟨J.1.dropLast,J.1.getLast hNe,(List.dropLast_append_getLast hNe).symm⟩
    have hps : p.length+J.2.length = n := by
      rw [he,List.length_append,List.length_singleton] at hLen
      omega
    let f := directional (axis i) a
    have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ ha.contDiffOn)
    have hEq : coordinateJet a J.1 = coordinateJet f p := by
      rw [he]
      simp only [coordinateJet,List.map_append,List.map_cons,List.map_nil,orderedDerivative_append_eq,
        orderedDerivative,f]
    have hTop : MemLp f ∞ volume := memLp_top_of_bound hf.continuous.aestronglyMeasurable A (haLow i)
    have hLow : lpNorm f ∞ volume ≤ A := by
      rw [← toReal_eLpNorm hTop.1,← ENNReal.toReal_ofReal hA]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound (haLow i))
    have hf₂ (m : ℕ) (hm : m ≤ n) : MemLp (iteratedFDeriv ℝ m f) 2 volume := by
      refine (iteratedFDeriv_memLp_of_coordinateWord m hf ?_).1
      intro w
      have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ
        ((List.ofFn w).map axis) hf.contDiffOn)
      have hLength : (List.ofFn w).length ≤ n := by simpa only [List.length_ofFn] using hm
      exact ⟨hSmooth.continuous.aestronglyMeasurable,(haHigh i _ hLength).trans_lt ENNReal.ofReal_lt_top⟩
    have hε (δ : ℝ) (hδ : 0 < δ) : MemLp (term J) 2 volume ∧
        eLpNorm (term J) 2 volume ≤ ENNReal.ofReal (K*((A+δ)*D+B*(C+δ))) := by
      change MemLp (fun x => coordinateJet a J.1 x • u (J.2.map axis) x) 2 volume ∧ _
      simp only [term,hEq]
      exact sharp_commutator_weak_wordProduct hf hn u hu (add_pos_of_nonneg_of_pos hA hδ) hB
        (add_pos_of_nonneg_of_pos hC hδ) hD hTop (hLow.trans (le_add_of_nonneg_right hδ.le))
        (huLow.mono fun _ h => h.trans (le_add_of_nonneg_right hδ.le)) hf₂ (haHigh i) huHigh p J.2 hps
    have hMem := (hε 1 one_pos).1
    refine ⟨hMem,?_⟩
    rw [← toReal_eLpNorm hMem.1,← ENNReal.toReal_ofReal hBudget]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    have hLim : Tendsto (fun δ : ℝ => ENNReal.ofReal (K*((A+δ)*D+B*(C+δ)))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (K*(A*D+B*C)))) := by
      have hc : Continuous (fun δ : ℝ => ENNReal.ofReal (K*((A+δ)*D+B*(C+δ)))) :=
        ENNReal.continuous_ofReal.comp (show Continuous (fun δ : ℝ => K*((A+δ)*D+B*(C+δ))) by fun_prop)
      simpa only [add_zero] using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    apply ge_of_tendsto hLim
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with δ hδ
    exact (hε δ hδ).2
  obtain ⟨hMem,hSum⟩ := lpNorm_list_sum_le_of_uniform (commutatorPartitions I) term (K*(A*D+B*C)) hTerm
  have hCard : (commutatorPartitions I).length ≤ 2^I.length := by
    rw [← derivativePartitions_card I]
    exact List.length_filter_le ..
  have hCount : ((commutatorPartitions I).length:ℝ) ≤ (2:ℝ)^I.length := by exact_mod_cast hCard
  refine ⟨hMem,hSum.trans ((mul_le_mul_of_nonneg_right hCount hBudget).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sharp_wordCost_le n I.length hI)
    (add_nonneg (mul_nonneg hA hD) (mul_nonneg hB hC))

end ChaplyginBlowup.Sobolev
