import ChaplyginBlowup.AcousticJacobiBesselTraceJets
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.WeakSobolevWordInterpolation

/-! Apply quantitative product estimates to the derivatives of the
same regularized Jacobi source. The leading multiplier and the
coefficient commutator are kept explicit. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (besselGradientL2 besselHessianL2 besselGradientJetCost besselGradientInputWord
  exists_besselGradient_traceJets)

local notation "CSpatialL2" => Sobolev.SpatialL2

set_option maxHeartbeats 10000000 in
theorem exists_besselGradientTrace_wordMaximum {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (i : Fin 3)
    (U : List Space → Trace T CSpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (h₀ : U [] (leftEndpoint hT) = 0) :
    let C := max ‖besselGradientL2 i‖ (∑ d : Fin 3, ‖besselHessianL2 d i‖)
    ∃ V : List Space → Trace T CSpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => V l t)) ∧
      (∀ t, V [] t = besselGradientL2 i (U [] t)) ∧
      V [] (leftEndpoint hT) = 0 ∧
      ∀ t k, k ≤ m+1 →
        spatialWordMaximum (fun l => V l t) k ≤
          C*spatialWordMaximum (fun l => U l t) (min k m) := by
  intro C
  obtain ⟨V,hV,hVle,_,hV₀,hNorm⟩ := exists_besselGradient_traceJets hT m i U hU h₀
  refine ⟨V,hV,hVle [] (Nat.zero_le _),hV₀,?_⟩
  intro t k hk
  unfold spatialWordMaximum
  apply Finset.sup'_le
  intro w _
  let J := List.ofFn w
  have hJ : J.length = k := List.length_ofFn
  let l := J.map axis
  let L := if J.length ≤ m then J else J.tail
  have hl : l.length ≤ m+1 := by simpa only [l,List.length_map,hJ] using hk
  have hLen : L.length = min k m := by
    by_cases h : J.length ≤ m
    · have h' : k ≤ m := hJ ▸ h
      simp only [L,if_pos h,hJ,min_eq_left h']
    · have h' : m ≤ k := by omega
      simp only [L,if_neg h,List.length_tail,hJ,min_eq_right h']
      omega
  have he : besselGradientInputWord m l = L.map axis := by
    have hTail (I : List (Fin 3)) : (I.map axis).tail = I.tail.map axis := by
      cases I <;> rfl
    by_cases h : J.length ≤ m
    · simp only [besselGradientInputWord,l,L,List.length_map,if_pos h]
    · simp only [besselGradientInputWord,l,L,List.length_map,if_neg h,hTail]
  have hCost : besselGradientJetCost m i l ≤ C := by
    by_cases h : J.length ≤ m
    · rw [besselGradientJetCost,if_pos (by simpa only [l,List.length_map] using h)]
      exact le_max_left _ _
    · rw [besselGradientJetCost,if_neg (by simpa only [l,List.length_map] using h)]
      have hAxis : ‖l.headD 0‖ ≤ 1 := by
        change ‖(J.map axis).headD 0‖ ≤ 1
        cases J with
        | nil => simp
        | cons j J => simp [axis,PiLp.norm_single]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hAxis).trans (le_max_right _ _)
  have hMax : ‖U (besselGradientInputWord m l) t‖ ≤
      spatialWordMaximum (fun d => U d t) (min k m) := by
    have h := norm_weakWord_le_maximum (fun d => U d t) L.get
    rwa [List.ofFn_get,hLen,← he] at h
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  exact (hNorm l hl t).trans (mul_le_mul hCost hMax (norm_nonneg _) hC)

set_option maxHeartbeats 11000000 in
theorem norm_jacobiBesselValue_word_le_of_commutators {a R t : ℝ}
    {v : SpaceTime → Space} (i : Fin 3) (m : ℕ)
    (U : Bool × Fin 3 → CSpatialL2) (V : Bool × Fin 3 → List Space → CSpatialL2)
    (hV : ∀ j, HasSpatialWeakDerivativesTo m (V j))
    (hV₀ : ∀ j, V j [] = besselGradientL2 j.2 (U j))
    (G : List Space → ScalarL2) (hG : HasSpatialWeakDerivativesTo m G)
    (hG₀ : ∀ᵐ x ∂(volume : Measure Space), G [] x =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        ((besselGradientL2 j.2 (U j)) x).re) :
    let Q (j : Bool × Fin 3) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    ∀ (hQ : ∀ j, ContDiff ℝ ∞ (Q j)) (s : Bool × Fin 3 → List Space → ℝ)
      (hs : ∀ j l x, ‖orderedDerivative l (Q j) x‖ ≤ s j l),
    let M (j : Bool × Fin 3) := spatialOrderedMultiplier (hQ j) (s j) (hs j)
    ∀ l, l.length ≤ m →
      ‖G l‖ ≤ ‖Complex.reCLM.compLpL (2:ℝ≥0∞) (volume : Measure Space)‖ *
        ∑ j : Bool × Fin 3, (s j [] * ‖V j l‖+‖spatialWeakCommutator (M j) (V j) l‖) := by
  intro Q hQ s hs M l hl
  let P := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let W (j : Bool × Fin 3) (k : List Space) := spatialWeakOrderedProduct (M j) (V j) k
  let S (k : List Space) := ∑ j : Bool × Fin 3, W j k
  let F (k : List Space) := P (S k)
  have hW (j : Bool × Fin 3) : HasSpatialWeakDerivativesTo m (W j) := by
    intro k e hk
    apply spatialWeakOrderedProduct_hasDerivative
    intro r d hd
    exact (hV j d e (hd.trans_lt hk)).spatialOrderedMultiplier (hQ j) (s j) (hs j) r
  have hF : HasSpatialWeakDerivativesTo m F := by
    intro k e hk
    have hSum : IsSpatialWeakDerivative e (S k) (S (e::k)) := by
      intro φ
      simp only [S,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hW j k e hk φ
    exact hSum.compLpL Complex.reCLM
  have hF₀ : F [] = G [] := by
    apply Lp.ext
    have hM (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        W j [] x = Q j x ((besselGradientL2 j.2 (U j)) x) := by
      change ∀ᵐ x ∂(volume : Measure Space), spatialWeakOrderedProduct (M j) (V j) [] x = _
      rw [spatialWeakOrderedProduct_nil,hV₀]
      exact spatialCoefficientL2_ae _ _
    filter_upwards [hG₀,Complex.reCLM.coeFn_compLpL (S []),ae_all_iff.mpr hM,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Bool × Fin 3 => W j [])] with x hGx hPx hW' hSum
    have hSx : S [] x = ∑ j : Bool × Fin 3, W j [] x := hSum
    change P (S []) x = G [] x
    rw [hPx,hSx,hGx,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hW' j]
    simp [Q]
  rw [(hG.eq_of_base hF hF₀.symm l hl hl)]
  have hEach (j : Bool × Fin 3) :
      ‖W j l‖ ≤ s j [] * ‖V j l‖ + ‖spatialWeakCommutator (M j) (V j) l‖ := by
    change ‖spatialWeakOrderedProduct (M j) (V j) l‖ ≤ _
    rw [spatialWeakOrderedProduct_eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((M j []).le_of_opNorm_le (spatialOrderedMultiplier_norm_le (hQ j) (s j) (hs j) []) _) le_rfl)
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hEach j)) (norm_nonneg _))

set_option maxHeartbeats 13500000 in
theorem exists_jacobiBesselValue_weightedTrace_of_commutators {T M : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) {a R : ℝ} {v : SpaceTime → Space} (i : Fin 3) (m : ℕ)
    (U : Bool × Fin 3 → Trace T CSpatialL2)
    (V : Bool × Fin 3 → List Space → Trace T CSpatialL2)
    (G : List Space → Trace T ScalarL2)
    (hV : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => V j l t))
    (hV₀ : ∀ j t, V j [] t = besselGradientL2 j.2 (U j t))
    (hG : ∀ t, HasSpatialWeakDerivativesTo m (fun l => G l t))
    (hG₀ : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        ((besselGradientL2 j.2 (U j t)) x).re)
    (hU₀ : ∀ j, U j (leftEndpoint hT) = 0) :
    let Q (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    ∀ (hQ : ∀ j t, ContDiff ℝ ∞ (Q j t)) (s : Bool × Fin 3 → List Space → ℝ)
      (hs : ∀ j t l x, ‖orderedDerivative l (Q j t) x‖ ≤ s j l),
    (∀ (t : Icc (0:ℝ) T) (J : List (Fin 3)), J.length ≤ m →
      ∑ j : Bool × Fin 3, (s j [] * ‖V j (J.map axis) t‖ +
        ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ j t) (s j) (hs j t))
          (fun l => V j l t) (J.map axis)‖) ≤ M) →
    let P := Complex.ofRealCLM.compLpL (2:ℝ≥0∞) (volume : Measure Space)
    ∃ F : Trace T CSpatialL2, G [] (leftEndpoint hT) = 0 ∧
      (∀ t, Sobolev.IsWeightedTransform m (P (G [] t)) (F t)) ∧
      ‖F‖ ≤ (2:ℝ)^m*(‖P‖*(‖Complex.reCLM.compLpL (2:ℝ≥0∞) (volume : Measure Space)‖*M)) := by
  intro Q hQ s hs hControl P
  let S := Complex.reCLM.compLpL (2:ℝ≥0∞) (volume : Measure Space)
  have hGzero : G [] (leftEndpoint hT) = 0 := by
    apply Lp.ext
    let t := leftEndpoint hT
    have hZero (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        (besselGradientL2 j.2 (U j t)) x = 0 := by
      rw [show U j t = 0 from hU₀ j,map_zero]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure Space)
    filter_upwards [hG₀ t,ae_all_iff.mpr hZero,Lp.coeFn_zero ℝ 2 (volume : Measure Space)]
      with x hx hZ hx₀
    change G [] t x = (0:ScalarL2) x
    rw [hx,hx₀]
    simp only [hZ,Complex.zero_re,mul_zero,Finset.sum_const_zero,Pi.zero_apply]
  have hNorm (k : ℕ) (hk : k ≤ m) (I : Fin k → Fin 3) (t : Icc (0:ℝ) T) :
      ‖G (List.ofFn (fun j => axis (I j))) t‖ ≤ ‖S‖*M := by
    let J := List.ofFn I
    have hJ : J.length ≤ m := by simpa only [J,List.length_ofFn] using hk
    have hLen : (J.map axis).length ≤ m := by simpa only [List.length_map] using hJ
    have hWord : List.ofFn (fun j => axis (I j)) = J.map axis := by
      simp only [J,List.map_ofFn,Function.comp_def]
    rw [hWord]
    exact (norm_jacobiBesselValue_word_le_of_commutators i m (fun j => U j t)
      (fun j l => V j l t) (fun j => hV j t) (fun j => hV₀ j t) (fun l => G l t) (hG t) (hG₀ t)
      (fun j => hQ j t) s (fun j => hs j t) (J.map axis) hLen).trans
        (mul_le_mul_of_nonneg_left (hControl t J hJ) (norm_nonneg S))
  obtain ⟨F,hF,hTrafo⟩ := Sobolev.exists_weightedTransform_trace_of_real_component
    (mul_nonneg (norm_nonneg S) hM) m (ContinuousLinearMap.id ℝ ℝ) G hG hNorm
  exact ⟨F,hGzero,hTrafo,hF⟩

end ChaplyginBlowup.Acoustic
