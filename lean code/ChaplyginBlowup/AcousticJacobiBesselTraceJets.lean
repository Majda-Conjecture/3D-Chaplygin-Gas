import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.BesselGainTraceJets
import ChaplyginBlowup.OrderedSpatialCoefficient
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! The regularized source in the two-source Jacobi equation gains
one genuine spatial derivative and keeps its zero initial trace. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (besselGradientL2 besselGradientJetCost besselGradientInputWord
  exists_besselGradient_traceJets)

local notation "CSpatialL2" => Sobolev.SpatialL2

theorem continuous_spatialWeakOrderedProduct {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {T : ℝ}
    (A : List Space → Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K))
    (U : List Space → Trace T (HilbertSpatialL2 K)) (l : List Space) :
    Continuous (fun t : Icc (0:ℝ) T => spatialWeakOrderedProduct (fun j => A j t) (fun j => U j t) l) := by
  have h (s : List (List Space × List Space)) :
      Continuous (fun t : Icc (0:ℝ) T => (s.map (fun j => A j.1 t (U j.2 t))).sum) := by
    induction s with
    | nil => exact continuous_const
    | cons j s ih =>
      change Continuous ((fun t : Icc (0:ℝ) T => A j.1 t (U j.2 t))+
        (fun t : Icc (0:ℝ) T => (s.map (fun k => A k.1 t (U k.2 t))).sum))
      exact ((A j.1).continuous.clm_apply (U j.2).continuous).add ih
  exact h (derivativePartitions l)

set_option maxHeartbeats 16000000 in
theorem exists_jacobiBesselValue_traceJets {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (i : Fin 3) (m : ℕ)
    (U : Bool × Fin 3 → List Space → Trace T CSpatialL2)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0)
    (b : Bool × Fin 3 → List Space → ℝ) (L : Bool × Fin 3 → List Space → ℝ≥0) :
    let A (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    (∀ j (t : Icc (0:ℝ) T) l x, ‖orderedDerivative l (A j t) x‖ ≤ b j l) →
    (∀ j l (t s : Icc (0:ℝ) T) x,
      ‖orderedDerivative l (A j t) x-orderedDerivative l (A j s) x‖ ≤ L j l*dist t s) →
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      G [] (leftEndpoint hT.le) = 0 ∧
      (∀ (l : List Space), l.length ≤ m+1 → ∀ t,
        ‖G l t‖ ≤ ‖Complex.reCLM.compLpL (2:ℝ≥0∞) (volume : Measure Space)‖ *
          ∑ j : Bool × Fin 3, ((derivativePartitions l).map (fun p =>
            b j p.1 * (besselGradientJetCost m j.2 p.2 *
              ‖U j (besselGradientInputWord m p.2) t‖))).sum) := by
  intro A hAb hAL
  have hA (j : Bool × Fin 3) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A j t) := by
    have h := jacobiBesselValueCoefficient_contDiffOn_cylinder (uniqueDiffOn_Icc hT) hv a hR i j
    have hAt : ContDiff ℝ ∞ (fun x : Space => jacobiBesselValueCoefficient a R v i j (t,x)) :=
      contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    exact hAt.smul contDiff_const
  let C (j : Bool × Fin 3) (l : List Space) :=
    spatialOrderedMultiplierTrace (A j) (hA j) (b j) (hAb j) l (L j l) (hAL j l)
  have hC (j : Bool × Fin 3) (l : List Space) (t : Icc (0:ℝ) T) :
      C j l t = spatialOrderedMultiplier (hA j t) (b j) (hAb j t) l := rfl
  choose V hV hVL hVTop hV₀ hVNorm using fun j : Bool × Fin 3 =>
    exists_besselGradient_traceJets hT.le m j.2 (U j) (hU j) (h₀ j)
  let W (j : Bool × Fin 3) (l : List Space) : Trace T CSpatialL2 :=
    ⟨fun t => spatialWeakOrderedProduct (fun k => C j k t) (fun k => V j k t) l,
      continuous_spatialWeakOrderedProduct (C j) (V j) l⟩
  have hW (j : Bool × Fin 3) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo (m+1) (fun l => W j l t) := by
    intro l e hl
    apply spatialWeakOrderedProduct_hasDerivative
    intro r k hk
    simp only [hC]
    exact (hV j t k e (hk.trans_lt hl)).spatialOrderedMultiplier (hA j t) (b j) (hAb j t) r
  let S (l : List Space) : Trace T CSpatialL2 :=
    ⟨fun t => ∑ j, W j l t, continuous_finsetSum _ (fun j _ => (W j l).continuous)⟩
  let P := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let G (l : List Space) : Trace T ScalarL2 :=
    P.compLeftContinuous ℝ (Icc (0:ℝ) T) (S l)
  have hWval (j : Bool × Fin 3) (t : Icc (0:ℝ) T) :
      W j [] t = spatialOrderedMultiplier (hA j t) (b j) (hAb j t) []
        (besselGradientL2 j.2 (U j [] t)) := by
    change spatialWeakOrderedProduct (fun l => C j l t) (fun l => V j l t) [] = _
    rw [spatialWeakOrderedProduct_nil,hC,hVL j [] (Nat.zero_le m) t]
  refine ⟨G,?_,?_,?_,?_⟩
  · intro t l e hl
    have he : IsSpatialWeakDerivative e (S l t) (S (e::l) t) := by
      intro φ
      change ⟪∑ j : Bool × Fin 3, W j (e::l) t,spatialTestL2 φ⟫ =
        -⟪∑ j : Bool × Fin 3, W j l t,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫
      rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hW j t l e hl φ)
    exact he.compLpL Complex.reCLM
  · intro t
    have hWa (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        W j [] t x = A j t x (besselGradientL2 j.2 (U j [] t) x) := by
      rw [hWval,spatialOrderedMultiplier]
      exact spatialCoefficientL2_ae _ _
    have hSa : ∀ᵐ x ∂(volume : Measure Space), S [] t x = ∑ j : Bool × Fin 3, W j [] t x :=
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Bool × Fin 3 => W j [] t)
    filter_upwards [Complex.reCLM.coeFn_compLpL (S [] t),hSa,ae_all_iff.mpr hWa] with x hx he hTerms
    change P (S [] t) x = _
    rw [hx,he,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hTerms j]
    simp [A]
  · have hZero (j : Bool × Fin 3) : W j [] (leftEndpoint hT.le) = 0 := by
      change spatialWeakOrderedProduct (fun l => C j l (leftEndpoint hT.le))
        (fun l => V j l (leftEndpoint hT.le)) [] = 0
      rw [spatialWeakOrderedProduct_nil,hV₀ j,map_zero]
    change P (∑ j : Bool × Fin 3, W j [] (leftEndpoint hT.le)) = 0
    simp only [hZero,Finset.sum_const_zero,map_zero]

  · intro l hl t
    have hEach (j : Bool × Fin 3) (p : List Space × List Space) (hp : p.2.length ≤ m+1) :
        ‖C j p.1 t (V j p.2 t)‖ ≤
          b j p.1 * (besselGradientJetCost m j.2 p.2 *
            ‖U j (besselGradientInputWord m p.2) t‖) := by
      have hB : ‖C j p.1 t‖ ≤ b j p.1 := by
        rw [hC]
        exact spatialOrderedMultiplier_norm_le (hA j t) (b j) (hAb j t) p.1
      exact ((C j p.1 t).le_opNorm _).trans
        (mul_le_mul hB (hVNorm j p.2 hp t) (norm_nonneg _) ((norm_nonneg _).trans hB))
    have hList (j : Bool × Fin 3) (s : List (List Space × List Space))
        (hs : ∀ p ∈ s, p.2.length ≤ m+1) :
        ‖(s.map (fun p => C j p.1 t (V j p.2 t))).sum‖ ≤
          (s.map (fun p => b j p.1 * (besselGradientJetCost m j.2 p.2 *
            ‖U j (besselGradientInputWord m p.2) t‖))).sum := by
      induction s with
      | nil => simp
      | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add (hEach j p (hs _ (List.mem_cons_self)))
          (ih (fun r hr => hs _ (List.mem_cons_of_mem _ hr))))
    change ‖P (∑ j : Bool × Fin 3, W j l t)‖ ≤ _
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
      (norm_nonneg P))
    apply Finset.sum_le_sum
    intro j _
    exact hList j _ (fun p hp => by have h := derivativePartitions_length hp; omega)

end ChaplyginBlowup.Acoustic
