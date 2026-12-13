import ChaplyginBlowup.AcousticJacobiBesselTraceBound
import ChaplyginBlowup.JacobiBesselValueFiniteRegularity
import ChaplyginBlowup.SpatialTraceLocalProductJets

/-! The actual derivative source G₁ gains one spatial order on the
closed time interval. Its top coefficient jet is a true L² trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 15000000 in
theorem exists_finiteJacobiBesselValue_traceJets_slices {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x))))
    (i : Fin 3) (n : ℕ) (hn : 3 ≤ n)
    (U : Bool × Fin 3 → List Space → Trace T L²c)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0) :
    let A (j : Bool × Fin 3) (l : List Space) (t : Icc (0:ℝ) T) := orderedDerivative l
      (fun x => jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ)
    (∀ j (l : List Space), l.length ≤ n+1-2 → ∃ P : Trace T (L²c →L[ℝ] L²c),
      ∀ t u, ∀ᵐ x ∂(volume : Measure Space), P t u x = A j l t x (u x)) →
    (∀ j (l : List Space), n+1-2 < l.length → l.length ≤ n+1 →
      ∃ P : Trace T (Lp (ℂ →L[ℝ] ℂ) 2 (volume : Measure Space)),
      ∀ t, ∀ᵐ x ∂(volume : Measure Space), P t x = A j l t x) →
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => G l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x)*
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      G [] (leftEndpoint hT.le) = 0 ∧
      ∃ V W : (Bool × Fin 3) → List Space → Trace T L²c,
        (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => V j l t)) ∧
        (∀ j t k, k ≤ n+1 → spatialWordMaximum (fun l => V j l t) k ≤
          max ‖besselGradientL2 j.2‖ (∑ d : Fin 3, ‖besselHessianL2 d j.2‖)*
          spatialWordMaximum (fun l => U j l t) (min k n)) ∧
        (∀ j (l : List Space), l.length ≤ n+1 → ∀ t, ∀ᵐ x ∂(volume : Measure Space),
          W j l t x = ((derivativePartitions l).map (fun p => A j p.1 t x (V j p.2 t x))).sum) ∧
        ∀ l t, G l t = (Complex.reCLM.compLpL 2 (volume : Measure Space)) (∑ j,W j l t) := by
  intro A hLow hHigh
  have hA₀ (j : Bool × Fin 3) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A j [] t) := by
    have hAt := jacobiBesselValueCoefficient_contDiff_slice (hv t) a hR i j
    exact hAt.smul contDiff_const
  have hA (j : Bool × Fin 3) (l : List Space) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A j l t) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hA₀ j t).contDiffOn)
  choose V hV hVbase hV₀ hVNorm using fun j : Bool × Fin 3 =>
    exists_besselGradientTrace_wordMaximum hT.le n j.2 (U j) (hU j) (h₀ j)
  have hProduct (j : Bool × Fin 3) := exists_spatialTrace_jets_of_localCoefficient
    (show 4 ≤ n+1 by omega) (A j) (hA j) (fun _ _ _ _ => rfl) (hLow j) (hHigh j) (V j) (hV j)
  choose W hW hRep using hProduct
  let S (l : List Space) : Trace T L²c :=
    ⟨fun t => ∑ j, W j l t,continuous_finsetSum _ (fun j _ => (W j l).continuous)⟩
  let G (l : List Space) : Trace T ScalarL2 :=
    (Complex.reCLM.compLpL 2 (volume : Measure Space)).compLeftContinuous ℝ _ (S l)
  have hVal (j : Bool × Fin 3) (t : Icc (0:ℝ) T) : ∀ᵐ x ∂(volume : Measure Space),
      W j [] t x = jacobiBesselValueCoefficient a R v i j (t,x)*besselGradientL2 j.2 (U j [] t) x := by
    simpa only [A,spatialWeakOrderedProduct_nil,derivativePartitions,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,orderedDerivative,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      Complex.real_smul,hVbase] using hRep j [] (Nat.zero_le (n+1)) t
  refine ⟨G,?_,?_,?_,V,W,hV,hVNorm,hRep,fun _ _ => rfl⟩
  · intro t l e hl
    have hJ (j : Bool × Fin 3) := hW j t l e hl
    have h : IsSpatialWeakDerivative e (S l t) (S (e::l) t) := by
      intro φ
      change ⟪∑ j : Bool × Fin 3,W j (e::l) t,spatialTestL2 φ⟫ =
        -⟪∑ j : Bool × Fin 3,W j l t,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫
      rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hJ j φ)
    exact h.compLpL Complex.reCLM
  · intro t
    filter_upwards [Complex.reCLM.coeFn_compLpL (S [] t),Lp.coeFn_fun_finsetSum Finset.univ (fun j => W j [] t),
      ae_all_iff.mpr (fun j => hVal j t)] with x hRe hSum hVal
    change G [] t x = (S [] t x).re at hRe
    change S [] t x = ∑ j, W j [] t x at hSum
    rw [hRe,hSum,Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hVal j]; simp [Complex.mul_re]
  · have hWzero (j : Bool × Fin 3) : W j [] (leftEndpoint hT.le) = 0 := by
      apply Lp.ext
      filter_upwards [hVal j (leftEndpoint hT.le),Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x h h₀'
      rw [h,h₀ j,map_zero,h₀']
      change _ * (0 : ℂ) = 0
      exact mul_zero _
    have hS : S [] (leftEndpoint hT.le) = 0 := by
      change (∑ j : Bool × Fin 3, W j [] (leftEndpoint hT.le)) = 0
      exact Finset.sum_eq_zero fun j _ => hWzero j
    change (Complex.reCLM.compLpL 2 (volume : Measure Space)) (S [] (leftEndpoint hT.le)) = 0
    rw [hS,map_zero]

theorem exists_finiteJacobiBesselValue_traceJets {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (i : Fin 3) (n : ℕ) (hn : 3 ≤ n)
    (U : Bool × Fin 3 → List Space → Trace T L²c)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t))
    (h₀ : ∀ j, U j [] (leftEndpoint hT.le) = 0) :
    let A (j : Bool × Fin 3) (l : List Space) (t : Icc (0:ℝ) T) := orderedDerivative l
      (fun x => jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ)
    (∀ j (l : List Space), l.length ≤ n+1-2 → ∃ P : Trace T (L²c →L[ℝ] L²c),
      ∀ t u, ∀ᵐ x ∂(volume : Measure Space), P t u x = A j l t x (u x)) →
    (∀ j (l : List Space), n+1-2 < l.length → l.length ≤ n+1 →
      ∃ P : Trace T (Lp (ℂ →L[ℝ] ℂ) 2 (volume : Measure Space)),
      ∀ t, ∀ᵐ x ∂(volume : Measure Space), P t x = A j l t x) →
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => G l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x)*
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      G [] (leftEndpoint hT.le) = 0 ∧
      ∃ V W : (Bool × Fin 3) → List Space → Trace T L²c,
        (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => V j l t)) ∧
        (∀ j t k, k ≤ n+1 → spatialWordMaximum (fun l => V j l t) k ≤
          max ‖besselGradientL2 j.2‖ (∑ d : Fin 3, ‖besselHessianL2 d j.2‖)*
          spatialWordMaximum (fun l => U j l t) (min k n)) ∧
        (∀ j (l : List Space), l.length ≤ n+1 → ∀ t, ∀ᵐ x ∂(volume : Measure Space),
          W j l t x = ((derivativePartitions l).map (fun p => A j p.1 t x (V j p.2 t x))).sum) ∧
        ∀ l t, G l t = (Complex.reCLM.compLpL 2 (volume : Measure Space)) (∑ j,W j l t) := by
  have hVs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact exists_finiteJacobiBesselValue_traceJets_slices (a := a) hT hR hVs i n hn U hU h₀

end ChaplyginBlowup.Acoustic
