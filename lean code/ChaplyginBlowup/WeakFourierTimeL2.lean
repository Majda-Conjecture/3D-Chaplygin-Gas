import ChaplyginBlowup.WeakFourierDerivatives
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.ProductL2Slices

/-! The same integer-order Fourier norm for square-integrable time
families, with the weighted transform constructed as a joint L² field. -/

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

open TimeSobolev Acoustic

private theorem norm_L2_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

set_option maxHeartbeats 17000000 in
theorem exists_weightedTransform_timeL2_of_weakCoordinateJets {T : ℝ} (m : ℕ)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo m U) :
    ∃ G : TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, IsWeightedTransform m (U [] t) (G t)) ∧
      ‖G‖^2 = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
        ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j)))‖^2 := by
  let τ := timeMeasure T
  let ν := (volume : Measure Space)
  let P := productL2Slices (μ := τ) (ν := ν) (E := ℂ)
  let A := (fourierCLM ℂ SpatialL2).restrictScalars ℝ
  let F₀ := P.symm (A.compLpL 2 τ (U []))
  let F (w : SpaceTime) := weight m w.2 • F₀ w
  have hF₀ : ∀ᵐ t ∂τ, ∀ᵐ ξ ∂ν, F₀ (t,ξ) = (𝓕 (U [] t)) ξ := by
    have h₀ := productL2Slices_ae F₀
    change ∀ᵐ t ∂τ, ∀ᵐ ξ ∂ν, (P F₀) t ξ = F₀ (t,ξ) at h₀
    rw [show P F₀ = A.compLpL 2 τ (U []) from P.apply_symm_apply _] at h₀
    filter_upwards [h₀,A.coeFn_compLpL (U [])] with t h₀ hA
    exact h₀.mono fun ξ hξ => hξ.symm.trans (congrArg (fun u : SpatialL2 => u ξ) hA)
  have hWeight : Continuous (weight (m:ℝ)) := by
    unfold weight
    apply Continuous.rpow_const
    · fun_prop
    · intro ξ
      left
      positivity
  have hF : AEStronglyMeasurable F (τ.prod ν) :=
    (hWeight.comp continuous_snd).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F₀)
  have hAxes : ∀ᵐ t ∂τ, ∀ l : List (Fin 3), l.length < m →
      ∀ i : Fin 3, IsSpatialWeakDerivative (axis i) (U (l.map axis) t) (U ((i::l).map axis) t) := by
    apply ae_all_iff.mpr
    intro l
    by_cases hl : l.length < m
    · have hL : (l.map axis).length < m := by simpa only [List.length_map] using hl
      exact (ae_all_iff.mpr (fun i : Fin 3 => hU (l.map axis) (axis i) hL)).mono
        (fun _ ht _ i => ht i)
    · exact Eventually.of_forall fun _ ht => (hl ht).elim
  let W (k : ℕ) (I : Fin k → Fin 3) := U (List.ofFn (fun j => axis (I j)))
  let score (t : ℝ) :=
    ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*∑ I : Fin k → Fin 3, ‖W k I t‖^2
  have hInt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {X : Type} [MeasurableSpace X] {μ : Measure X} (v : Lp E 2 μ) :
      Integrable (fun x => ‖v x‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
  have hScore : Integrable score τ :=
    integrable_finsetSum _ fun k _ =>
      (integrable_finsetSum Finset.univ (fun I _ => hInt (W k I))).const_mul (m.choose k:ℝ)
  have hSections : ∀ᵐ t ∂τ, Integrable (fun ξ => ‖F (t,ξ)‖^2) ν ∧
      (∫ ξ, ‖F (t,ξ)‖^2 ∂ν) = score t := by
    filter_upwards [hF₀,hAxes] with t hFourier hDer
    let V (l : List Space) := coordinateJetEvaluation l (fun k => U (k.map axis) t)
    have hV : HasSpatialWeakDerivativesTo m V :=
      fun l e hl => coordinateJetEvaluation_finiteWeakDerivative _ hDer l hl e
    have hWeighted := exists_weightedTransform_of_weakCoordinateJets m V hV
    rcases hWeighted with ⟨Y,hY,hNorm⟩
    have hY' : ∀ᵐ ξ ∂ν, Y ξ = F (t,ξ) := by
      change ∀ᵐ ξ ∂ν, Y ξ = weight m ξ • (𝓕 (U [] t)) ξ at hY
      filter_upwards [hY,hFourier] with ξ hy hf
      exact hy.trans (congrArg (fun z : ℂ => weight m ξ • z) hf.symm)
    have hNormAE : ∀ᵐ ξ ∂ν, ‖Y ξ‖^2 = ‖F (t,ξ)‖^2 :=
      hY'.mono fun ξ h => congrArg (fun z : ℂ => ‖z‖^2) h
    have hCoordinate (k : ℕ) (I : Fin k → Fin 3) :
        V (List.ofFn (fun j => axis (I j))) = W k I t := by
      have hMap : (List.ofFn I).map axis = List.ofFn (fun j => axis (I j)) :=
        List.map_ofFn (f := I) (g := axis)
      change coordinateJetEvaluation (List.ofFn (fun j => axis (I j)))
        (fun l => U (l.map axis) t) = U (List.ofFn (fun j => axis (I j))) t
      rw [← hMap,coordinateJetEvaluation_map_axis]
    refine ⟨(hInt Y).congr hNormAE,?_⟩
    calc
      (∫ ξ, ‖F (t,ξ)‖^2 ∂ν) = ∫ ξ, ‖Y ξ‖^2 ∂ν :=
        integral_congr_ae (hNormAE.mono fun _ h => h.symm)
      _ = ‖Y‖^2 := (norm_L2_sq Y).symm
      _ = score t := by
        rw [hNorm]
        simp only [score,hCoordinate]
  have hFSq : Integrable (fun w => ‖F w‖^2) (τ.prod ν) := by
    have hm : AEStronglyMeasurable (fun w => ‖F w‖^2) (τ.prod ν) :=
      (continuous_pow 2).comp_aestronglyMeasurable hF.norm
    refine (integrable_prod_iff hm).2 ⟨hSections.mono (fun _ h => h.1),?_⟩
    exact hScore.congr (hSections.mono fun t ht => by
      rw [← ht.2]
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => (Real.norm_of_nonneg (sq_nonneg ‖F (t,ξ)‖)).symm)
  have hMem : MemLp F 2 (τ.prod ν) := (memLp_two_iff_integrable_sq_norm hF).2 hFSq
  let J := hMem.toLp F
  let G := P J
  refine ⟨G,?_,?_⟩
  · filter_upwards [productL2Slices_ae J,Measure.ae_ae_of_ae_prod hMem.coeFn_toLp,hF₀]
      with t hJ hF' hFourier
    filter_upwards [hJ,hF',hFourier] with ξ hj hf hφ
    change G t ξ = weight m ξ • (𝓕 (U [] t)) ξ
    have hJ' : G t ξ = J (t,ξ) := hj
    have hF'' : J (t,ξ) = F (t,ξ) := hf
    exact hJ'.trans (hF''.trans (congrArg (fun z : ℂ => weight m ξ • z) hφ))
  · calc
      ‖G‖^2 = ‖J‖^2 := congrArg (fun z : ℝ => z^2) (P.norm_map J)
      _ = ∫ w, ‖J w‖^2 ∂(τ.prod ν) := norm_L2_sq J
      _ = ∫ w, ‖F w‖^2 ∂(τ.prod ν) :=
        integral_congr_ae (hMem.coeFn_toLp.mono fun w hw => congrArg (fun z : ℂ => ‖z‖^2) hw)
      _ = ∫ t, (∫ ξ, ‖F (t,ξ)‖^2 ∂ν) ∂τ := integral_prod _ hFSq
      _ = ∫ t, score t ∂τ := integral_congr_ae (hSections.mono fun _ h => h.2)
      _ = _ := by
        dsimp only [score]
        rw [integral_finsetSum _ (fun k _ =>
          (integrable_finsetSum Finset.univ (fun I _ => hInt (W k I))).const_mul (m.choose k:ℝ))]
        apply Finset.sum_congr rfl
        intro k _
        rw [integral_const_mul,integral_finsetSum _ (fun I _ => hInt (W k I))]
        simp only [← norm_L2_sq,W]

end ChaplyginBlowup.Sobolev
