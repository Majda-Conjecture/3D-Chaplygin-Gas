import ChaplyginBlowup.TransverseFullTraceOfFrameTraces
import ChaplyginBlowup.TransverseHistoryBoundAtActivation
import ChaplyginBlowup.LinearEvolutionSmoothParameterTrace
import ChaplyginBlowup.TransverseParameterCarlemanOnSlab

/-! Construct the actual transverse solution and apply the all-order slab
bound to that very solution. Quantitative input uses the original Gram
projection of the given physical force and the original frame generator. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {D E F ι V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 29000000 in
theorem exists_transverse_parameterCarleman_of_frameTraces
    {ν₂ νTop : Measure V} [IsFiniteMeasure ν₂] [IsFiniteMeasure νTop] [IsSeparable ν₂]
    {T C Kf L Qmax Q₁max J Bder H₀ Ader r : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hQ₁max : 0 ≤ Q₁max) (hJ : 0 ≤ J)
    (hBder : 0 ≤ Bder) (hH₀ : 0 ≤ H₀) (hAder : 0 ≤ Ader) (hr : 0 < r)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    {O S : Set D} (hO : IsOpen O) (hS : IsCompact S) (hSO : S ⊆ O)
    (label : V → D) (hLabel : Continuous label) (hLabelS : ∀ x, label x ∈ S) (d : ι → D)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V₀ H : D → Trace T (F →L[ℝ] F))
    (f : D → Trace T F) (a : D → E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hf : ContDiffOn ℝ ∞ f O) (ha : ContDiffOn ℝ ∞ a O)
    (hFrame : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → Q₁ x t = (V₀ x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s:ℝ),
      HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
        (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
          (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V₀ x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H x t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q x t z‖)
    (hQBound : ∀ x ∈ S, ‖Q x‖ ≤ Qmax) (hQ₁Bound : ∀ x ∈ S, ‖Q₁ x‖ ≤ Q₁max) :
    let hT := s.property.1.trans s.property.2
    let P (x : D) (t : Icc (0:ℝ) T) := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
    let B₀ (x : D) (t : Icc (0:ℝ) T) := -(2:ℝ) • (P x t).comp (Q₁ x t)
    let g₀ (x : D) (t : Icc (0:ℝ) T) := P x t (f x t)
    let gJet (m : ℕ) (t : Icc (0:ℝ) T) (z : V) := (q t)⁻¹ • orderedWordJet d (fun x => g₀ x t) (label z) m
    let aJet (m : ℕ) (z : V) := orderedWordJet d a (label z) m
    (∀ x ∈ S, ∀ (B : Trace T (E →L[ℝ] E)) (U : Evolution T hT B), (∀ t, B t = B₀ x t) →
      ∀ l t : Icc (0:ℝ) T, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*q t/q l) →
    (∀ j > 0, ∀ (t : Icc (0:ℝ) T) (z : V),
      ‖orderedWordJet d (fun x => B₀ x t) (label z) j‖ ≤ Bder*weight j Ader r) →
    (∀ m t, lpNorm (aJet m) 2 ν₂+lpNorm (aJet m) ∞ νTop+
      (lpNorm (gJet m t) 2 ν₂+lpNorm (gJet m t) ∞ νTop) ≤ H₀*weight m Ader r) →
    let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
    let Amax := 2*Kf*Q₁max
    let K := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/κ))
    let D₀ := 1+K*(Real.sqrt s*Amax)
    let K₀ := (1+J)*max (max 1 D₀) (2*(K*Real.sqrt s+(T-(s:ℝ))))
    ∃ W : D → Trace T E, ContDiffOn ℝ ∞ W O ∧
      (∀ x ∈ O,
        (0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x) ∧
        ((s:ℝ) = 0 → W x s = a x) ∧
        ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (W x))
          (B₀ x t (W x t)+g₀ x t) (Icc 0 T) (t:ℝ)) ∧
      ∀ m t, let w (z : V) := (q t)⁻¹ • orderedWordJet d (fun x => W x t) (label z) m
        MemLp w 2 ν₂ ∧ MemLp w ∞ νTop ∧
          lpNorm w 2 ν₂+lpNorm w ∞ νTop ≤ 2*K₀*H₀*weight m Ader (2*r*(1+K₀*Bder)) := by
  intro hT P B₀ g₀ gJet aJet hProp hCoeff hData κ Amax K D₀ K₀
  obtain ⟨A,g,U,i,W,hA,hg,hi,hSolved⟩ := exists_transverse_fullTrace_of_frameTraces s hC hKf hL hGap hO
    Q Q₁ V₀ H f a hQ hQ₁ hf ha hFrame hD hD₁ hV hH hFiber
  have hId (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) : A x t = B₀ x t ∧ g x t = g₀ x t :=
    (hSolved x hx).1.2.2 t
  have hWSmooth : ContDiffOn ℝ ∞ W O := Evolution.contDiffOn_of_anchoredForcedTrace hO s A i g W hA hi hg U
    (fun x hx => (hSolved x hx).2.2.2.1) (fun x hx => (hSolved x hx).2.2.2.2.1)
  have hAMax : 0 ≤ Amax := by dsimp only [Amax]; positivity
  have hs₀ : 0 ≤ (s : ℝ) := s.property.1
  have hκ : 0 < κ := by
    dsimp only [κ]
    have hbase : 0 < 1 + ((s : ℝ) / Real.pi) * L :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg hs₀ Real.pi_pos.le) hL)
    exact div_pos hGap (mul_pos (pow_pos hKf _) (pow_pos hbase _))
  have hK : 0 ≤ K := by
    change 0 ≤ 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/κ))
    positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hLabelO (z : V) : label z ∈ O := hSO (hLabelS z)
  have hABound (x : D) (hx : x ∈ S) : ‖A x‖ ≤ Amax :=
    ((hSolved x (hSO hx)).1.1).trans (mul_le_mul_of_nonneg_left (hQ₁Bound x hx) (by positivity))
  have hHist (hs : 0 < (s:ℝ)) (z : V) :=
    (transverseHistory_prescribedMean_bound_at_activation s hs hC hKf hL hGap hQmax hAMax
      (Q (label z)) (Q₁ (label z)) (V₀ (label z)) (H (label z)) (A (label z))
      (hFrame _ (hLabelO z)) (hD _ (hLabelO z)) (hD₁ _ (hLabelO z)) (hV _ (hLabelO z)) (hH _ (hLabelO z))
      (fun t _ => hFiber _ (hLabelO z) t) (hQBound _ (hLabelS z)) (hABound _ (hLabelS z))
      (fun t _ => (hId _ (hLabelO z) t).1)).2.2
  have hCoeff' (j : ℕ) (hj : 0 < j) (t : Icc (0:ℝ) T) (z : V) :
      ‖orderedWordJet d (fun x => A x t) (label z) j‖ ≤ Bder*weight j Ader r := by
    have he : orderedWordJet d (fun x => A x t) (label z) j = orderedWordJet d (fun x => B₀ x t) (label z) j := by
      apply PiLp.ext
      intro w
      exact orderedDerivative_congr hO _ (fun x hx => (hId x hx t).1) (hLabelO z)
    rw [he]
    exact hCoeff j hj t z
  have hb := transverse_parameterCarleman_on_slab_of_data_bounds (ν₂ := ν₂) (νTop := νTop)
    s hD₀ hK hJ hBder hH₀ hAder hr q hq hqHistory hO hS hSO label hLabel hLabelS d A W g a
    hA hWSmooth hg ha (fun hs x hx => (hSolved x hx).2.1 hs) (fun hs x hx => (hSolved x hx).2.2.1 hs)
    (fun x hx => (hSolved x hx).2.2.2.2.1) hHist (fun z => U (label z))
    (fun z => hProp _ (hLabelS z) (A (label z)) (U (label z)) (fun t => (hId _ (hLabelO z) t).1)) hCoeff'
  have hInput (m : ℕ) (t : Icc (0:ℝ) T) :
      let a' (z : V) := (WithLp.toLp 2 (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m a O (label z) (d ∘ w)) : FiniteL2Array (Fin m → ι) E)
      let g' (z : V) := (q t)⁻¹ • (finiteL2Trace (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m g O (label z) (d ∘ w))) t
      lpNorm a' 2 ν₂+lpNorm a' ∞ νTop+(lpNorm g' 2 ν₂+lpNorm g' ∞ νTop) ≤ H₀*weight m Ader r := by
    intro a' g'
    have hea : a' = aJet m := by
      funext z
      apply PiLp.ext
      intro w
      exact iteratedFDerivWithin_apply_orderedWord hO ha m (d ∘ w) (hLabelO z)
    have heg : g' = gJet m t := by
      funext z
      apply congrArg (fun v : FiniteL2Array (Fin m → ι) E => (q t)⁻¹ • v)
      rw [finiteL2Trace_parameterJets_apply t hO (hLabelO z) d hg m]
      apply PiLp.ext
      intro w
      exact orderedDerivative_congr hO _ (fun x hx => (hId x hx t).2) (hLabelO z)
    rw [hea,heg]
    exact hData m t
  have hOut := hb hInput
  refine ⟨W,hWSmooth,?_,?_⟩
  · intro x hx
    exact ⟨(hSolved x hx).2.1,(hSolved x hx).2.2.1,fun t => by
      rw [← (hId x hx t).1, ← (hId x hx t).2]
      exact (hSolved x hx).2.2.2.2.1 t⟩
  · intro m t
    have he : (fun z : V => (q t)⁻¹ • finiteL2Trace (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m W O (label z) (d ∘ w)) t) =
        fun z => (q t)⁻¹ • orderedWordJet d (fun x => W x t) (label z) m := by
      funext z
      exact congrArg (fun v : FiniteL2Array (Fin m → ι) E => (q t)⁻¹ • v)
        (finiteL2Trace_parameterJets_apply t hO (hLabelO z) d hWSmooth m)
    simpa only [he] using hOut m t

end ChaplyginBlowup.Ray
