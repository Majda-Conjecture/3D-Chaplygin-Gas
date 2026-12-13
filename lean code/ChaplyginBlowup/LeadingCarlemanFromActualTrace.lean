import ChaplyginBlowup.TransverseHistoryBoundAtActivation
import ChaplyginBlowup.TransverseParameterCarlemanOnSlab
import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator

/-! Apply the whole-window Carleman estimate to the actual leading trace
with its original localized prescribed datum and homogeneous equation. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {D E F ι V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 28500000 in
theorem leading_parameterCarleman_of_actualTrace
    {ν₂ νTop : Measure V} [IsFiniteMeasure ν₂] [IsFiniteMeasure νTop] [IsSeparable ν₂]
    {T C Kf L Qmax Amax J Bder H₀ Ader r : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hAmax : 0 ≤ Amax) (hJ : 0 ≤ J)
    (hBder : 0 ≤ Bder) (hH₀ : 0 ≤ H₀) (hAder : 0 ≤ Ader) (hr : 0 < r)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    {O S : Set D} (hO : IsOpen O) (hS : IsCompact S) (hSO : S ⊆ O)
    (label : V → D) (hLabel : Continuous label) (hLabelS : ∀ x, label x ∈ S) (d : ι → D)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V₀ H : D → Trace T (F →L[ℝ] F))
    (A : D → Trace T (E →L[ℝ] E)) (W : D → Trace T E) (a : D → E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (ha : ContDiffOn ℝ ∞ a O)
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
    (hQBound : ∀ x ∈ S, ‖Q x‖ ≤ Qmax) (hABound : ∀ x ∈ S, ‖A x‖ ≤ Amax)
    (hNorm : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      A x t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint).comp (Q₁ x t))
    (hMean : 0 < (s:ℝ) → ∀ x ∈ O,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x)
    (hInit : (s:ℝ) = 0 → ∀ x ∈ O, W x s = a x)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (W x)) (A x t (W x t)) (Icc 0 T) (t:ℝ)) :
    let hT := s.property.1.trans s.property.2
    (∀ x ∈ S, ∀ U : Evolution T hT (A x),
      ∀ l t : Icc (0:ℝ) T, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*q t/q l) →
    (∀ j > 0, ∀ (t : Icc (0:ℝ) T) (z : V),
      ‖orderedWordJet d (fun x => A x t) (label z) j‖ ≤ Bder*weight j Ader r) →
    (∀ m, let aJet (z : V) := orderedWordJet d a (label z) m
      lpNorm aJet 2 ν₂+lpNorm aJet ∞ νTop ≤ H₀*weight m Ader r) →
    let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
    let K := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/κ))
    let D₀ := 1+K*(Real.sqrt s*Amax)
    let K₀ := (1+J)*max (max 1 D₀) (2*(K*Real.sqrt s+(T-(s:ℝ))))
    ∀ m t, let w (z : V) := (q t)⁻¹ • orderedWordJet d (fun x => W x t) (label z) m
      MemLp w 2 ν₂ ∧ MemLp w ∞ νTop ∧
        lpNorm w 2 ν₂+lpNorm w ∞ νTop ≤ 2*K₀*H₀*weight m Ader (2*r*(1+K₀*Bder)) := by
  intro hT hProp hCoeff hData κ K D₀ K₀
  let g : D → Trace T E := fun _ => 0
  have hg : ContDiffOn ℝ ∞ g O := contDiffOn_const
  choose U _ using fun x : D => Evolution.exists_of_continuousGenerator hT (A x)
  have hLabelO (z : V) : label z ∈ O := hSO (hLabelS z)
  have hκ : 0 < κ := by
    dsimp only [κ]
    have hBase : 0 < 1+((s:ℝ)/Real.pi)*L :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg s.property.1 Real.pi_pos.le) hL)
    exact div_pos hGap (mul_pos (pow_pos hKf _) (pow_pos hBase _))
  have hClock : 0 ≤ (s : ℝ) / Real.pi := div_nonneg s.property.1 Real.pi_pos.le
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hHist (hs : 0 < (s:ℝ)) (z : V) :=
    (transverseHistory_prescribedMean_bound_at_activation s hs hC hKf hL hGap hQmax hAmax
      (Q (label z)) (Q₁ (label z)) (V₀ (label z)) (H (label z)) (A (label z))
      (hFrame _ (hLabelO z)) (hD _ (hLabelO z)) (hD₁ _ (hLabelO z)) (hV _ (hLabelO z)) (hH _ (hLabelO z))
      (fun t _ => hFiber _ (hLabelO z) t) (hQBound _ (hLabelS z)) (hABound _ (hLabelS z))
      (fun t _ => hNorm _ (hLabelO z) t)).2.2
  have hRate' (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT (W x)) ((traceClmApply T (A x) (W x)+g x) t) (Icc 0 T) (t:ℝ) := by
    simpa only [g,ContinuousMap.add_apply,ContinuousMap.zero_apply,add_zero,traceClmApply_apply] using hRate x hx t
  have hb := transverse_parameterCarleman_on_slab_of_data_bounds (ν₂ := ν₂) (νTop := νTop)
    s hD₀ hK hJ hBder hH₀ hAder hr q hq hqHistory hO hS hSO label hLabel hLabelS d A W g a
    hA hW hg ha hMean hInit hRate' hHist (fun z => U (label z))
    (fun z => hProp _ (hLabelS z) (U (label z))) hCoeff
  have hInput (m : ℕ) (t : Icc (0:ℝ) T) :
      let a' (z : V) := (WithLp.toLp 2 (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m a O (label z) (d ∘ w)) : FiniteL2Array (Fin m → ι) E)
      let g' (z : V) := (q t)⁻¹ • (finiteL2Trace (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m g O (label z) (d ∘ w))) t
      lpNorm a' 2 ν₂+lpNorm a' ∞ νTop+(lpNorm g' 2 ν₂+lpNorm g' ∞ νTop) ≤ H₀*weight m Ader r := by
    intro a' g'
    have hea : a' = fun z => orderedWordJet d a (label z) m := by
      funext z
      apply PiLp.ext
      intro w
      exact iteratedFDerivWithin_apply_orderedWord hO ha m (d ∘ w) (hLabelO z)
    have heg : g' = 0 := by
      funext z
      change (q t)⁻¹ • finiteL2Trace (fun w : Fin m → ι =>
        iteratedFDerivWithin ℝ m g O (label z) (d ∘ w)) t = 0
      rw [finiteL2Trace_parameterJets_apply t hO (hLabelO z) d hg m]
      apply PiLp.ext
      intro w
      change (q t)⁻¹ • orderedDerivative (List.ofFn (d ∘ w)) (fun _ : D => (0:E)) (label z) = 0
      rw [orderedDerivative_zero, Pi.zero_apply, smul_zero]
    rw [hea,heg]
    simpa only [lpNorm_zero,zero_add,add_zero] using hData m
  have hOut := hb hInput
  intro m t
  have he : (fun z : V => (q t)⁻¹ • finiteL2Trace (fun w : Fin m → ι =>
      iteratedFDerivWithin ℝ m W O (label z) (d ∘ w)) t) =
      fun z => (q t)⁻¹ • orderedWordJet d (fun x => W x t) (label z) m := by
    funext z
    exact congrArg (fun v : FiniteL2Array (Fin m → ι) E => (q t)⁻¹ • v)
      (finiteL2Trace_parameterJets_apply t hO (hLabelO z) d hW m)
  simpa only [he] using hOut m t

end ChaplyginBlowup.Ray
