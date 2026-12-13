import ChaplyginBlowup.TransverseJoinedParameterJets
import ChaplyginBlowup.TransverseFrozenJetSliceLeibniz
import ChaplyginBlowup.TransverseParameterCarleman

/-! The manuscript's Carleman induction for the same ordered derivatives
on the whole slab. The coefficient and direct-data bounds enter with the
original derivative weights. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev EulerLinearDuhamel DerivativeWeight

variable {D E ι V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 24000000 in
theorem transverse_parameterCarleman_on_slab_of_data_bounds
    {ν₂ νTop : Measure V} [IsFiniteMeasure ν₂] [IsFiniteMeasure νTop] [IsSeparable ν₂]
    {T C K J B H Ader r : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hH : 0 ≤ H) (hAder : 0 ≤ Ader) (hr : 0 < r)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    {O L : Set D} (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O)
    (label : V → D) (hLabel : Continuous label) (hLabelL : ∀ x, label x ∈ L)
    (d : ι → D) (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E) (a : D → E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (ha : ContDiffOn ℝ ∞ a O)
    (hMean : 0 < (s:ℝ) → ∀ y ∈ O,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W y))) = (s:ℝ) • a y)
    (hInitial : (s:ℝ) = 0 → ∀ y ∈ O, W y s = a y)
    (hRate : ∀ y ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W y))
      ((traceClmApply T (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    (hHistory : 0 < (s:ℝ) → ∀ (z : V) (u f : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 (A (label z))) u+f) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 f‖)
    (U : ∀ z : V, Evolution T (s.property.1.trans s.property.2) (A (label z)))
    (hProp : ∀ z (s' t : Icc (0:ℝ) T), s ≤ s' → s' ≤ t → ‖(U z).propagator t s'‖ ≤ J*q t/q s')
    (hCoeff : ∀ j > 0, ∀ (t : Icc (0:ℝ) T) (z : V),
      ‖orderedWordJet d (fun y => A y t) (label z) j‖ ≤ B*weight j Ader r) :
    let jet (u : D → Trace T E) (m : ℕ) (x : D) := finiteL2Trace
      (fun w : Fin m → ι => iteratedFDerivWithin ℝ m u O x (d ∘ w))
    let gJet (m : ℕ) (t : Icc (0:ℝ) T) (z : V) := (q t)⁻¹ • jet g m (label z) t
    let aJet (m : ℕ) (z : V) := (WithLp.toLp 2 (fun w : Fin m → ι =>
      iteratedFDerivWithin ℝ m a O (label z) (d ∘ w)) : FiniteL2Array (Fin m → ι) E)
    let wJet (m : ℕ) (t : Icc (0:ℝ) T) (z : V) := (q t)⁻¹ • jet W m (label z) t
    let K₀ := (1+J)*max (max 1 C) (2*(K*Real.sqrt s+(T-(s:ℝ))))
    (∀ m t, lpNorm (aJet m) 2 ν₂+lpNorm (aJet m) ∞ νTop+
      (lpNorm (gJet m t) 2 ν₂+lpNorm (gJet m t) ∞ νTop) ≤ H*weight m Ader r) →
    ∀ m t, MemLp (wJet m t) 2 ν₂ ∧ MemLp (wJet m t) ∞ νTop ∧
      lpNorm (wJet m t) 2 ν₂+lpNorm (wJet m t) ∞ νTop ≤ 2*K₀*H*weight m Ader (2*r*(1+K₀*B)) := by
  intro jet gJet aJet wJet K₀ hData
  let η := K*Real.sqrt s+(T-(s:ℝ))
  let D₀ (m : ℕ) := lpNorm (aJet m) 2 ν₂+lpNorm (aJet m) ∞ νTop
  let X (m : ℕ) (t : Icc (0:ℝ) T) := lpNorm (wJet m t) 2 ν₂+lpNorm (wJet m t) ∞ νTop
  let R (x y : D) := traceClmApply T (A y-A x) (W y)+g y
  let f (m : ℕ) (t : Icc (0:ℝ) T) (z : V) := (q t)⁻¹ • jet (R (label z)) m (label z) t
  let b (j : ℕ) := B*weight j Ader r
  have hb (j : ℕ) : 0 ≤ b j := by dsimp only [b,weight]; positivity
  have hFinite (ν : Measure V) [IsFiniteMeasure ν] (p : ℝ≥0∞) (m : ℕ) :
      ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ t : Icc (0:ℝ) T, MemLp (wJet m t) p ν ∧ lpNorm (wJet m t) p ν ≤ L₀ := by
    have hc : ContinuousOn (jet W m) O := continuousOn_finiteL2Trace_parameterJets hO.uniqueDiffOn d W hW m
    exact exists_uniform_normalized_trace_slice_bound (ν := ν) p q hq hL label hLabel hLabelL (jet W m) (hc.mono hLO)
  have hBdd (m : ℕ) : BddAbove (Set.range (X m)) := by
    obtain ⟨D₂,_,h₂⟩ := hFinite ν₂ 2 m
    obtain ⟨Dtop,_,hTop⟩ := hFinite νTop ∞ m
    refine ⟨D₂+Dtop, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact add_le_add (h₂ t).2 (hTop t).2
  let u (m : ℕ) := sSup (Set.range (X m))
  have hUpper (m : ℕ) (t : Icc (0:ℝ) T) : X m t ≤ u m := le_csSup (hBdd m) (mem_range_self t)
  have hNonneg (m : ℕ) : 0 ≤ u m := (add_nonneg lpNorm_nonneg lpNorm_nonneg).trans (hUpper m s)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by positivity) (zero_le_one.trans ((le_max_left 1 C).trans (le_max_left _ _)))
  have hRec (m : ℕ) : u m ≤ K₀*(H*weight m Ader r+B*(∑ j ∈ range m,
      (m.choose (j+1):ℝ)*weight (j+1) Ader r*u (m-(j+1)))) := by
    let P := ∑ j ∈ range m, (m.choose (j+1):ℝ)*weight (j+1) Ader r*u (m-(j+1))
    let M := H*weight m Ader r-D₀ m+B*P
    have hDataRem (t : Icc (0:ℝ) T) : lpNorm (gJet m t) 2 ν₂+lpNorm (gJet m t) ∞ νTop ≤ H*weight m Ader r-D₀ m := by
      apply (le_sub_iff_add_le).mpr
      rw [add_comm]
      exact hData m t
    have hP : 0 ≤ P := by
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by unfold weight; positivity)) (hNonneg _)
    have hM : 0 ≤ M := add_nonneg ((add_nonneg lpNorm_nonneg lpNorm_nonneg).trans (hDataRem s)) (mul_nonneg hB hP)
    have hSlice (ν : Measure V) [IsFiniteMeasure ν] (p : ℝ≥0∞) (hp : 1 ≤ p) (t : Icc (0:ℝ) T) :
        MemLp (f m t) p ν ∧ lpNorm (f m t) p ν ≤ lpNorm (gJet m t) p ν+∑ j ∈ range m,
          ((m.choose (j+1):ℝ)*b (j+1))*lpNorm (wJet (m-(j+1)) t) p ν :=
      normalized_frozen_jet_slice_leibniz (ν := ν) hp t q hq hO hL hLO label hLabel hLabelL
        d A W g hA hW hg m b hb (fun j hj _ z => hCoeff j hj t z)
    have hForce (t : Icc (0:ℝ) T) : lpNorm (f m t) 2 ν₂+lpNorm (f m t) ∞ νTop ≤ M := by
      have h₂ := (hSlice ν₂ 2 (by norm_num) t).2
      have hTop := (hSlice νTop ∞ le_top t).2
      have hComm : (∑ j ∈ range m, ((m.choose (j+1):ℝ)*b (j+1))*X (m-(j+1)) t) ≤ B*P := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ ((m.choose (j+1):ℝ)*b (j+1))*u (m-(j+1)) :=
            mul_le_mul_of_nonneg_left (hUpper _ t) (mul_nonneg (Nat.cast_nonneg _) (hb _))
          _ = _ := by dsimp only [b]; ring
      calc
        _ ≤ _ := add_le_add h₂ hTop
        _ = lpNorm (gJet m t) 2 ν₂+lpNorm (gJet m t) ∞ νTop+
            ∑ j ∈ range m, ((m.choose (j+1):ℝ)*b (j+1))*X (m-(j+1)) t := by
          simp only [X, mul_add, Finset.sum_add_distrib]
          ring
        _ ≤ M := add_le_add (hDataRem t) hComm
    have hForcing₂ (t : Icc (0:ℝ) T) : lpNorm (f m t) 2 ν₂ ≤ M :=
      (le_add_of_nonneg_right lpNorm_nonneg).trans (hForce t)
    have hForcingTop (t : Icc (0:ℝ) T) : MemLp (f m t) ∞ νTop ∧ lpNorm (f m t) ∞ νTop ≤ M :=
      ⟨(hSlice νTop ∞ le_top t).1, (le_add_of_nonneg_left lpNorm_nonneg).trans (hForce t)⟩
    have hJoin := joined_transverse_parameterJets_le_of_relative_propagator (ν₂ := ν₂) (νTop := νTop)
      s hC hK hJ hM hM q hq hqHistory hO hL hLO label hLabel hLabelL d A W g a hA hW hg ha
      hMean hInitial hRate hHistory U hProp m hForcing₂ hForcingTop
    apply csSup_le ⟨X m s,mem_range_self s⟩
    rintro _ ⟨t,rfl⟩
    calc
      _ ≤ (1+J)*(max 1 C*D₀ m+η*(M+M)) := (hJoin t).2.2
      _ = (1+J)*(max 1 C*D₀ m+(2*η)*M) := by ring
      _ ≤ (1+J)*(max (max 1 C) (2*η)*D₀ m+max (max 1 C) (2*η)*M) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg lpNorm_nonneg lpNorm_nonneg))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)) (by positivity)
      _ = _ := by dsimp only [K₀,η,M,P]; ring
  have hFinal := transverseParameterCarleman_of_leibniz hK₀ hB hH hAder hr u hRec
  intro m t
  obtain ⟨_,_,h₂⟩ := hFinite ν₂ 2 m
  obtain ⟨_,_,hTop⟩ := hFinite νTop ∞ m
  exact ⟨(h₂ t).1, (hTop t).1, (hUpper m t).trans (hFinal m)⟩

end ChaplyginBlowup.Ray
