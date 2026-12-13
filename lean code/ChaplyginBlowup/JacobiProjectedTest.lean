import ChaplyginBlowup.PiolaTimeGraphs
import ChaplyginBlowup.TimeInnerParts
import ChaplyginBlowup.JacobiVelocityPairing

/-! The Jacobi variational identity on the mass-scaled graph gives the projected velocity tests. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3100000 in
/-- Change each test to the fixed Piola subspace, and transfer the
displacement equation to the momentum of the genuine velocity. -/
theorem exists_projectedJacobiTests {T : ℝ} (hT : 0 < T) (V : Submodule ℝ E) [CompleteSpace V]
    (F P A A' R : ℝ → E →L[ℝ] E)
    (hF : ContinuousOn F (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T))
    (hA : ContinuousOn A (Icc 0 T)) (hA' : ContinuousOn A' (Icc 0 T))
    (hR : ContinuousOn R (Icc 0 T))
    (hFD : ∀ t ∈ Ioo 0 T, HasDerivAt F (A t * F t) t)
    (hPD : ∀ t ∈ Ioo 0 T, HasDerivAt P (-(P t * A t)) t)
    (hAD : ∀ t ∈ Ioo 0 T, HasDerivAt A (A' t) t)
    (hPF : ∀ t ∈ Icc 0 T, P t * F t = 1) (hFP : ∀ t ∈ Icc 0 T, F t * P t = 1)
    (hRA : ∀ t ∈ Icc 0 T, ∀ x : E, R t (A t x) = A t (R t x))
    (M J J' K Γ B : TimeL2 T E →L[ℝ] TimeL2 T E)
    (hM : ∀ x : TimeL2 T E, (M x : ℝ → E) =ᵐ[timeMeasure T] fun t => R t (x t))
    (hJ : ∀ x : TimeL2 T E, (J x : ℝ → E) =ᵐ[timeMeasure T] fun t => A t (x t))
    (hJ' : ∀ x : TimeL2 T E, (J' x : ℝ → E) =ᵐ[timeMeasure T] fun t => A' t (x t))
    (hMassGraph : ∀ w : Graph T E, w ∈ H10 (E := E) T →
      WithLp.toLp 2 (M w.fst, M w.snd - Γ (M w.fst)) ∈ H10 (E := E) T)
    (hK : ∀ x, K x = Γ (J x) + Γ (J x) - (J' x + J (J x)))
    (hComm : ∀ x, J (Γ x) = Γ (J x))
    (hSym : ∀ x y, ⟪x, Γ y⟫ = ⟪Γ x, y⟫)
    (z : Graph T E) (hz : z ∈ H10 (E := E) T)
    (hDiv : ∀ᵐ t ∂timeMeasure T, P t (z.fst t) ∈ V)
    (G₀ G₁ : TimeL2 T E)
    (hEq : ∀ w : Graph T E, w ∈ H10 (E := E) T →
      (∀ᵐ t ∂timeMeasure T, P t (w.fst t) ∈ V) →
      let χ := M w.fst
      let d := M w.snd
      ⟪M z.snd,d⟫ - ⟪K (M z.fst),χ⟫ + ⟪B (M z.snd),χ⟫ - ⟪B (J (M z.fst)),χ⟫ =
        -⟪G₀,χ⟫ + ⟪G₁,d⟫) :
    let W (t : ℝ) : V →L[ℝ] E := (R t).comp ((F t).comp V.subtypeL)
    ∃ U : TimeL2 T V →L[ℝ] TimeL2 T E,
      (∀ q : TimeL2 T V, (U q : ℝ → E) =ᵐ[timeMeasure T] fun t => W t (q t)) ∧
      ∃ η : Graph T V, η ∈ H10 (E := V) T ∧
        U η.snd = M z.snd - J (M z.fst) ∧
        let u := U η.snd
        let f := G₀ - J.adjoint G₁ - (J - J.adjoint - B) u
        ∀ θ : Graph T V, θ ∈ H10 (E := V) T →
          ⟪u - G₁, U θ.snd⟫ + ⟪f, U θ.fst⟫ = 0 := by
  intro W
  have hW : ContinuousOn W (Icc 0 T) := hR.clm_comp (hF.clm_comp continuousOn_const)
  obtain ⟨U, hU⟩ := exists_timeOperator_action W hW
  obtain ⟨η,hη,hηRep⟩ := exists_piolaTimeGraph hT V P A hP hA hPD z hz hDiv
  let z₀ := M z.fst
  let z₁ := M z.snd
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hηVel : U η.snd = z₁ - J z₀ := by
    apply Lp.ext
    filter_upwards [hU η.snd, hηRep, hM z.snd, hM z.fst, hJ z₀, Lp.coeFn_sub z₁ (J z₀), ht]
      with t hUt hηt hMz₁ hMz₀ hJt hsub ht
    change (z₁ - J z₀) t = z₁ t - J z₀ t at hsub
    change z₀ t = R t (z.fst t) at hMz₀
    change z₁ t = R t (z.snd t) at hMz₁
    rw [hUt, hsub, hMz₁, hJt, hMz₀]
    change R t (F t (↑(η.snd t) : E)) = R t (z.snd t) - A t (R t (z.fst t))
    rw [hηt.2]
    have hInv (x : E) : F t (P t x) = x := by
      change (F t * P t) x = x
      rw [hFP t ht, one_apply_eq_self]
    rw [hInv, map_sub, hRA t ht]
  refine ⟨U,hU,η,hη,hηVel,?_⟩
  intro u f θ hθ
  obtain ⟨w,hw,hWrep⟩ := exists_inversePiolaTimeTest hT V F P A hF hA hFD hPF θ hθ
  let χ := M w.fst
  let d := M w.snd
  have hWDiv : ∀ᵐ t ∂timeMeasure T, P t (w.fst t) ∈ V := hWrep.mono fun _ h => h.1
  have hχ : χ = U θ.fst := by
    apply Lp.ext
    filter_upwards [hM w.fst, hU θ.fst, hWrep] with t hMt hUt hw
    change M w.fst t = U θ.fst t
    rw [hMt, hUt, hw.2.1]
    rfl
  have hd : d = U θ.snd + J χ := by
    apply Lp.ext
    filter_upwards [hM w.snd, hU θ.snd, hWrep, hJ χ, hU θ.fst,
      Lp.coeFn_add (U θ.snd) (J χ), ht] with t hm hu hwt hj huf hadd ht
    change (U θ.snd + J χ) t = U θ.snd t + J χ t at hadd
    change M w.snd t = (U θ.snd + J χ) t
    rw [hm, hadd, hu, hj, hχ, huf, hwt.2.2]
    change R t (A t (F t (θ.fst t : V)) + F t (θ.snd t : V)) =
      R t (F t (θ.snd t : V)) + A t (R t (F t (θ.fst t : V)))
    rw [map_add, hRA t ht, add_comm]
  let zN := WithLp.toLp 2 (z₀,z₁ - Γ z₀)
  let wN := WithLp.toLp 2 (χ,d - Γ χ)
  have hzN : zN ∈ H10 (E := E) T := hMassGraph z hz
  have hwN : wN ∈ H10 (E := E) T := hMassGraph w hw
  let w₁ : H10 (E := E) T := ⟨wN,hwN⟩
  let Az := timeOperatorProductGraph J J' zN
  have hAz : Az ∈ H1 (E := E) T :=
    timeOperatorProductGraph_mem_H1 hT A A' hA hA' hAD J J' hJ hJ' (H10_le_H1 T hzN)
  have hParts := H1_inner_time_parts hT (⟨Az,hAz⟩ : H1 (E := E) T) (H10InH1 T w₁)
  obtain ⟨hLeft,hRight⟩ := H10_trace_endpoints hT w₁
  simp only [hLeft,hRight,inner_zero_right,sub_zero] at hParts
  change ⟪J' z₀ + J (z₁ - Γ z₀),χ⟫ + ⟪J z₀,d - Γ χ⟫ = 0 at hParts
  have hv := jacobi_pairing_to_velocity J J' K Γ B hK hComm hSym z₀ z₁ χ d hParts
  have he := hEq w hw hWDiv
  change ⟪z₁,d⟫ - ⟪K z₀,χ⟫ + ⟪B z₁,χ⟫ - ⟪B (J z₀),χ⟫ =
    -⟪G₀,χ⟫ + ⟪G₁,d⟫ at he
  have hVel := hv.symm.trans he
  change ⟪z₁ - J z₀,d⟫ - ⟪(J - B) (z₁ - J z₀),χ⟫ = -⟪G₀,χ⟫ + ⟪G₁,d⟫ at hVel
  rw [hd, ← hηVel, hχ] at hVel
  exact velocity_piola_weak_test J B (U η.snd) (U θ.fst) (U θ.snd) G₀ G₁ hVel

end ChaplyginBlowup.TimeSobolev
