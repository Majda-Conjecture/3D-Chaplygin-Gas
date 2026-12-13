import ChaplyginBlowup.AcousticJacobiBesselTraceBound
import ChaplyginBlowup.AcousticBesselTimeBounds
import ChaplyginBlowup.FixedContinuousSobolevMultiplier

/-! At a fixed order the actual Jacobi value source uses the bounded
coefficient derivatives and the Bessel gain from the preceding order. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (besselGradientL2)

set_option maxHeartbeats 15000000 in
theorem exists_fixedJacobiValue_coordinateTrace
    {T a R C M : ℝ} (hT : 0 ≤ T) {v : SpaceTime → Space} (i : Fin 3) (n : ℕ)
    (U : Bool × Fin 3 → List Space → Trace T Sobolev.SpatialL2)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo n (fun l => U j l t))
    (hU₀ : ∀ j, U j [] (leftEndpoint hT) = 0)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hWord : ∀ j t (w : List (Fin 3)), w.length ≤ n → ‖U j (w.map axis) t‖ ≤ M) :
    let A (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    (∀ j t, ContDiff ℝ ∞ (A j t)) → (∀ j, HasContinuousBoundedSpatialDerivativesTo (n+1) (A j)) →
    (∀ j (w : List (Fin 3)), w.length ≤ n+1 → ∀ t x, ‖orderedDerivative (w.map axis) (A j t) x‖ ≤ C) →
    ∃ G : List Space → Trace T ScalarL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => G l t)) ∧
      G [] (leftEndpoint hT) = 0 ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          ((besselGradientL2 j.2 (U j [] t)) x).re) ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 →
        ‖G (w.map axis)‖ ≤ (2:ℝ)^(3*(n+1))*18*(C*M) := by
  intro A hA hJets hCap
  choose V hV hVbase hV₀ hVnorm using fun j : Bool × Fin 3 =>
    exists_besselGradientTrace_wordMaximum hT n j.2 (U j) (hU j) (hU₀ j)
  have hUmax (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (k : ℕ) (hk : k ≤ n) :
      spatialWordMaximum (fun l => U j l t) k ≤ M := by
    apply Finset.sup'_le
    intro f _
    exact hWord j t (List.ofFn f) (by simpa only [List.length_ofFn] using hk)
  have hBound (j : Bool × Fin 3) (w : List (Fin 3)) (hw : w.length ≤ n+1) :
      ‖V j (w.map axis)‖ ≤ 3*M := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have h := (norm_weakWord_le_maximum (fun l => V j l t) w.get).trans (hVnorm j t w.length hw)
    rw [List.ofFn_get] at h
    exact h.trans (mul_le_mul (Sobolev.besselGradient_coordinate_bound_le_three j.2)
      (hUmax j t _ (min_le_right _ _)) (spatialWordMaximum_nonneg _ _) (by norm_num))
  have hVtotal (j : Bool × Fin 3) : ‖spatialSobolevTraceSize (V j) (n+1)‖ ≤ (2:ℝ)^(n+1)*(3*M) :=
    spatialSobolevTraceSize_le_of_wordBounds _ _ (by positivity) (fun k hk f =>
      hBound j (List.ofFn f) (by simpa only [List.length_ofFn] using hk))
  choose W hW hW₀ using fun j => exists_trace_spatialJets_of_finiteMultiplier (A j) (hA j) (hJets j) (V j) (hV j)
  have hWtotal (j : Bool × Fin 3) :
      ‖spatialSobolevTraceSize (W j) (n+1)‖ ≤ (2:ℝ)^(3*(n+1))*3*(C*M) := by
    have h := norm_spatialSobolevTraceSize_le_of_fixedMultiplier (A j) (hA j) (hJets j)
      hC (hCap j) (V j) (W j) (hV j) (hW j) (hW₀ j)
    refine h.trans ((mul_le_mul_of_nonneg_left (hVtotal j) (by positivity)).trans_eq ?_)
    rw [show 3*(n+1) = 2*(n+1)+(n+1) by omega,pow_add]
    ring
  let S (l : List Space) : Trace T Sobolev.SpatialL2 :=
    ⟨fun t => ∑ j, W j l t, continuous_finsetSum _ (fun j _ => (W j l).continuous)⟩
  let Re := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let G (l : List Space) : Trace T ScalarL2 := Re.compLeftContinuous ℝ (Icc (0:ℝ) T) (S l)
  refine ⟨G,?_,?_,?_,?_⟩
  · intro t l e hl
    have hS : IsSpatialWeakDerivative e (S l t) (S (e::l) t) := by
      intro φ
      simp only [S,ContinuousMap.coe_mk,sum_inner,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hW j t l e hl φ)
    exact hS.compLpL Complex.reCLM
  · let t := leftEndpoint hT
    have hZero (j : Bool × Fin 3) : W j [] t = 0 := by
      apply Lp.ext
      have h := hW₀ j t
      rw [hV₀ j] at h
      filter_upwards [h,Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx hz
      change W j [] t x = (0:Sobolev.SpatialL2) x
      change ((0:Sobolev.SpatialL2) : Space → ℂ) x = (0:ℂ) at hz
      rw [hx,hz,map_zero]
    change Re (∑ j, W j [] t) = 0
    simp only [hZero,Finset.sum_const_zero,map_zero]
  · intro t
    have hWa (j : Bool × Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        W j [] t x = A j t x ((besselGradientL2 j.2 (U j [] t)) x) := by
      rw [← hVbase j t]
      exact hW₀ j t
    have hSa : ∀ᵐ x ∂(volume : Measure Space), S [] t x = ∑ j : Bool × Fin 3, W j [] t x :=
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Bool × Fin 3 => W j [] t)
    filter_upwards [Complex.reCLM.coeFn_compLpL (S [] t),hSa,ae_all_iff.mpr hWa] with x hx he hTerms
    change Re (S [] t) x = _
    rw [hx,he,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hTerms j]
    simp [A]
  · intro w hw
    have hReCLM : ‖Complex.reCLM‖ ≤ 1 := by
      apply Complex.reCLM.opNorm_le_bound zero_le_one
      intro z
      simpa only [Complex.reCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_re_le_norm z
    have hRe : ‖Re‖ ≤ 1 :=
      (Complex.reCLM.norm_compLpL_le (p := 2) (μ := (volume : Measure Space))).trans hReCLM
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖Re (∑ j, W j (w.map axis) t)‖ ≤ _
    have hTerms (j : Bool × Fin 3) : ‖W j (w.map axis) t‖ ≤ (2:ℝ)^(3*(n+1))*3*(C*M) := by
      have h := norm_coordinate_traceWord_le_sobolevTraceSize (W j) hw w.get
      rw [List.ofFn_get] at h
      exact (((W j (w.map axis)).norm_coe_le_norm t).trans h).trans (hWtotal j)
    calc
      _ ≤ ‖∑ j, W j (w.map axis) t‖ := ((Re.le_of_opNorm_le hRe _).trans_eq (one_mul _))
      _ ≤ ∑ _j : Bool × Fin 3, (2:ℝ)^(3*(n+1))*3*(C*M) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hTerms j)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
          nsmul_eq_mul]; ring

end ChaplyginBlowup.Acoustic
