import ChaplyginBlowup.WeightedSoundPrincipalProductTraceTime

/-! Sum the three actual first-order products and both time Leibniz terms
in the sound-speed quadratic residual. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 40000000 in
theorem exists_weightedSoundBilinearTrace_with_timeDerivative :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T a R : ℝ} (hT : 0 < T), 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ (u u₁ v v₁ : Icc (0:ℝ) T → Space → AcousticFibre)
        (U U₁ V V₁ : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (u₁ t)) →
      (∀ t, ContDiff ℝ ∞ (v t)) → (∀ t, ContDiff ℝ ∞ (v₁ t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U₁ w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (U₁ [] t : Space → AcousticFibre) =ᵐ[volume] u₁ t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      (∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume] v₁ t) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U w)) (U₁ w t) (Icc 0 T) t) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (V w)) (V₁ w t) (Icc 0 T) t) →

      let B (i : Fin 3) (X Y : Icc (0:ℝ) T → Space → AcousticFibre) (t : Icc (0:ℝ) T) (x : Space) :=
        (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (X t x)
          (fderiv ℝ (Y t) x (axis i)-(conjugatingLogGradient a R x i) • Y t x)
      let D (b n : ℕ) (X Y : List Space → Trace T EnergySpace) :=
        max (‖spatialSobolevTraceSize X n‖*‖spatialSobolevTraceSize Y (b+1)‖)
          (‖spatialSobolevTraceSize X b‖*‖spatialSobolevTraceSize Y (n+1)‖)
      let H (n : ℕ) := C*(2:ℝ)^(5*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)
      ∃ W Q : List Space → Trace T EnergySpace,
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Q w t)) ∧
        (∀ t, (W [] t : Space → AcousticFibre) =ᵐ[volume] fun x => -(∑ i : Fin 3, B i u v t x)) ∧
        (∀ t, (Q [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
          -(∑ i : Fin 3, (B i u₁ v t x+B i u v₁ t x))) ∧
        (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (W w)) (Q w t) (Icc 0 T) t) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize W n‖ ≤ H n*D b n U V ∧
          ‖spatialSobolevTraceSize Q n‖ ≤ H n*(D b n U₁ V+D b n U V₁) := by
  obtain ⟨C,hC,hProd⟩ := exists_weightedSoundPrincipalProductTrace_with_timeDerivative
  refine ⟨3*C,by positivity,?_⟩
  intro T a R hT ha ha' hR u u₁ v v₁ U U₁ V V₁ hu hu₁ hv hv₁ hU hU₁ hV hV₁ hU₀ hU₁₀ hV₀ hV₁₀ hUt hVt B D H
  choose P L R' hP hL hR' hP₀ hL₀ hR'₀ hPt hNorm using fun i : Fin 3 =>
    hProd hT ha ha' hR i u u₁ v v₁ U U₁ V V₁ hu hu₁ hv hv₁ hU hU₁ hV hV₁ hU₀ hU₁₀ hV₀ hV₁₀ hUt hVt
  let Q' (i : Fin 3) (w : List Space) := L i w+R' i w
  let negSum (M : Fin 3 → List Space → Trace T EnergySpace) (w : List Space) := -(∑ i : Fin 3, M i w)
  let W := negSum P
  let Q := negSum Q'
  have hQ' (i : Fin 3) (m : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun w => Q' i w t) :=
    fun w e hw => (hL i m t w e hw).add (hR' i m t w e hw)
  have hSpatial (M : Fin 3 → List Space → Trace T EnergySpace)
      (hM : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => M i w t)) (m : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun w => negSum M w t) := by
    intro w e hw
    have hsum : IsSpatialWeakDerivative e (∑ i : Fin 3, M i w t) (∑ i : Fin 3, M i (e::w) t) := by
      simp only [Fin.sum_univ_three]
      exact ((hM 0 m t w e hw).add (hM 1 m t w e hw)).add (hM 2 m t w e hw)
    have hZero : IsSpatialWeakDerivative (K := AcousticFibre) e 0 0 := by
      intro φ
      simp
    simpa only [negSum,ContinuousMap.neg_apply,ContinuousMap.sum_apply,zero_sub] using hZero.sub hsum
  have hBase (M : Fin 3 → List Space → Trace T EnergySpace)
      (p : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre)
      (hM : ∀ i t, (M i [] t : Space → AcousticFibre) =ᵐ[volume] p i t)
      (t : Icc (0:ℝ) T) :
      (negSum M [] t : Space → AcousticFibre) =ᵐ[volume] fun x => -(∑ i : Fin 3, p i t x) := by
    have hAll : ∀ᵐ x ∂volume, ∀ i : Fin 3, M i [] t x = p i t x := ae_all_iff.mpr (fun i => hM i t)
    filter_upwards [hAll,Lp.coeFn_finsetSum Finset.univ (fun i => M i [] t),
      Lp.coeFn_neg (∑ i : Fin 3, M i [] t)] with x h hx hy
    change ((-(∑ i : Fin 3, M i [] t)) : EnergySpace) x = _
    change ((-(∑ i : Fin 3, M i [] t)) : EnergySpace) x = -((∑ i : Fin 3, M i [] t) x) at hy
    rw [hy]
    congr 1
    exact hx.trans (by simp only [Finset.sum_apply,h])
  have hQ₀ (i : Fin 3) (t : Icc (0:ℝ) T) : (Q' i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => B i u₁ v t x+B i u v₁ t x := by
    filter_upwards [hL₀ i t,hR'₀ i t,Lp.coeFn_add (L i [] t) (R' i [] t)] with x hl hr hx
    change (L i [] t+R' i [] t) x = _
    change (L i [] t+R' i [] t) x = L i [] t x+R' i [] t x at hx
    rw [hx,hl,hr]
  refine ⟨W,Q,hSpatial P hP,hSpatial Q' hQ',hBase P (fun i => B i u v) hP₀,
    hBase Q' (fun i t x => B i u₁ v t x+B i u v₁ t x) hQ₀,?_,?_⟩
  · intro w t
    have h : HasDerivWithinAt (fun s => ∑ i : Fin 3, traceExtension hT.le (P i w) s)
        (∑ i : Fin 3, Q' i w t) (Icc 0 T) t := by
      apply HasDerivWithinAt.fun_sum
      intro i _
      exact hPt i w t
    have he : traceExtension hT.le (W w) = -(fun s => ∑ i : Fin 3, traceExtension hT.le (P i w) s) := by
      funext s
      simp only [traceExtension,W,negSum,ContinuousMap.neg_apply,ContinuousMap.sum_apply,Pi.neg_apply]
    rw [he]
    simpa only [Q,negSum,ContinuousMap.neg_apply,ContinuousMap.sum_apply] using h.neg
  · intro b n hb hbn
    let A := C*(2:ℝ)^(4*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)
    have hA : 0 ≤ A := by positivity
    have hD (X Y : List Space → Trace T EnergySpace) : 0 ≤ D b n X Y :=
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_max_left _ _)
    have hCalc (Z : ℝ) : (2:ℝ)^n*(3*(A*Z)) = H n*Z := by
      dsimp only [A,H]
      rw [show 5*n = n+4*n by omega,pow_add]
      ring
    constructor
    · refine (spatialSobolevTraceSize_le_of_wordBounds n W (M := 3*(A*D b n U V)) (by positivity) ?_).trans_eq (hCalc _)
      intro k hk w
      rw [show W ((List.ofFn w).map axis) = -(∑ i : Fin 3, P i ((List.ofFn w).map axis)) from rfl,norm_neg]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        (norm_coordinate_traceWord_le_sobolevTraceSize (P i) hk w).trans (hNorm i hb hbn).1).trans_eq ?_)
      simp [A,D]
    · let Z := D b n U₁ V+D b n U V₁
      have hZ : 0 ≤ Z := add_nonneg (hD _ _) (hD _ _)
      refine (spatialSobolevTraceSize_le_of_wordBounds n Q (M := 3*(A*Z)) (by positivity) ?_).trans_eq (hCalc _)
      intro k hk w
      rw [show Q ((List.ofFn w).map axis) = -(∑ i : Fin 3, Q' i ((List.ofFn w).map axis)) from rfl,norm_neg]
      have hTerm (i : Fin 3) : ‖Q' i ((List.ofFn w).map axis)‖ ≤ A*Z := by
        refine (norm_add_le _ _).trans ((add_le_add
          ((norm_coordinate_traceWord_le_sobolevTraceSize (L i) hk w).trans (hNorm i hb hbn).2.1)
          ((norm_coordinate_traceWord_le_sobolevTraceSize (R' i) hk w).trans (hNorm i hb hbn).2.2)).trans_eq ?_)
        exact (mul_add A _ _).symm
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hTerm i).trans_eq ?_)
      simp

end ChaplyginBlowup.Acoustic
