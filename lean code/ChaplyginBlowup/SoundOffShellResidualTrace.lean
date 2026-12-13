import ChaplyginBlowup.WeightedSoundBilinearTraceTime
import ChaplyginBlowup.AcousticContinuousPressureReadout
import ChaplyginBlowup.SpatialSobolevTraceBounds

/-! The actual off-shell sound residual has a continuous spatial jet
with at most one derivative of the background in each term. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 46500000 in
theorem exists_soundResidualTrace_of_physicalBackground :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
        (U V : List Space → Trace T EnergySpace),
      let z (t : Icc (0:ℝ) T) (x : Space) := soundPerturbation v c (t,x)
      (∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x)) →
      (∀ t, ContDiff ℝ ∞ (z t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t) →
      ∃ F : List Space → Trace T EnergySpace,
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) ∧
        (∀ t : Icc (0:ℝ) T, (F [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1)) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize F n‖ ≤ C*(2:ℝ)^(7*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)*
            (‖spatialSobolevTraceSize V n‖+
              (1+‖spatialSobolevTraceSize U (b+1)‖)*‖spatialSobolevTraceSize U (n+1)‖) := by
  obtain ⟨C,hC,hProd⟩ := exists_weightedSoundBilinearTrace_with_timeDerivative
  refine ⟨C+7,by linarith only [hC],?_⟩
  intro T hT c v U V z hDiff hz hU hV hU₀ hV₀ hUt
  let I := Icc (0:ℝ) T
  obtain ⟨Z,hZ,hZs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives V hV
  let r (t : I) (x : Space) := Z [] t x
  have hr₀ (t : I) : (V [] t : Space → AcousticFibre) =ᵐ[volume] r t := hZ [] t
  obtain ⟨Q,_,hQ,_,hQ₀,_,_,hQN⟩ := hProd (a := 0) (R := 1) hT le_rfl (by norm_num) le_rfl
    z r z r U V U V hz (hZs []) hz (hZs []) hU hV hU hV hU₀ hr₀ hU₀ hr₀ hUt hUt
  have hχ (x : Space) : conjugatingWeight 0 1 x = 1 := by simp [conjugatingWeight]
  have hg (x : Space) : conjugatingLogGradient 0 1 x = 0 := by
    simpa only [zero_div,zero_smul] using conjugatingWeight_log_gradient 0 (R := 1) zero_lt_one x
  have hQRep (t : I) : (Q [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      -(∑ i : Fin 3, soundPrincipal (axis i) (z t x) (fderiv ℝ (z t) x (axis i))) := by
    filter_upwards [hQ₀ t] with x hx
    simpa only [hχ,hg,PiLp.zero_apply,zero_smul,sub_zero,inv_one,one_smul] using hx
  let P (i : Fin 3) := -(soundPrincipal (axis i) soundRest)
  let L (i : Fin 3) := (P i).compLpL 2 (volume : Measure Space)
  let D (i : Fin 3) (w : List Space) := L i |>.compLeftContinuous ℝ I (U (w++[axis i]))
  have hD (i : Fin 3) (n : ℕ) (t : I) : HasSpatialWeakDerivativesTo n (fun w => D i w t) := by
    intro w d hw
    have hLen : (w++[axis i]).length < n+1 := by simpa using hw
    exact IsSpatialWeakDerivative.compLpL (hU (n+1) t (w++[axis i]) d hLen) (P i)
  have hDRep (i : Fin 3) (t : I) : (D i [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      -soundPrincipal (axis i) soundRest (fderiv ℝ (z t) x (axis i)) := by
    have hRep := (hU 1 t).ae_eq_orderedDerivative_of_smoothBase (hz t) (hU₀ t) [axis i] (by simp)
    filter_upwards [(P i).coeFn_compLpL (U [axis i] t),hRep] with x hx hy
    change (L i (U [axis i] t)) x = _
    rw [hx,hy]
    rfl
  let F (w : List Space) := V w+Q w+∑ i : Fin 3, D i w
  refine ⟨F,?_,?_,?_⟩
  · intro n t w d hw
    simp only [F,ContinuousMap.add_apply,Fin.sum_univ_three]
    exact ((hV n t w d hw).add (hQ n t w d hw)).add
      (((hD 0 n t w d hw).add (hD 1 n t w d hw)).add (hD 2 n t w d hw))
  · intro t
    have hAll : ∀ᵐ x ∂volume, ∀ i : Fin 3, D i [] t x =
        -soundPrincipal (axis i) soundRest (fderiv ℝ (z t) x (axis i)) := ae_all_iff.mpr (fun i => hDRep i t)
    filter_upwards [hV₀ t,hQRep t,hAll,Lp.coeFn_add (V [] t) (Q [] t),
      Lp.coeFn_add (V [] t+Q [] t) (∑ i : Fin 3, D i [] t),
      Lp.coeFn_finsetSum Finset.univ (fun i => D i [] t)] with x ht hq hd hAdd hTotal hSum
    have hc := (hDiff t x).1
    have hv := (hDiff t x).2
    have hZdiff : DifferentiableAt ℝ (soundPerturbation v c) (t,x) :=
      (energyPairMap.hasFDerivAt.comp ((t:ℝ),x)
        ((hc.hasFDerivAt.sub_const (1:ℝ)).prodMk hv.hasFDerivAt)).differentiableAt
    have hSpatial (i : Fin 3) : fderiv ℝ (soundPerturbation v c) (t,x) (0,axis i) =
        fderiv ℝ (z t) x (axis i) := by
      have hEq := (hZdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (t:ℝ) x)).fderiv
      exact (congrArg (fun P : Space →L[ℝ] AcousticFibre => P (axis i)) hEq).symm
    have hSym := soundPerturbation_symmetric_equation hv hc
    dsimp only at hSym
    simp_rw [hSpatial] at hSym
    change (V [] t+Q [] t+(∑ i : Fin 3, D i [] t)) x = _
    change (V [] t+Q [] t+(∑ i : Fin 3, D i [] t)) x =
      (V [] t+Q [] t) x+(∑ i : Fin 3, D i [] t) x at hTotal
    change (V [] t+Q [] t) x = V [] t x+Q [] t x at hAdd
    rw [hTotal,hAdd,ht,hq,hSum,← hSym]
    simp only [Finset.sum_apply,hd,map_add,add_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    change _ = fderiv ℝ (soundPerturbation v c) (t,x) (1,0)-
      ((∑ i : Fin 3, (soundPrincipal (axis i)) soundRest (fderiv ℝ (z t) x (axis i)))+
        ∑ i : Fin 3, (soundPrincipal (axis i)) (z t x) (fderiv ℝ (z t) x (axis i)))
    abel
  · intro b n hb hbn
    let H := (2:ℝ)^(5*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)
    let A := ‖spatialSobolevTraceSize U (n+1)‖
    let L₀ := ‖spatialSobolevTraceSize U (b+1)‖
    let B := ‖spatialSobolevTraceSize V n‖
    have hH : 1 ≤ H := by
      have h (k : ℕ) : (1:ℝ) ≤ 2^k := by
        simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le k)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h _) (h _)) (h _)
    have hA : 0 ≤ A := norm_nonneg _
    have hL : 0 ≤ L₀ := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hCap : ‖spatialSobolevTraceSize Q n‖ ≤ C*H*
        max (‖spatialSobolevTraceSize U n‖*L₀) (‖spatialSobolevTraceSize U b‖*A) := by
      simpa only [H,A,L₀,mul_assoc] using (hQN hb hbn).1
    have hNQ : ‖spatialSobolevTraceSize Q n‖ ≤ C*H*(L₀*A) := by
      refine hCap.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity))
      · rw [mul_comm L₀ A]
        exact mul_le_mul_of_nonneg_right (norm_spatialSobolevTraceSize_monotone U (Nat.le_succ _)) hL
      · exact mul_le_mul_of_nonneg_right (norm_spatialSobolevTraceSize_monotone U (Nat.le_succ _)) hA
    have hRest : ‖soundRest‖ ≤ 1 := by simp [soundRest,energyPairMap]
    have hOp (i : Fin 3) : ‖P i‖ ≤ 2 := by
      have h := (soundPrincipal (axis i)).le_opNorm soundRest
      have ha : ‖soundPrincipal (axis i)‖ ≤ 2 := by simpa [axis] using soundPrincipal_norm_le (axis i)
      simpa only [P,norm_neg,mul_one] using h.trans (mul_le_mul ha hRest (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))
    have hDword (i : Fin 3) (k : ℕ) (hk : k ≤ n) (w : Fin k → Fin 3) :
        ‖D i ((List.ofFn w).map axis)‖ ≤ 2*A := by
      apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2*A)).mpr
      intro t
      let j := List.ofFn w++[i]
      have hl : j.length ≤ n+1 := by simpa [j] using Nat.succ_le_succ hk
      let y := U (((List.ofFn w).map axis)++[axis i])
      have hVal : ‖y‖ ≤ A := by
        simpa only [List.ofFn_get,j,List.map_append,List.map_singleton] using
          norm_coordinate_traceWord_le_sobolevTraceSize U hl j.get
      change ‖L i (y t)‖ ≤ _
      have hNorm : ‖L i‖ ≤ 2 := ((P i).norm_compLpL_le (p := 2) (μ := volume)).trans (hOp i)
      exact ((L i).le_of_opNorm_le hNorm (y t)).trans
        (mul_le_mul_of_nonneg_left ((y.norm_coe_le_norm t).trans hVal) (by norm_num))
    have hN : ‖spatialSobolevTraceSize F n‖ ≤ (2:ℝ)^n*(B+C*H*(L₀*A)+6*A) := by
      apply spatialSobolevTraceSize_le_of_wordBounds n F (by positivity)
      intro k hk w
      let j := (List.ofFn w).map axis
      have hVw := norm_coordinate_traceWord_le_sobolevTraceSize V hk w
      have hQw := (norm_coordinate_traceWord_le_sobolevTraceSize Q hk w).trans hNQ
      have hSum : ‖∑ i : Fin 3, D i j‖ ≤ 6*A := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hDword i k hk w).trans_eq ?_)
        simp only [Fin.sum_univ_three]
        ring
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hVw hQw)) hSum)
    have hS : B+C*H*(L₀*A)+6*A ≤ (C+7)*H*(B+(1+L₀)*A) := by
      let K := (C+7)*H
      have hH₀ : 0 ≤ H := zero_le_one.trans hH
      have hK₆ : 6 ≤ K := by
        refine (show (6:ℝ) ≤ C+7 by linarith only [hC]).trans ?_
        exact le_mul_of_one_le_right (by linarith only [hC]) hH
      have hB' : B ≤ K*B := le_mul_of_one_le_left hB ((by norm_num : (1:ℝ) ≤ 6).trans hK₆)
      have hP : C*H*(L₀*A) ≤ K*(L₀*A) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hH₀) (mul_nonneg hL hA)
      calc
        _ ≤ K*B+K*(L₀*A)+K*A := add_le_add (add_le_add hB' hP) (mul_le_mul_of_nonneg_right hK₆ hA)
        _ = _ := by dsimp only [K]; ring
    refine hN.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_)
    have hExp : (2:ℝ)^n*(2:ℝ)^(5*n) ≤ (2:ℝ)^(7*n) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ = ((2:ℝ)^n*(2:ℝ)^(5*n))*((C+7)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)*(B+(1+L₀)*A)) := by
        dsimp only [H]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hExp (by positivity)).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
