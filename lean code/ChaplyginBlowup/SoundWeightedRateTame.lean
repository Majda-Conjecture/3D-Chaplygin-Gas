import ChaplyginBlowup.ContinuousSobolevBilinearTame
import ChaplyginBlowup.ConjugatingSpatialDerivativeTrace
import ChaplyginBlowup.SpatialSobolevTraceBounds

/-! A quantitative estimate for the actual weighted spatial part of the
linearized rate, on one physical solution and its original force. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 42000000 in
theorem exists_soundWeightedRate_tame_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T a R : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R) {b n : ℕ}, 3 ≤ b → b ≤ n →
      ∀ (base : AcousticFibre) (z u f : Icc (0:ℝ) T → Space → AcousticFibre)
        (Z U F V : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (z t)) → (∀ t, ContDiff ℝ ∞ (u t)) →
      (∀ m, HasContinuousBoundedSpatialDerivativesTo m z) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ t, (Z [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume] f t) →
      ∀ {Z₀ U₀ : ℝ}, 0 < Z₀ → 0 < U₀ →
      ‖spatialSobolevTraceSize Z b‖ ≤ Z₀ → ‖spatialSobolevTraceSize U (b+1)‖ ≤ U₀ →
      let J (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
        fderiv ℝ (u t) x (axis i)-(conjugatingLogGradient a R x i) • u t x
      let P (i : Fin 3) := soundPrincipal (axis i)
      let D (m : ℕ) := (2:ℝ)^m*(1+(2:ℝ)^(2*m)*(|a| * R⁻¹*(2:ℝ)^((m+1)^2)))
      let Z₁ := ‖spatialSobolevTraceSize Z (n+1)‖
      let U₁ := ‖spatialSobolevTraceSize U (n+1)‖
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        f t x+∑ i : Fin 3, (P i base (J i t x)+P i (z t x) (J i t x)+
          P i (u t x) (fderiv ℝ (z t) x (axis i)))) →
      ‖spatialSobolevTraceSize V n‖ ≤ (2:ℝ)^n*(‖spatialSobolevTraceSize F n‖+
        (2:ℝ)^n*∑ i : Fin 3,
          ((2:ℝ)^n*(‖P i base‖*(D n*U₁))+
            (2:ℝ)^(2*n)*C*‖P i‖*max (Z₁*(D b*U₀)) (Z₀*(D n*U₁))+
            (2:ℝ)^(2*n)*C*‖(P i).flip‖*max (Z₁*U₀) (Z₀*U₁))) := by
  obtain ⟨C,hC,hProd⟩ := exists_continuousSobolevBilinear_tame_bound
    (K := AcousticFibre) (L := AcousticFibre)
  refine ⟨C,hC,?_⟩
  intro T a R hT hR b n hb hbn base z u f Z U F V hz hu hzW hZ hU hF hV hz₀ hu₀ hf₀
    Z₀ U₀ hZpos hUpos hZlow hUlow J P D Z₁ U₁ hV₀
  let I := Icc (0:ℝ) T
  choose G hG hG₀ hGN using fun i => exists_conjugatingSpatialDerivativeTrace (a := a) hT hR i U u hu hU hu₀
  let C₁ (i : Fin 3) (t : I) (x : Space) := P i (z t x)
  have hC₁ (i : Fin 3) (t : I) : ContDiff ℝ ∞ (C₁ i t) := (P i).contDiff.comp (hz t)
  have hC₁W (i : Fin 3) (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (C₁ i) :=
    (hzW m).map (P i) hz
  choose A hA₀ hA using fun i =>
    exists_spatialMultiplierTraceProduct_of_boundedWords hT (C₁ i) (hC₁ i) (hC₁W i) (G i) (hG i)
  let L (i : Fin 3) := (P i).flip.comp (ContinuousLinearMap.apply ℝ AcousticFibre (axis i))
  let C₂ (i : Fin 3) (t : I) (x : Space) := L i (fderiv ℝ (z t) x)
  have hzD (t : I) : ContDiff ℝ ∞ (fderiv ℝ (z t)) := (hz t).fderiv_right (by simp)
  have hC₂ (i : Fin 3) (t : I) : ContDiff ℝ ∞ (C₂ i t) := (L i).contDiff.comp (hzD t)
  have hC₂W (i : Fin 3) (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (C₂ i) :=
    ((hzW (m+1)).fderiv hz).map (L i) hzD
  choose B hB₀ hB using fun i =>
    exists_spatialMultiplierTraceProduct_of_boundedWords hT (C₂ i) (hC₂ i) (hC₂W i) U hU
  have hDN (m : ℕ) : 0 ≤ D m := by dsimp only [D]; positivity
  have hDP (m : ℕ) : 0 < D m := by dsimp only [D]; positivity
  have hZN (t : I) (k : ℕ) (hk : k ≤ n+1) : spatialWordMaximum (fun w => Z w t) k ≤ Z₁ :=
    spatialWordMaximum_traceSlice_le hk Z t
  have hUN (t : I) (k : ℕ) (hk : k ≤ n+1) : spatialWordMaximum (fun w => U w t) k ≤ U₁ :=
    spatialWordMaximum_traceSlice_le hk U t
  have hZL (t : I) (k : ℕ) (hk : k ≤ b) : spatialWordMaximum (fun w => Z w t) k ≤ Z₀ :=
    (spatialWordMaximum_traceSlice_le hk Z t).trans hZlow
  have hUL (t : I) (k : ℕ) (hk : k ≤ b) : spatialWordMaximum (fun w => U w t) k ≤ U₀ :=
    (spatialWordMaximum_traceSlice_le (hk.trans (Nat.le_succ b)) U t).trans hUlow
  have hGL (i : Fin 3) (t : I) (k : ℕ) (hk : k ≤ b) :
      spatialWordMaximum (fun w => G i w t) k ≤ D b*U₀ :=
    ((spatialWordMaximum_traceSlice_le hk (G i) t).trans (hGN i b)).trans
      (mul_le_mul_of_nonneg_left hUlow (hDN b))
  have hGH (i : Fin 3) (t : I) (k : ℕ) (hk : k ≤ n) :
      spatialWordMaximum (fun w => G i w t) k ≤ D n*U₁ :=
    (spatialWordMaximum_traceSlice_le hk (G i) t).trans (hGN i n)
  have hAN (i : Fin 3) : ‖spatialSobolevTraceSize (A i) n‖ ≤
      (2:ℝ)^(2*n)*C*‖P i‖*max (Z₁*(D b*U₀)) (Z₀*(D n*U₁)) :=
    hProd hT (n := n) (b := b) (mA := n+1) (mU := n) hb hbn (Nat.le_succ n)
      [] [] (by simp) z Z (G i) (A i) hz (hZ (n+1)) (hG i n) (hA i n) hz₀
      hZpos (mul_pos (hDP b) hUpos) hZL (hGL i) hZN (hGH i) (P i) (hC₁W i n) (hA₀ i)
  have hBN (i : Fin 3) : ‖spatialSobolevTraceSize (B i) n‖ ≤
      (2:ℝ)^(2*n)*C*‖(P i).flip‖*max (Z₁*U₀) (Z₀*U₁) :=
    hProd hT (n := n) (b := b) (mA := n+1) (mU := n+1) hb (hbn.trans (Nat.le_succ n)) le_rfl
      [i] [] (by simp) z Z U (B i) hz (hZ (n+1)) (hU (n+1)) (hB i n) hz₀
      hZpos hUpos hZL hUL hZN hUN (P i).flip (hC₂W i n) (hB₀ i)
  let M (i : Fin 3) := (P i base).compLpL 2 (volume : Measure Space)
  let E (i : Fin 3) (w : List Space) := (M i).compLeftContinuous ℝ I (G i w)
  have hE (i : Fin 3) (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun w => E i w t) :=
    fun w d hw => (hG i m t w d hw).compLpL (P i base)
  have hEN (i : Fin 3) : ‖spatialSobolevTraceSize (E i) n‖ ≤ (2:ℝ)^n*(‖P i base‖*(D n*U₁)) := by
    apply (norm_spatialSobolevTraceSize_map_le n (M i) (G i)).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
    exact mul_le_mul ((P i base).norm_compLpL_le) (hGN i n) (norm_nonneg _) (norm_nonneg _)
  let Y (i : Fin 3) (w : List Space) := E i w+A i w+B i w
  let V' (w : List Space) := F w+∑ i : Fin 3, Y i w
  have hY (i : Fin 3) (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun w => Y i w t) :=
    fun w e hw => (((hE i m t) w e hw).add (hA i m t w e hw)).add (hB i m t w e hw)
  have hV' (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun w => V' w t) := by
    intro w e hw
    simp only [V',ContinuousMap.add_apply,ContinuousMap.sum_apply]
    apply (hF m t w e hw).add
    classical
    induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
    | empty => simp [IsSpatialWeakDerivative]
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hY i m t w e hw).add ih
  have hV'eq (t : I) : V [] t = V' [] t := by
    have hY₀ (i : Fin 3) : (Y i [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        P i base (J i t x)+P i (z t x) (J i t x)+P i (u t x) (fderiv ℝ (z t) x (axis i)) := by
      filter_upwards [hG₀ i t,hA₀ i t,hB₀ i t,hu₀ t,(P i base).coeFn_compLpL (G i [] t),
        Lp.coeFn_add (E i [] t) (A i [] t),Lp.coeFn_add (E i [] t+A i [] t) (B i [] t)]
        with x hGx hAx hBx huX hE₀ hAdd₁ hAdd₂
      change (E i [] t+A i [] t+B i [] t) x = _
      rw [show (E i [] t+A i [] t+B i [] t) x = (E i [] t+A i [] t) x+B i [] t x from hAdd₂,
        show (E i [] t+A i [] t) x = E i [] t x+A i [] t x from hAdd₁]
      change E i [] t x = P i base (G i [] t x) at hE₀
      rw [hE₀,hAx,hBx,hGx,huX]
      rfl
    apply Lp.ext
    filter_upwards [hV₀ t,hf₀ t,ae_all_iff.mpr hY₀,Lp.coeFn_add (F [] t) (∑ i : Fin 3, Y i [] t),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => Y i [] t)] with x hx hfX hYx hAdd hSum
    change V [] t x = (F [] t+∑ i : Fin 3, Y i [] t) x
    rw [hx,show (F [] t+∑ i : Fin 3, Y i [] t) x =
      F [] t x+(∑ i : Fin 3, Y i [] t) x from hAdd,hfX,
      show (∑ i : Fin 3, Y i [] t) x = ∑ i : Fin 3, Y i [] t x from hSum]
    simp only [hYx]
  have hAll : V = V' := by
    funext w
    apply ContinuousMap.ext
    intro t
    exact (hV w.length t).eq_of_base (hV' w.length t) (hV'eq t) w le_rfl le_rfl
  have hYN (i : Fin 3) : ‖spatialSobolevTraceSize (Y i) n‖ ≤ (2:ℝ)^n*
      (‖spatialSobolevTraceSize (E i) n‖+‖spatialSobolevTraceSize (A i) n‖+‖spatialSobolevTraceSize (B i) n‖) := by
    apply spatialSobolevTraceSize_le_of_wordBounds n _ (by positivity)
    intro k hk w
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize _ hk w)
        (norm_coordinate_traceWord_le_sobolevTraceSize _ hk w)))
      (norm_coordinate_traceWord_le_sobolevTraceSize _ hk w))
  rw [hAll]
  apply (norm_spatialSobolevTraceSize_add_finsetSum_le n Finset.univ F Y).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  apply add_le_add le_rfl
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (hYN i).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hEN i) (hAN i)) (hBN i)) (pow_nonneg (by norm_num) _))

end ChaplyginBlowup.Acoustic
