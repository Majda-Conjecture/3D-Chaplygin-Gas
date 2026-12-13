import ChaplyginBlowup.SoundWeightedRateCoarse
import ChaplyginBlowup.SoundRateOfPhysicalMultipliers
import ChaplyginBlowup.SoundTimeRateQuantitativeCombination

/-! The first and second strong rates of the weighted inverse use the
same spatial solution, the same background and the original source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 47000000 in
theorem exists_physicalWeightedTimeRates_tame :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R : ℝ} (_hT : 0 ≤ T) (_hR : 1 ≤ R) (_ha : |a| ≤ (3:ℝ)/2)
        {b n : ℕ}, 3 ≤ b → b ≤ n →
      ∀ (base : AcousticFibre), ‖base‖ ≤ 1 →
      ∀ (z z₁ u v f : Icc (0:ℝ) T → Space → AcousticFibre)
        (Z Z₁ U V F F₁ : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (z t)) → (∀ t, ContDiff ℝ ∞ (z₁ t)) →
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (v t)) →
      (∀ m, HasContinuousBoundedSpatialDerivativesTo m z) →
      (∀ m, HasContinuousBoundedSpatialDerivativesTo m z₁) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z₁ w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
      (∀ t, (Z [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (Z₁ [] t : Space → AcousticFibre) =ᵐ[volume] z₁ t) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      (∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume] f t) →
      ∀ {A U₀ : ℝ}, 0 < A → 0 < U₀ →
      ‖spatialSobolevTraceSize Z (b+2)‖ ≤ A → ‖spatialSobolevTraceSize Z₁ b‖ ≤ A →
      ‖spatialSobolevTraceSize U (b+2)‖ ≤ U₀ →
      let g := conjugatingLogGradient a R
      let zFull (t : Icc (0:ℝ) T) (x : Space) := base+z t x
      let J (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
        fderiv ℝ (u t) x (axis i)-g x i • u t x
      let P (i : Fin 3) := soundPrincipal (axis i)
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        f t x+∑ i : Fin 3, (P i base (J i t x)+P i (z t x) (J i t x)+
          P i (u t x) (fderiv ℝ (z t) x (axis i)))) →
      ∀ (M N : Option (Fin 3) → List Space → Trace T (EnergySpace →L[ℝ] EnergySpace)),
      (∀ i w e (t : Icc (0:ℝ) T) {q q' : EnergySpace}, IsSpatialWeakDerivative e q q' →
        IsSpatialWeakDerivative e (M i w t q) (M i w t q'+M i (e::w) t q)) →
      (∀ i w e (t : Icc (0:ℝ) T) {q q' : EnergySpace}, IsSpatialWeakDerivative e q q' →
        IsSpatialWeakDerivative e (N i w t q) (N i w t q'+N i (e::w) t q)) →
      (∀ t (q : EnergySpace), (M none [] t q : Space → AcousticFibre) =ᵐ[volume] fun x =>
        weightedSoundConservativeLower (g x) (zFull t x)
          (fderiv ℝ (fun y => (zFull t y).fst) x) (fderiv ℝ (fun y => (zFull t y).snd) x) (q x)) →
      (∀ t (q : EnergySpace), (N none [] t q : Space → AcousticFibre) =ᵐ[volume] fun x =>
        weightedSoundConservativeLower (g x) (z₁ t x)
          (fderiv ℝ (fun y => (z₁ t y).fst) x) (fderiv ℝ (fun y => (z₁ t y).snd) x) (q x)) →
      (∀ i t (q : EnergySpace), (M (some i) [] t q : Space → AcousticFibre) =ᵐ[volume]
        fun x => P i (zFull t x) (q x)) →
      (∀ i t (q : EnergySpace), (N (some i) [] t q : Space → AcousticFibre) =ᵐ[volume]
        fun x => P i (z₁ t x) (q x)) →
      let S := soundConservativeRateTrace (spatialMultiplierTraceProduct (M none) V)
        (fun j => spatialMultiplierTraceProduct (M (some j)) V)
      let Q := soundConservativeRateTrace (spatialMultiplierTraceProduct (N none) U)
        (fun j => spatialMultiplierTraceProduct (N (some j)) U)
      let W (w : List Space) := F₁ w+S w+Q w
      let K := C*(2:ℝ)^(9*(n+2)^2)
      max ‖spatialSobolevTraceSize V (n+1)‖ ‖spatialSobolevTraceSize W n‖ ≤
        6*K^2*(1+A)^2*
          (‖spatialSobolevTraceSize F (n+1)‖+‖spatialSobolevTraceSize F₁ n‖+
            ‖spatialSobolevTraceSize U (n+2)‖+
            (‖spatialSobolevTraceSize Z (n+2)‖+‖spatialSobolevTraceSize Z₁ (n+1)‖)*
              (‖spatialSobolevTraceSize F (b+1)‖+U₀)) := by
  obtain ⟨C,hC,hRate⟩ := exists_soundWeightedRate_tame_coarse
  refine ⟨C,hC,?_⟩
  intro T a R hT hR ha b n hb hbn base hBase z z₁ u v f Z Z₁ U V F F₁ hz hz₁ hu hv hzW hzW₁
    hZ hZ₁ hU hV hF hz₀ hz₁₀ hu₀ hv₀ hf₀ A U₀ hA hUpos hZlo hZ₁lo hUlo g zFull J P hV₀
    M N hM hN hM₀ hN₀ hMA hNA S Q W K
  let I := Icc (0:ℝ) T
  have hb₁ : b ≤ n+1 := hbn.trans (Nat.le_succ n)
  have hK : 1 ≤ K := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le (9*(n+2)^2))
    rw [pow_zero] at h
    exact (by simpa only [one_mul] using mul_le_mul hC h zero_le_one (zero_le_one.trans hC))
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hKorder (l : ℕ) (hl : l ≤ n+1) : C*(2:ℝ)^(8*(l+1)^2) ≤ K := by
    apply mul_le_mul_of_nonneg_left _ hC'
    apply pow_le_pow_right₀ (by norm_num)
    have h : (l+1)^2 ≤ (n+2)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hl) 2
    omega
  have hKsecond : (2:ℝ)^n*(C*(2:ℝ)^(8*(n+1)^2)) ≤ K := by
    change (2:ℝ)^n*(C*(2:ℝ)^(8*(n+1)^2)) ≤ C*(2:ℝ)^(9*(n+2)^2)
    rw [show (2:ℝ)^n*(C*(2:ℝ)^(8*(n+1)^2)) = C*(2:ℝ)^(n+8*(n+1)^2) by rw [pow_add]; ring]
    apply mul_le_mul_of_nonneg_left _ hC'
    apply pow_le_pow_right₀ (by norm_num)
    have h := Nat.pow_le_pow_left (show n+1 ≤ n+2 by omega) 2
    have h' : n ≤ (n+2)^2 := by
      rw [pow_two]
      calc
        _ ≤ (n+2)*1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    omega
  let A₁ := ‖spatialSobolevTraceSize Z (n+2)‖
  let A₂ := ‖spatialSobolevTraceSize Z₁ (n+1)‖
  let U₁ := ‖spatialSobolevTraceSize U (n+2)‖
  let F₀ := ‖spatialSobolevTraceSize F (b+1)‖
  let Fh := ‖spatialSobolevTraceSize F (n+1)‖
  let Ft := ‖spatialSobolevTraceSize F₁ n‖
  let V₀ := K*(F₀+(1+2*A)*U₀)
  let Vh := ‖spatialSobolevTraceSize V (n+1)‖
  let Wh := ‖spatialSobolevTraceSize W n‖
  have hZl : ‖spatialSobolevTraceSize Z b‖ ≤ A :=
    (norm_spatialSobolevTraceSize_monotone Z (by omega : b ≤ b+2)).trans hZlo
  have hUl : ‖spatialSobolevTraceSize U (b+1)‖ ≤ U₀ :=
    (norm_spatialSobolevTraceSize_monotone U (Nat.le_succ _)).trans hUlo
  have hBaseLow : ‖spatialSobolevTraceSize V (b+1)‖ ≤ V₀ := by
    have h := hRate hT hR ha (n := b+1) hb (Nat.le_succ _) base hBase z u f Z U F V
      hz hu hzW hZ hU hF hV hz₀ hu₀ hf₀ hA hUpos hZl hUl hV₀
    refine h.trans (mul_le_mul (hKorder (b+1) (Nat.succ_le_succ hbn)) ?_ (by positivity) (by positivity))
    change F₀+(1+A)*‖spatialSobolevTraceSize U (b+2)‖+‖spatialSobolevTraceSize Z (b+2)‖*U₀ ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hUlo (by positivity : 0 ≤ 1+A)
    have h₂ := mul_le_mul_of_nonneg_right hZlo hUpos.le
    linarith only [h₁,h₂]
  have hVh : Vh ≤ K*(Fh+(1+A)*U₁+A₁*U₀) := by
    have h := hRate hT hR ha (n := n+1) hb hb₁ base hBase z u f Z U F V
      hz hu hzW hZ hU hF hV hz₀ hu₀ hf₀ hA hUpos hZl hUl hV₀
    exact h.trans (mul_le_mul_of_nonneg_right (hKorder (n+1) le_rfl) (by positivity))
  have hVpos : 0 < V₀ := by dsimp only [V₀,F₀]; positivity
  have hzFull (t : I) : ContDiff ℝ ∞ (zFull t) := contDiff_const.add (hz t)
  obtain ⟨hS,hS₀⟩ := soundRateOfPhysicalMultipliers_about base g zFull v V hzFull hv hV hv₀ M hM hM₀ hMA
  obtain ⟨hQ,hQ₀⟩ := soundRateOfPhysicalMultipliers_about 0 g z₁ u U hz₁ hu hU hu₀ N hN hN₀ hNA
  let Zero (_ : List Space) : Trace T EnergySpace := 0
  have hZero (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun w => Zero w t) := by
    intro w e hw φ
    simp [Zero]
  have hZero₀ (t : I) : (Zero [] t : Space → AcousticFibre) =ᵐ[volume] fun _ => 0 :=
    Lp.coeFn_zero AcousticFibre 2 volume
  have hZeroN : ‖spatialSobolevTraceSize Zero n‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    simpa only [mul_zero] using spatialSobolevTraceSize_le_of_wordBounds n Zero (M := 0) le_rfl
      (fun _ _ _ => by simp [Zero])
  have hzEq (t : I) : (fun x => zFull t x-base) = z t := by
    funext x
    change base+z t x-base = _
    abel
  have hzVal (t : I) (x : Space) : zFull t x-base = z t x := congrFun (hzEq t) x
  have hSBound := hRate hT hR ha (n := n) hb hbn base hBase z v (fun _ _ => 0) Z V Zero S
    hz hv hzW hZ hV hZero hS hz₀ hv₀ hZero₀ hA hVpos hZl hBaseLow
    (fun t => by simpa only [hzEq,hzVal,zero_add,S,g] using hS₀ t)
  have hQBound := hRate hT hR ha (n := n) hb hbn 0 (by simp) z₁ u (fun _ _ => 0) Z₁ U Zero Q
    hz₁ hu hzW₁ hZ₁ hU hZero hQ hz₁₀ hu₀ hZero₀ hA hUpos hZ₁lo hUl
    (fun t => by simpa only [sub_zero,zero_add] using hQ₀ t)
  have hS' : ‖spatialSobolevTraceSize S n‖ ≤ C*(2:ℝ)^(8*(n+1)^2)*((1+A)*Vh+A₁*V₀) := by
    rw [hZeroN,zero_add] at hSBound
    exact hSBound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (norm_spatialSobolevTraceSize_monotone Z (Nat.le_succ _))
        hVpos.le)) (by positivity))
  have hQ' : ‖spatialSobolevTraceSize Q n‖ ≤ C*(2:ℝ)^(8*(n+1)^2)*((1+A)*U₁+A₂*U₀) := by
    rw [hZeroN,zero_add] at hQBound
    exact hQBound.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (norm_spatialSobolevTraceSize_monotone U (Nat.le_succ _))
        (by positivity : 0 ≤ 1+A)) le_rfl) (by positivity))
  have hW : Wh ≤ (2:ℝ)^n*(Ft+‖spatialSobolevTraceSize S n‖+‖spatialSobolevTraceSize Q n‖) := by
    apply spatialSobolevTraceSize_le_of_wordBounds n W (by positivity)
    intro k hk w
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize F₁ hk w)
        (norm_coordinate_traceWord_le_sobolevTraceSize S hk w)))
      (norm_coordinate_traceWord_le_sobolevTraceSize Q hk w))
  have hWt : Wh ≤ K*(Ft+(1+A)*Vh+A₁*V₀+(1+A)*U₁+A₂*U₀) := by
    let c := C*(2:ℝ)^(8*(n+1)^2)
    have hc : 1 ≤ c := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le (8*(n+1)^2))
      rw [pow_zero] at h
      simpa only [one_mul] using mul_le_mul hC h zero_le_one hC'
    calc
      Wh ≤ (2:ℝ)^n*(c*Ft+c*((1+A)*Vh+A₁*V₀)+c*((1+A)*U₁+A₂*U₀)) :=
        hW.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg _))
            hS') hQ') (by positivity))
      _ = ((2:ℝ)^n*c)*(Ft+(1+A)*Vh+A₁*V₀+(1+A)*U₁+A₂*U₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKsecond (by positivity)
  exact soundWeightedTimeRates_tame_combine hK hA.le (norm_nonneg _) (norm_nonneg _)
    hUpos.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) le_rfl hVh hWt

end ChaplyginBlowup.Acoustic
