import ChaplyginBlowup.AcousticFixedJacobiRegularSource
import ChaplyginBlowup.AcousticFixedJacobiRemainders
import ChaplyginBlowup.AcousticJacobiRealSourceBudget
import ChaplyginBlowup.AcousticJacobiBesselValue

/-! The fixed-order estimates apply to the actual real `G₀` in the
original weak source decomposition, through its exact slice identities. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff Distributions ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

local notation "Dℂ" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 28000000 in
theorem exists_fixed_originalJacobiRegularSource_spatialJets (b a₀ : ℕ) :
    ∃ d : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ {T P a R : ℝ} (hT : 0 ≤ T), 2 ≤ P → ∀ {n : ℕ}, n < b →
    ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let s := projIcc 0 T hT
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    (∀ t j, boundedSobolevCoefficient 3 (V t j)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∀ (Z r Y : List Space → TimeL2 T L²c) (Q H F : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n Y →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (F i)) →
    ∀ {M Mforce B : ℝ}, 0 ≤ M → 0 ≤ Mforce → 0 ≤ B →
    (∀ w : List (Fin 3), w.length ≤ n →
      ‖Z (w.map axis)‖ ≤ M ∧ ‖r (w.map axis)‖ ≤ M ∧ ‖Y (w.map axis)‖ ≤ M ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) →
    (∀ i (w : List (Fin 3)), w.length ≤ n+1 → ‖F i (w.map axis)‖ ≤ Mforce) →
    let C (t : I) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : I) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let DC (t : I) (i j : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (true,j)) ((t:ℝ),x) : ℝ) : ℂ)+
        ∑ k, partialCoeff (axis k) (C t i j) x*V t k x
    let Dg (t : I) (i : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (false,0)) ((t:ℝ),x) : ℝ) : ℂ)+
        ∑ k, partialCoeff (axis k) (g t i) x*V t k x
    (∀ t i j, boundedSobolevCoefficient 0 (C t i j)) →
    (∀ t i j, boundedSobolevCoefficient 0 (DC t i j)) →
    (∀ t i, boundedSobolevCoefficient 0 (g t i)) → (∀ t i, boundedSobolevCoefficient 0 (Dg t i)) →
    let A (i : Fin 3) (j : (Bool × Fin 3) ⊕ Bool) (t : I) : Space → ℂ :=
      match j with
      | .inl (false,k) => C t i k
      | .inl (true,k) => DC t i k
      | .inr false => Dg t i
      | .inr true => g t i
    (∀ i j t, ContDiff ℝ ∞ (A i j t)) →
    (∀ i j, HasContinuousBoundedSpatialDerivativesTo (n+1) (A i j)) →
    (∀ i j (w : List (Fin 3)), w.length ≤ n+1 → ∀ t x, ‖orderedDerivative (w.map axis) (A i j t) x‖ ≤ B) →
    ∀ {ρ : SpaceTime → ℝ} {Cmass : ℝ}, 0 ≤ Cmass → slabVolume T ≤ ENNReal.ofReal Cmass • slabMassMeasure T ρ →
    ∀ (G₀ : MassSlabL2 T ρ) (W : Fin 3 → TimeL2 T L²c) (S : Fin 3 → SpaceTime → ℂ),
    (∀ i, ∀ᵐ t ∂τ, (fun x => S i (t,x)) =ᵐ[volume] W i t) →
    (∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G₀ z i) →
    (∀ i, ∀ᵐ t ∂τ, Dℂ (W i t) =
      weightedJacobiRegularSource (V (s t)) (C (s t)) (DC (s t)) (g (s t)) (Dg (s t))
        (Dℂ (Z [] t)) (Dℂ (r [] t)) (Dℂ (Y [] t)) (fun j => Dℂ (Q j [] t))
        (fun j => Dℂ (F j [] t)) (fun j => Dℂ (H j [] t)) i) →
    ∃ U : List Space → HilbertSpatialL2 (TimeL2 T Space),
      HasSpatialWeakDerivativesTo (n+1) U ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 →
        ‖U (w.map axis)‖ ≤ K*(Mforce+(2:ℝ)^w.length*(3:ℝ)^(w.length+1)*(B*(P^d*M))) := by
  obtain ⟨d,hRemainders⟩ := exists_fixedJacobiBesselRemainders_of_background b a₀
  let Mcoord (i : Fin 3) := (spatialAxisInsert i).comp (Complex.reCLM.compLpL 2 (volume : Measure Space))
  let R₀ := ∑ i : Fin 3, ‖Mcoord i‖
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max d 4,8*(1+R₀),by positivity,?_⟩
  intro T P a R hT hP n hn c v I τ s V hv hc hvs Bg hBg hBg₀ hBudget Z r Y Q H F
    hZ hr hY hQ hH hF M Mforce B hM hMforce hB hWord hFword C g DC Dg hC hDC hg hDg A hA hJets hCap
    ρ Cmass hCmass hLower G₀ W S hS hReal hFormula
  obtain ⟨X,Z',Y',Q',hX₀,hY'₀,hZ'₀,hQ'₀,hX,hY',hZ',hQ',hNorm⟩ :=
    hRemainders hT hP hn hv hc hvs Bg hBg hBg₀ hBudget Z r Y Q H hZ hr hY hQ hH hM hWord
  let M' := P^(max d 4)*M
  have hM' : 0 ≤ M' := mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) hM
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hd : P^d*M ≤ M' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (le_max_left _ _)) hM
  have h9 : 9*M ≤ M' := mul_le_mul_of_nonneg_right
    (((by norm_num : (9:ℝ) ≤ (2:ℝ)^4).trans (pow_le_pow_left₀ zero_le_two hP 4)).trans
      (pow_le_pow_right₀ hP₁ (le_max_right _ _))) hM
  have hPart (i : Fin 3) :
      ∃ U : List Space → TimeL2 T L²c, U [] = W i ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) U ∧
        ∀ w : List (Fin 3), w.length ≤ n+1 → ‖U (w.map axis)‖ ≤
          ‖F i (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(B*M') := by
    apply exists_fixed_weightedJacobiRegular_timeJets hT (n+1) V hv C DC g Dg hC hDC hg hDg i
      (Z []) (r []) (Y []) (fun j => Q j []) (fun j => F j []) (fun j => H j []) (W i) (hFormula i)
      Z' X Q' Y' (F i) hZ' hX hQ' hY' (hF i) rfl hZ'₀ hX₀ hQ'₀ hY'₀ (hA i) (hJets i) hB hM' (hCap i)
    intro j w hw
    rcases j with ⟨flag,j⟩ | flag <;> cases flag
    · exact (hNorm j w hw).1.trans hd
    · exact ((hNorm j w hw).2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) hM)).trans h9
    · exact (hNorm i w hw).2.2.2.trans h9
    · exact (hNorm i w hw).2.1.trans hd
  choose U hU₀ hU hUbound using hPart
  obtain ⟨W',hW',hBase,hWbound⟩ := exists_originalJacobiSource_spatialJets_bound hCmass hLower
    (n+1) G₀ U hU S (fun i => by rw [hU₀ i]; exact hS i) hReal
  refine ⟨W',hW',hBase,?_⟩
  intro w hw
  let B' := (2:ℝ)^w.length*(3:ℝ)^(w.length+1)*(B*M')
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  calc
    _ ≤ ∑ i, ‖Mcoord i‖*‖U i (w.map axis)‖ := hWbound _ (by simpa only [List.length_map] using hw)
    _ ≤ ∑ i, ‖Mcoord i‖*(Mforce+8*B') := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hUbound i w hw).trans (by dsimp only [B']; nlinarith only [hFword i w hw])) (norm_nonneg _)
    _ = R₀*(Mforce+8*B') := (Finset.sum_mul _ _ _).symm
    _ ≤ 8*(1+R₀)*(Mforce+B') := by nlinarith only [hR₀,hMforce,hB']

set_option maxHeartbeats 28000000 in
theorem exists_fixed_finiteOriginalJacobiRegularSource_spatialJets (b a₀ : ℕ) :
    ∃ d : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ {T P a R : ℝ} (hT : 0 ≤ T), 2 ≤ P → ∀ {n : ℕ}, n < b →
    ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let s := projIcc 0 T hT
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    ∀ (hv : ∀ t, BoundedBesselCoefficientWords (V t)),
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∀ (Z r Y : List Space → TimeL2 T L²c) (Q H F : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n Y →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (F i)) →
    ∀ {M Mforce B : ℝ}, 0 ≤ M → 0 ≤ Mforce → 0 ≤ B →
    (∀ w : List (Fin 3), w.length ≤ n →
      ‖Z (w.map axis)‖ ≤ M ∧ ‖r (w.map axis)‖ ≤ M ∧ ‖Y (w.map axis)‖ ≤ M ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) →
    (∀ i (w : List (Fin 3)), w.length ≤ n+1 → ‖F i (w.map axis)‖ ≤ Mforce) →
    let rawC (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let rawg (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let rawDC (t : ℝ) (i j : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (true,j)) (t,x) : ℝ) : ℂ)+
        ∑ k, partialCoeff (axis k) (rawC t i j) x*(v (t,x) k:ℂ)
    let rawDg (t : ℝ) (i : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (false,0)) (t,x) : ℝ) : ℂ)+
        ∑ k, partialCoeff (axis k) (rawg t i) x*(v (t,x) k:ℂ)
    let C (t : ℝ) := rawC (s t)
    let g (t : ℝ) := rawg (s t)
    let DC (t : ℝ) := if t ∈ Ioo 0 T then rawDC t else 0
    let Dg (t : ℝ) := if t ∈ Ioo 0 T then rawDg t else 0
    ∀ (hC : ∀ t i j, MemLp (C t i j) ⊤ (volume : Measure Space))
      (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space))
      (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space))
      (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space)),
    let A (i : Fin 3) (j : (Bool × Fin 3) ⊕ Bool) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => C t i k
      | .inl (true,k) => DC t i k
      | .inr false => Dg t i
      | .inr true => g t i
    (∀ i j t, ContDiff ℝ ∞ (A i j t)) →
    ∀ (cap : Fin 3 → ((Bool × Fin 3) ⊕ Bool) → List Space → ℝ),
    (∀ i j l, 0 ≤ cap i j l) →
    (∀ i j l, l.length ≤ n+1 → ∀ t x, ‖orderedDerivative l (A i j t) x‖ ≤ cap i j l) →
    (∀ i j l, l.length ≤ n+1 → AEStronglyMeasurable
      (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2) (τ.prod (volume : Measure Space))) →
    (∀ i j (w : List (Fin 3)), w.length ≤ n+1 → ∀ᵐ t ∂τ, ∀ x,
      ‖orderedDerivative (w.map axis) (A i j t) x‖ ≤ B) →
    ∀ {ρ : SpaceTime → ℝ} {Cmass : ℝ}, 0 ≤ Cmass → slabVolume T ≤ ENNReal.ofReal Cmass • slabMassMeasure T ρ →
    ∀ (G₀ : MassSlabL2 T ρ) (W : Fin 3 → TimeL2 T L²c) (S : Fin 3 → SpaceTime → ℂ),
    (∀ i, ∀ᵐ t ∂τ, (fun x => S i (t,x)) =ᵐ[volume] W i t) →
    (∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G₀ z i) →
    (∀ i, ∀ᵐ t ∂τ, W i t = finiteJacobiRegularSourceL2 (hv (s t)) (hC t) (hDC t) (hg t) (hDg t)
      (Z [] t) (r [] t) (Y [] t) (fun j => Q j [] t) (fun j => F j [] t) (fun j => H j [] t) i) →
    ∃ U : List Space → HilbertSpatialL2 (TimeL2 T Space),
      HasSpatialWeakDerivativesTo (n+1) U ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 →
        ‖U (w.map axis)‖ ≤ K*(Mforce+(2:ℝ)^w.length*(3:ℝ)^(w.length+1)*(B*(P^d*M))) := by
  obtain ⟨d,hRemainders⟩ := exists_fixedFiniteJacobiBesselRemainders_of_background b a₀
  let Mcoord (i : Fin 3) := (spatialAxisInsert i).comp (Complex.reCLM.compLpL 2 (volume : Measure Space))
  let R₀ := ∑ i : Fin 3, ‖Mcoord i‖
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max d 4,8*(1+R₀),by positivity,?_⟩
  intro T P a R hT hP n hn c v I τ s V hv hc hvs Bg hBg hBg₀ hBudget Z r Y Q H F
    hZ hr hY hQ hH hF M Mforce B hM hMforce hB hWord hFword rawC rawg rawDC rawDg C g DC Dg hC hDC hg hDg A hA cap hCap₀ hCap hMeas hCoef
    ρ Cmass hCmass hLower G₀ W S hS hReal hFormula
  obtain ⟨X,Z',Y',Q',hX₀,hY'₀,hZ'₀,hQ'₀,hX,hY',hZ',hQ',hNorm⟩ :=
    hRemainders hT hP hn hv hc hvs Bg hBg hBg₀ hBudget Z r Y Q H hZ hr hY hQ hH hM hWord
  let M' := P^(max d 4)*M
  have hM' : 0 ≤ M' := mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) hM
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hd : P^d*M ≤ M' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (le_max_left _ _)) hM
  have h9 : 9*M ≤ M' := mul_le_mul_of_nonneg_right
    (((by norm_num : (9:ℝ) ≤ (2:ℝ)^4).trans (pow_le_pow_left₀ zero_le_two hP 4)).trans
      (pow_le_pow_right₀ hP₁ (le_max_right _ _))) hM
  have hPart (i : Fin 3) :
      ∃ U : List Space → TimeL2 T L²c, U [] = W i ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) U ∧
        ∀ w : List (Fin 3), w.length ≤ n+1 → ‖U (w.map axis)‖ ≤
          ‖F i (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(B*M') := by
    apply exists_fixed_finiteJacobiRegular_timeJets hT (n+1) V hv C DC g Dg hC hDC hg hDg i
      (Z []) (r []) (Y []) (fun j => Q j []) (fun j => F j []) (fun j => H j []) (W i) (hFormula i)
      Z' X Q' Y' (F i) hZ' hX hQ' hY' (hF i) rfl hZ'₀ hX₀ hQ'₀ hY'₀ (hA i) (cap i) (hCap₀ i) (hCap i) (hMeas i) hB hM' (hCoef i)
    intro j w hw
    rcases j with ⟨flag,j⟩ | flag <;> cases flag
    · exact (hNorm j w hw).1.trans hd
    · exact ((hNorm j w hw).2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) hM)).trans h9
    · exact (hNorm i w hw).2.2.2.trans h9
    · exact (hNorm i w hw).2.1.trans hd
  choose U hU₀ hU hUbound using hPart
  obtain ⟨W',hW',hBase,hWbound⟩ := exists_originalJacobiSource_spatialJets_bound hCmass hLower
    (n+1) G₀ U hU S (fun i => by rw [hU₀ i]; exact hS i) hReal
  refine ⟨W',hW',hBase,?_⟩
  intro w hw
  let B' := (2:ℝ)^w.length*(3:ℝ)^(w.length+1)*(B*M')
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  calc
    _ ≤ ∑ i, ‖Mcoord i‖*‖U i (w.map axis)‖ := hWbound _ (by simpa only [List.length_map] using hw)
    _ ≤ ∑ i, ‖Mcoord i‖*(Mforce+8*B') := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hUbound i w hw).trans (by dsimp only [B']; nlinarith only [hFword i w hw])) (norm_nonneg _)
    _ = R₀*(Mforce+8*B') := (Finset.sum_mul _ _ _).symm
    _ ≤ 8*(1+R₀)*(Mforce+B') := by nlinarith only [hR₀,hMforce,hB']

end ChaplyginBlowup.Acoustic
