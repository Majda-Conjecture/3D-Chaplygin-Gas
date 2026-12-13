import ChaplyginBlowup.PhysicalPiolaCoefficientsFromClosedFlow
import ChaplyginBlowup.PiolaFiniteMassPowerOrderBound

/-! Fixed-order bounds for the actual Piola source, energy, and
velocity readout coefficients of the particle flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 12000000 in
theorem exists_fixedPiolaCoefficients_of_closed_particle_flow (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ e : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {X v : SpaceTime → Space}, ClosedSlabFlowRegularity T X v →
    ∀ (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {path : Space → Trace T Space},
    ContDiff ℝ ∞ path →
    (∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x)) →
    (∀ x (t : Icc (0:ℝ) T), path x t = X (t,x)) →
    (∀ x, path x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (path x))) →
    (∀ x, X (0,x) = x) →
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    (∀ (t : I) x, 0 < (velocityJacobian X (t,x)).det) →
    ∀ {K Lv : ℝ}, 1 ≤ K → 1 ≤ Lv → 1+T ≤ P^a₀ → K ≤ P^a₀ → Lv ≤ P^a₀ →
    (∀ z ∈ slab, ‖velocityJacobian X z‖ ≤ K) → (∀ z ∈ slab, ‖inverseFlowJacobian X z‖ ≤ K) →
    ∀ (back : I → Space → Space), (∀ s, ContDiff ℝ ∞ (back s)) →
    (∀ (s : Icc (0:ℝ) T) x, X (s,back s x) = x) → (∀ s x, back s (X (s,x)) = x) →
    (∀ (t : I) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ Lv) →
    ∀ {c γ : SpaceTime → ℝ} (Bg : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)) (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    let ρ (y : SpaceTime) := (c y)⁻¹
    let w (t : I) (x : Space) := lagrangianMass X ρ (t,x)
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) → (∀ t : I, ContDiff ℝ ∞ (w t)) →
    (∀ t x, w t x ∈ Icc P⁻¹ P) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    let D (z : SpaceTime) := velocitySkew v (flowLift X z)+conjugatingTransport a R v (flowLift X z) • 1
    let M := massScaledFlowJacobian X ρ
    let Read (z : SpaceTime) := (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z
    ∃ Nsrc Nmat Nread : ℝ, 0 < Nsrc ∧ 0 < Nmat ∧ 0 ≤ Nread ∧ Nsrc ≤ P^e ∧ Nmat ≤ P^e ∧ Nread ≤ P^e ∧
      ∀ t : I,
        (CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) (b+2) Nsrc ∧
          CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian v (flowLift X (t,x)))) (b+2) Nsrc) ∧
        (CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) (b+2) Nmat ∧
          CoordinateL2Bound (fun x => spatialOperatorEntries (D (t,x))) (b+2) Nmat) ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (Read (t,x)-1)) (b+2) Nread := by
  obtain ⟨eRaw,hRaw⟩ := exists_physicalPiola_coefficients_of_closed_particle_flow a₀
  let k := b+2
  let E := Real.exp ((eRaw:ℝ)*(((k:ℝ)+1)^3*Real.log ((k:ℝ)+2)))
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt E (by norm_num : (1:ℝ) < 2)
  let d := eRaw*(k+1)+q+a₀
  obtain ⟨e,hScale⟩ := exists_finite_flowMassPower_coordinateBounds b d hb 1
  refine ⟨max e d,?_⟩
  intro T P a R hT hP hR ha X v hFlow Ftime path hPath hField hPathRep hPathEq hStart I slab hDet
    K Lv hK hLv hTP hKP hLP hForward hBackward back hBack hXBack hBackX hGrad
    c γ Bg Γ A hBg hΓ hBg₀ hΓ₀ hc hv hγ hcRan ρ w hXs hwS hWRan hLow D M Read
  let H (j : ℕ) := weightedInverseBackgroundSobolevNorm j Bg Γ A
  let N := P^(eRaw*(k+1))*E*H k
  have hp₁ := one_le_two.trans hP
  have hH₀ (j : ℕ) : 0 ≤ H j := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  have hHpos : 0 < H k := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  have hN : 0 < N := by dsimp only [N,E]; positivity
  have hBase : (3:ℝ)^5*H 4 ≤ P^a₀ :=
    (mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (by omega : 5 ≤ b+3))
      (weightedInverseBackgroundSobolevNorm_monotone Bg Γ A (by dsimp only [k]; omega : 4 ≤ k))
      (hH₀ 4) (by positivity)).trans hLow
  have hHk : H k ≤ P^a₀ := (le_mul_of_one_le_left (hH₀ k) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hLow
  have hNpow : N ≤ P^d := calc
    _ ≤ P^(eRaw*(k+1))*P^q*P^a₀ := mul_le_mul
      (mul_le_mul_of_nonneg_left (hq.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity))
      hHk (hH₀ _) (by positivity)
    _ = P^d := by dsimp only [d]; rw [pow_add,pow_add]
  have hRawFixed := hRaw hT hP hR ha hFlow Ftime hPath hField hPathRep hPathEq hStart hDet
    hK hLv hTP hKP hLP hForward hBackward back hBack hXBack hBackX hGrad k
    (by dsimp only [k]; omega) Bg Γ A hBg hΓ hBg₀ hΓ₀ hc hv hγ hcRan hBase
  have hRawLp (t : I) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) (b+2) N ∧
      CoordinateL2Bound (fun x => w t x-1) (b+2) N := ⟨(hRawFixed t).1,(hRawFixed t).2.1⟩
  have hRawLower (t : I) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) b N ∧
      CoordinateL2Bound (fun x => w t x-1) b N :=
    ⟨fun l hl => (hRawLp t).1 l (hl.trans (by omega)),fun l hl => (hRawLp t).2 l (hl.trans (by omega))⟩
  have hScaleN : N ≤ (P^(d*(b+1))*Real.exp ((d:ℝ)*(((b:ℝ)+1)^4)))*N :=
    le_mul_of_one_le_left hN.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp₁)
      (Real.one_le_exp (by positivity)))
  have scale (p : ℝ) (hp : |p| ≤ 3) :=
    hScale hP le_rfl X ρ hXs hwS hWRan hN hN hN.le hNpow hScaleN hRawLp hRawLower p hp
  obtain ⟨A₀,_,hA₀,_,hA₀pow,_,hA₀Lp,_⟩ := scale (-(1/2):ℝ) (by norm_num)
  obtain ⟨A₁,_,hA₁,_,hA₁pow,_,hA₁Lp,_⟩ := scale (-1) (by norm_num)
  have hA₀P : A₀ ≤ P^e := (by linarith only [hA₀pow] : A₀ ≤ P^e)
  have hA₁P : A₁ ≤ P^e := (by linarith only [hA₁pow] : A₁ ≤ P^e)
  refine ⟨N,max N A₀,A₁,hN,hN.trans_le (le_max_left _ _),hA₁.le,
    hNpow.trans (pow_le_pow_right₀ hp₁ (le_max_right _ _)),max_le
      (hNpow.trans (pow_le_pow_right₀ hp₁ (le_max_right _ _)))
      (hA₀P.trans (pow_le_pow_right₀ hp₁ (le_max_left _ _))),
    hA₁P.trans (pow_le_pow_right₀ hp₁ (le_max_left _ _)),?_⟩
  intro t
  have hMform : (fun x => spatialOperatorEntries ((w t x)^(-(1/2):ℝ) • velocityJacobian X (t,x)-1)) =
      fun x => spatialOperatorEntries (M (t,x)-1) := by
    funext x
    have hwp : 0 ≤ w t x := (inv_pos.mpr (zero_lt_two.trans_le hP)).le.trans (hWRan t x).1
    change spatialOperatorEntries ((w t x)^(-(1/2):ℝ) • velocityJacobian X (t,x)-1) =
        spatialOperatorEntries ((Real.sqrt (w t x))⁻¹ • velocityJacobian X (t,x)-1)
    rw [Real.rpow_neg hwp,← Real.sqrt_eq_rpow]
  have hHread : CoordinateL2Bound (fun x => spatialOperatorEntries (Read (t,x)-1)) (b+2) A₁ := by
    simpa only [Read,w,Real.rpow_neg_one] using hA₁Lp t
  refine ⟨⟨(hRawFixed t).1,(hRawFixed t).2.2.1⟩,⟨?_,?_⟩,hHread⟩
  · have hL := hA₀Lp t
    change CoordinateL2Bound (fun x => spatialOperatorEntries ((w t x)^(-(1/2):ℝ) •
      velocityJacobian X (t,x)-1)) (b+2) A₀ at hL
    rw [hMform] at hL
    exact fun l hl => ⟨(hL l hl).1,(hL l hl).2.trans (le_max_right _ _)⟩
  · have hL := (hRawFixed t).2.2.2
    exact fun l hl => ⟨(hL l hl).1,(hL l hl).2.trans (le_max_left _ _)⟩

end ChaplyginBlowup.Acoustic
