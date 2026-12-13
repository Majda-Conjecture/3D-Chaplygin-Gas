import ChaplyginBlowup.FirstPacketSecondSoundCoefficientJets
import ChaplyginBlowup.FirstPacketHessianArrayCost
import ChaplyginBlowup.FirstPacketHessianRemainderCost
import ChaplyginBlowup.SoundProfilePreparedCurvatureCost
import ChaplyginBlowup.SoundProfileClosedCostInduction
import ChaplyginBlowup.SeedAngularPrimitiveGevrey

/-! On the same completed packet, the physical sound jets and the enthalpy
error have polynomial bounds in a common prefactor chosen before frequency. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 23500000 in
/-- For fixed truncation order the array cost is independent of the frequency,
the packet and the Mach number. The explicit fast matrix is retained. -/
theorem exists_first_packet_sound_and_enthalpy_hessian_price (N : ℕ) (hN : 2 ≤ N) :
    ∃ price : ℝ, 1 ≤ price ∧ ∀ {T w R ℓ freq Peak U E : ℝ}
      {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
        (fun z => (Angle.profile ℓ z.2 • a z.1,0))),
      0 < T → 1 ≤ freq → 0 < ℓ → ℓ ≤ 1 →
      P.CommonCostBound U U → (∀ t, 0 < amp t ∧ amp t ≤ Peak) → Peak ≤ Real.exp U →
      Real.exp (price*U) ≤ E → 2*Real.pi ≤ E → ℓ⁻¹ ≤ E →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let b (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫_ℝ/(c z*‖normal z‖^2)
      let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
      let Z (z : SpaceTime) := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
      let H (s : Space → ℝ) (x : Space) := fderiv ℝ (gradient (fun y => (1-(s y)^2)/2)) x
      ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
      ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S →
      (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) →
      (∀ (t : I) x, normal (t,x) = gradient (fun y => φ (t,y)) x) →
      (∀ (t : I) x θ, (P.oscillation 2 ((t,x),θ)).snd =
        b (t,x)*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) θ) →
      (∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ (t,y))) x‖ ≤ E^i) →
      (∀ (t : I) x, |c (t,x)| ≤ E ∧ ‖gradient (fun y => c (t,y)) x‖ ≤ E ∧
        ‖fderiv ℝ (gradient (fun y => c (t,y))) x‖ ≤ E) →
      ∀ (t : I) (x : Space),
        let base (y : Space) := c (t,y)
        let sound (y : Space) := (Z (t,y)).snd
        let fast := leadingPacketEnthalpyHessian (normal (t,x)) 1
          (⟪normal (t,x),velocityJacobian v (t,x) (a (t,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (t,x)))
        |sound x-base x| ≤ (15*E^4)*(freq^2)⁻¹ ∧
        ‖gradient (sound-base) x‖ ≤ (15*E^4)*freq⁻¹ ∧
        |sound x| ≤ 15*E^4 ∧ ‖gradient sound x‖ ≤ 15*E^4 ∧
        ‖fderiv ℝ (gradient sound) x‖ ≤ 15*E^4 ∧
        ∃ err : Space →L[ℝ] Space, H sound x-H base x = fast+err ∧
          ‖err‖ ≤ (103*E^7)*(freq⁻¹+(freq^2)⁻¹) := by
  let L := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖
  let wordCost := 2+Real.log (2:ℝ)+Real.log (4:ℝ)+Real.log (max 1 (N:ℝ))+Real.log (2:ℝ)
  let weightCost := 5+(4:ℝ)^16+2*Real.log (24:ℝ)
  let arrayCost := wordCost+weightCost+Real.log (256:ℝ)+Real.log (max 1 L)
  let price := max 1 arrayCost
  refine ⟨price,le_max_left _ _,?_⟩
  intro T w R ℓ freq Peak U E X normal a v K c φ amp P hT hf hℓ hℓ₁ costs amplitude peakPrice
    arrayPrice periodPrice widthPrice I S b V Z H hv hc ha hm hφ nonzero normalEq second phaseJets parentJets
  have hAU : P.A ≤ U := (le_add_of_nonneg_left zero_le_one).trans costs.1
  have hU : 1 ≤ U := (le_add_of_nonneg_right P.exponent_nonneg).trans costs.1
  have hPeak : 0 ≤ Peak := (amplitude ⟨0,le_rfl,hT.le⟩).1.le.trans (amplitude _).2
  have measured := firstPacket_hessian_caps_of_measured_arrays (L := L) P.meanCap P.oscillationCap hN hU
    (norm_nonneg _) P.exponent_nonneg hAU P.radius_one_le costs.2.1 hPeak peakPrice P.caps_nonneg costs.2.2
  have grow : Real.exp (arrayCost*U) ≤ E := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right 1 arrayCost) (zero_le_one.trans hU))).trans arrayPrice
  have liftCap {x : ℝ} (h : x ∈ Icc 0 (Real.exp (arrayCost*U))) : x ∈ Icc 0 E := ⟨h.1,h.2.trans grow⟩
  have hE : 1 ≤ E := (Real.one_le_exp (mul_nonneg (zero_le_one.trans (le_max_left 1 arrayCost))
    (zero_le_one.trans hU))).trans arrayPrice
  have hE₀ := zero_le_one.trans hE
  have own : E ∈ Icc 0 E := ⟨hE₀,le_rfl⟩
  obtain ⟨_,hb,hM,hC,hJ⟩ := measured
  have fixed := firstPacket_hessian_and_sound_jet_costs hE (liftCap hb) (liftCap hM) (liftCap hC) (liftCap hJ)
    own ⟨(by positivity : 0 ≤ 2*Real.pi),periodPrice⟩ ⟨inv_nonneg.mpr hℓ.le,widthPrice⟩ own own own
  have coefficient := P.second_sound_coefficient_spatial_jets hT hN hℓ hℓ₁ hPeak amplitude b second
  have hZ : ContDiffOn ℝ ∞ Z S := (hv.prodMk hc).add (ContDiffOn.sum (fun i hi =>
    (((P.completedStateWords hT amplitude i hi).1.comp (contDiffOn_id.prodMk (hφ.const_smul freq))
      (fun _ hz => ⟨hz,mem_univ _⟩)).const_smul ((freq⁻¹)^i))))
  have slope (β : ℝ) : |deriv (Angle.profile ℓ) β| ≤ ℓ⁻¹ := by
    rw [Angle.deriv_profile hℓ hℓ₁]
    exact abs_le.mpr ⟨(neg_le_neg ((one_le_inv₀ hℓ).mpr hℓ₁)).trans (Angle.slope_bounds hℓ hℓ₁ β).1,
      (Angle.slope_bounds hℓ hℓ₁ β).2⟩
  intro t x base sound fast
  have jets := (coefficient t).2 x
  have finite := P.phaseGraph_sound_jets_and_enthalpyHessian_of_completedWords
    hT hN hf hPeak hE₀ amplitude t x 1 (a (t,x)) (one_smul ℝ (a (t,x))).symm hZ hv hc ha hm hφ
    (Angle.profile_smooth hℓ hℓ₁) nonzero (normalEq t x) (fun z hz β => second ⟨z.1,hz.1⟩ z.2 β)
    (Angle.profile_periodic hℓ hℓ₁) (Angle.averageOf_profile_eq_zero hℓ hℓ₁) (Angle.profile_abs_le hℓ hℓ₁)
    slope jets.1 jets.2.1 jets.2.2 (phaseJets t x) (parentJets t x).1 (parentJets t x).2.1 (parentJets t x).2.2
  obtain ⟨⟨valueDiff,gradientDiff,valueBound,gradientBound,hessianBound⟩,err,identity,errorBound⟩ := finite
  exact ⟨valueDiff.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hE₀).trans fixed.2.1)
      (inv_nonneg.mpr (sq_nonneg _))),
    gradientDiff.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hE₀).trans fixed.2.2.1)
      (inv_nonneg.mpr (zero_le_one.trans hf))),
    valueBound.trans fixed.2.1,gradientBound.trans fixed.2.2.1,hessianBound.trans fixed.2.2.2,
    err,identity,errorBound.trans (mul_le_mul_of_nonneg_right fixed.1.2
      (add_nonneg (inv_nonneg.mpr (zero_le_one.trans hf)) (inv_nonneg.mpr (sq_nonneg _))))⟩

end ChaplyginBlowup.Seed
