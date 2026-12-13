import ChaplyginBlowup.AcousticFiniteRegularisedEnergy
import ChaplyginBlowup.TimeL2SourceApproximation

/-! The finite physical Friedrichs estimate in terms of the time L² norm
of the actual continuous source and the initial word budget. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The regularised local response to the original finite time L² word budget. -/
abbrev AcousticFiniteRegularisedL2Estimate {T : ℝ} (S : SymmetricSlabCoefficients T AcousticFibre)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (m : ℕ) (K : ℝ) : Prop :=
    ∀ (n : ℕ)
      (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace),
      (∀ (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) →
      ∀ (J F : List Space → ℝ → EnergySpace)
        (hFc : ∀ a : AcousticCoordinateWord m, ContinuousOn (F a.directions) (Icc 0 T)),
        (∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => J l t)) →
        (∀ (t : Icc (0:ℝ) T), ∃ V : List Space → EnergySpace,
          HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (spatialMollifier n (J [] t)) ∧
          ∀ (l : List Space) (hl : l.length ≤ m), HasDerivAt (J l)
            (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
              (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t) →
        ∀ {X M : ℝ}, (∑ a : AcousticCoordinateWord m, ‖J a.directions 0‖) ≤ X →
          (∑ a : AcousticCoordinateWord m, ‖continuousTimeL2 (hFc a)‖) ≤ M →
          ∀ t ∈ Icc 0 T, (∑ a : AcousticCoordinateWord m, ‖J a.directions t‖) ≤
            (X+Real.sqrt T*M)*Real.exp (K*T)

set_option maxHeartbeats 7500000 in
theorem acousticFinite_regularised_timeL2_estimate {T : ℝ} (hT : 0 ≤ T)
    {S : SymmetricSlabCoefficients T AcousticFibre} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (hEnergy : AcousticFiniteRegularisedEnergyEstimate S c v m K) :
    AcousticFiniteRegularisedL2Estimate S c v m K := by
  let W := AcousticCoordinateWord m
  intro n A hA J F hFc hJw hJD X M hX hM t ht
  let g (s : ℝ) := ∑ a : W, ‖F a.directions (projIcc 0 T hT s)‖
  have hgc : Continuous g := continuous_finsetSum _ fun a _ =>
    ((continuousOn_iff_continuous_domRestrict.mp (hFc a)).comp continuous_projIcc).norm
  have hgF (s : ℝ) (hs : s ∈ Icc 0 T) : (∑ a : W, ‖F a.directions s‖) = g s := by
    simp only [g,projIcc_of_mem hT hs,Subtype.coe_mk]
  have hSub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hgInt : (∫ s in 0..t, g s) ≤ Real.sqrt T*M := by
    rw [intervalIntegral.integral_congr (fun s hs => (hgF s (hSub hs)).symm),
      intervalIntegral.integral_finsetSum (fun a (_ : a ∈ (univ : Finset W)) =>
        ((hFc a).norm.mono hSub).intervalIntegrable)]
    exact (sum_le_sum fun a _ => integral_norm_le_continuousTimeL2 ht (hFc a)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _))
  have hX₀ : 0 ≤ X := (sum_nonneg fun _ _ => norm_nonneg _).trans hX
  have hM₀ : 0 ≤ M := (sum_nonneg fun _ _ => norm_nonneg _).trans hM
  exact (hEnergy n A hA J F hJw hJD g hgc (fun s hs => (hgF s hs).le) t ht).trans
    (mul_le_mul (add_le_add hX hgInt) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
      (Real.exp_nonneg _) (by positivity))


set_option maxHeartbeats 7500000 in
theorem exists_acousticFinite_regularised_normSum_bound_of_timeL2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ)
      (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace),
      (∀ (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) →
      ∀ (J F : List Space → ℝ → EnergySpace)
        (hFc : ∀ a : AcousticCoordinateWord m, ContinuousOn (F a.directions) (Icc 0 T)),
        (∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => J l t)) →
        (∀ (t : Icc (0:ℝ) T), ∃ V : List Space → EnergySpace,
          HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (spatialMollifier n (J [] t)) ∧
          ∀ (l : List Space) (hl : l.length ≤ m), HasDerivAt (J l)
            (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
              (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t) →
        ∀ {X M : ℝ}, (∑ a : AcousticCoordinateWord m, ‖J a.directions 0‖) ≤ X →
          (∑ a : AcousticCoordinateWord m, ‖continuousTimeL2 (hFc a)‖) ≤ M →
          ∀ t ∈ Icc 0 T, (∑ a : AcousticCoordinateWord m, ‖J a.directions t‖) ≤
            (X+Real.sqrt T*M)*Real.exp (K*T) := by
  obtain ⟨B,hB,hEnergy⟩ :=
    regularised_acoustic_finiteJet_normSum_bound basis hT S m hm G hc hv hG hG₀ hPrincipal hLower
  have hK : 0 ≤ S.energyGrowth+B := add_nonneg S.energyGrowth_nonneg hB
  exact ⟨_,hK,acousticFinite_regularised_timeL2_estimate hT hK hEnergy⟩

end ChaplyginBlowup.Acoustic
