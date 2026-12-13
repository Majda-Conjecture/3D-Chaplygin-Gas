import ChaplyginBlowup.ManuscriptNewtonCommonWeightRadius

/-! Select the weight radius before the graph trial and the finite
profile frequency, using only the prepared low physical caps. -/

noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz

theorem exists_manuscriptNewtonRadius_before_trials_with_existing_radii
    {P T d D C Cinv η a Rprev Rmean : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hCinv : 0 ≤ Cinv) (hη : 0 < η) (ha : |a| ≤ (3:ℝ)/2)
    (hTcap : T ≤ P) (hdcap : d⁻¹ ≤ P) (hDcap : D ≤ P) (hCcap : C ≤ P)
    (hCinvCap : Cinv ≤ P) (hηcap : η⁻¹ ≤ P) (hmcap : massEstimateConstant ≤ P)
    (hPrev : Rprev ≤ P^276) (hMean : Rmean ≤ P^276) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^276 ∧
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (κ : ℝ),
        η ≤ κ → (∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ P) →
        (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ P) →
        lpNorm (velocityJacobian v) ⊤ (slabVolume T) ≤ P →
        lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ P →
        Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ P →
        let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
        let I := ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v
        let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
        I*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
          Cinv*T*lpNorm β ⊤ (slabVolume T)+
          Cinv^2*T^2*lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  let S := (SpaceTime → ℝ) × (SpaceTime → Space) × ℝ
  let caps (s : S) :=
    η ≤ s.2.2 ∧ (∀ᵐ z ∂slabVolume T, ‖s.2.1 z‖ ≤ P) ∧
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian s.2.1 z‖ ≤ P) ∧
    lpNorm (velocityJacobian s.2.1) ⊤ (slabVolume T) ≤ P ∧
    lpNorm (relativeMassResidual (fun z => (s.1 z)⁻¹) s.2.1) ⊤ (slabVolume T) ≤ P ∧
    Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T s.1 s.2.1) ≤ P
  let I := {s : S // caps s}
  obtain ⟨R,hR,hUpper,h⟩ := exists_manuscriptNewtonCommonWeightRadius_with_existing_radii hP hT hd hD hC hCinv hη ha
    hTcap hdcap hDcap hCcap hCinvCap hηcap hmcap hPrev hMean
    (fun i : I => i.1.1) (fun i : I => i.1.2.1) (fun i : I => i.1.2.2)
    (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.1)
    (fun i => i.2.2.2.2.2.1) (fun i => i.2.2.2.2.2.2)
  refine ⟨R,hR,hUpper,?_⟩
  intro c v κ hκ hv hJ hJcap hΓ hM
  exact h ⟨⟨c,v,κ⟩,hκ,hv,hJ,hJcap,hΓ,hM⟩

theorem exists_manuscriptNewtonRadius_before_trials
    {P T d D C Cinv η a Rprev Rmean : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hCinv : 0 ≤ Cinv) (hη : 0 < η) (ha : |a| ≤ (3:ℝ)/2)
    (hTcap : T ≤ P) (hdcap : d⁻¹ ≤ P) (hDcap : D ≤ P) (hCcap : C ≤ P)
    (hCinvCap : Cinv ≤ P) (hηcap : η⁻¹ ≤ P) (hmcap : massEstimateConstant ≤ P)
    (hPrev : Rprev ≤ P^39) (hMean : Rmean ≤ P^39) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^276 ∧
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (κ : ℝ),
        η ≤ κ → (∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ P) →
        (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ P) →
        lpNorm (velocityJacobian v) ⊤ (slabVolume T) ≤ P →
        lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ P →
        Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ P →
        let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
        let I := ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v
        let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
        I*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
          Cinv*T*lpNorm β ⊤ (slabVolume T)+
          Cinv^2*T^2*lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  have hPow : P^39 ≤ P^276 := pow_le_pow_right₀ (one_le_two.trans hP) (by decide)
  exact exists_manuscriptNewtonRadius_before_trials_with_existing_radii hP hT hd hD hC hCinv hη ha
    hTcap hdcap hDcap hCcap hCinvCap hηcap hmcap (hPrev.trans hPow) (hMean.trans hPow)

/-- The mean solve and Newton trials use the same selected radius when the
mean's low-order cap is included in the trial cap. -/
theorem meanRadius_budget_le_newtonRadiusBudget {Pwt P₀ : ℝ}
    (hPwt : 2 ≤ Pwt) (hP : Pwt ≤ P₀) : Pwt^45 ≤ P₀^276 :=
  (pow_le_pow_left₀ (zero_le_two.trans hPwt) hP 45).trans
    (pow_le_pow_right₀ (one_le_two.trans (hPwt.trans hP)) (by decide))

end ChaplyginBlowup.Acoustic
