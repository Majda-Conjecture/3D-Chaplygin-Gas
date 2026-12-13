import ChaplyginBlowup.PreparedPacketNewtonGeneralNeighborhood

/-! Preserve the general-sound entry selected by the packet construction.
Its exact public type agrees with K's f5edaa1 interface; the proof now
uses the uniform common-radius neighborhood on the same state and flow. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev Variational Helmholtz

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_preparedPacket_trialNeighborhood_with_sound_bounds
    {B Cinv κ₀ Qmax d D ν : ℝ} (hB : 1 ≤ B) (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (hd : 0 < d) (hD : 0 ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T freq G a P₀ ε C η Rprev Rmean : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G → 1 < a → a ≤ (3:ℝ)/2 →
      0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    let Y := Real.exp (B*G)
    2 ≤ P₀ → T ≤ P₀ → d⁻¹ ≤ P₀ → D ≤ P₀ → C ≤ P₀ → Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
    Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Y →
    T⁻¹ ≤ Y → ε⁻¹ ≤ Y → (1-ν)⁻¹ ≤ Y →
    1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P₀^276 ∧
    ∀ {K e M Q F Bflow : ℝ}, 0 ≤ K → 0 < e → 0 ≤ Q → 1 ≤ F → 0 ≤ Bflow →
      K ≤ Y → e⁻¹ ≤ Y → F ≤ Y → Bflow ≤ Y →
      T*M ≤ η → Q*T^2/Real.pi^2 ≤ 1-3*η →
    let p := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le p b),
      (∀ q, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+q),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b q) u = base) →
      ‖base‖ ≤ Y →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
      ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
      (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      (∀ (t : I) x, let z : SpaceTime := (t,x)
        d+e ≤ c z ∧ c z ≤ D-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z ∧
          ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
          ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K) →
      (∀ (t : I) x, ‖v (t,x)‖+1 ≤ P₀ ∧ ‖velocityJacobian v (t,x)‖+1 ≤ P₀ ∧
        |relativeMassResidual (fun y => (c y)⁻¹) v (t,x)|+1 ≤ P₀) →
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M →
      (∀ᵐ z ∂slabVolume T, ∀ q : Space,
        ⟪effectiveJacobiCurvature (fun y => (c y)⁻¹) v z q,q⟫ ≤ Q*‖q‖^2) →
    ∀ (radialBound : ℝ → ℝ), Measurable radialBound → AntitoneOn radialBound (Ioi 0) → (∀ r, 0 ≤ radialBound r) →
      (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ radialBound ‖x‖) →
      (let σ := (volume : Measure ℝ).restrict (Ioi 0)
       eLpNorm radialBound 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm radialBound 4 σ ≤ ENNReal.ofReal (3*ε/4)) →
      PreparedPacketClosedFlow T v F Bflow →
      ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro d₀ k₀ dLow
  have kLower : 2 ≤ k₀ := by dsimp only [k₀,d₀]; omega
  have order : max k₀ 2 = max k₀ 1 := by
    rw [max_eq_left kLower,max_eq_left ((by decide : (1:ℕ) ≤ 2).trans kLower)]
  dsimp only [dLow]
  rw [order]
  let answer := exists_preparedPacket_trialNeighborhood_uniform_sound_bounds (Qmax := Qmax) hB hi hk₀ bLin b hLin hb
  let Bphys := answer.choose
  let γ := answer.choose_spec.choose
  have facts := answer.choose_spec.choose_spec
  refine Exists.intro Bphys (Exists.intro γ ⟨facts.1,facts.2.1,?_⟩)
  intro T freq G a P₀ ε C η Rprev Rmean hT hf hG hLog ha ha' hε hC hQmax hη hη₈ κle
    hP₀ T₀ d₀cap D₀cap C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv νInv Wcap
  exact facts.2.2 hT hf hG hLog hd hD hν hν₁ ha ha' hε hC hQmax hη hη₈ κle
    hP₀ T₀ d₀cap D₀cap C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv νInv Wcap

end ChaplyginBlowup.Acoustic
