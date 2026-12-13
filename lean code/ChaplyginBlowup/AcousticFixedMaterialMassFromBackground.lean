import ChaplyginBlowup.AcousticFixedClampedGraphResiduals
import ChaplyginBlowup.AcousticFixedMaterialMassCoefficientBounds
import ChaplyginBlowup.AcousticFixedMaterialMassProducts
import ChaplyginBlowup.AcousticFixedMaterialMassGraph

/-! Use the fixed physical background budget in the exact scalar
remainder, with no loss of order on the input fields. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal RealInnerProductSpace Distributions

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Helmholtz

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 18000000 in
theorem exists_fixed_weightedMaterialMass_timeJets_of_sliceBackground (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n < b →
    ∀ (c γ f : SpaceTime → ℝ) (v u q : SpaceTime → Space) (z : SpaceTime → ℝ) (r : TimeL2 T L²c),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let g := conjugatingLogGradient a R
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ P^a₀ →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x =
      (((c (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g x,u (t,x)⟫-
        ⟪g x,q (t,x)⟫-((c (t,x))⁻¹)*⟪spatialGradient c (t,x),q (t,x)⟫+
        (⟪v (t,x),g x⟫+γ (t,x))*z (t,x)):ℝ)) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    ∀ {M : ℝ}, 0 ≤ M →
    (∀ w : List (Fin 3), w.length ≤ n → ‖F (w.map axis)‖ ≤ M ∧ ‖Z (w.map axis)‖ ≤ M ∧
      ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M) →
    ∃ rJet : List Space → TimeL2 T L²c, rJet [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n rJet ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖rJet (w.map axis)‖ ≤ P^d*M := by
  obtain ⟨dA,hCoef⟩ := exists_fixedMaterialMassSliceCoefficient_pointwise_bounds b a₀ hb
  obtain ⟨dB,hWeight⟩ := pow_unbounded_of_one_lt ((3:ℝ)/2*(2:ℝ)^((b+1)^2)) (by norm_num : (1:ℝ)<2)
  let count := 16*((2:ℝ)^b*(3:ℝ)^(b+1))
  obtain ⟨dN,hCount⟩ := pow_unbounded_of_one_lt (1+count) (by norm_num : (1:ℝ)<2)
  let d := max dA dB
  refine ⟨d+dN,?_⟩
  intro T P a R hT hP hR ha n hn c γ f v u q z r I τ g hRange hcJoint hc hv hγ
    G Γ B hG hΓ hG₀ hΓ₀ hLow hr F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ M hM hNorm
  obtain ⟨hA,hAcap⟩ := hCoef (a := a) hP hR ha c γ v hRange hc hv hγ
    G Γ B hG hΓ hG₀ hΓ₀ hLow
  have hAtrace := fixedMaterialMassSliceCoefficient_continuousTrace (a := a) (n := n) (zero_lt_two.trans_le hP)
    (zero_lt_one.trans_le hR) (fun t x => (hRange t x).1) hc hv hγ G Γ
    (fun t l e hl => hG t l e (by omega)) (fun t l e hl => hΓ t l e (by omega)) hG₀ hΓ₀
  obtain ⟨hB,hBtrace,hBM,hBcap⟩ := fixedMaterialMassWeight_bounds (T := T) (a := a) hR n
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hD : 0 ≤ P^d := pow_nonneg hP₀ _
  have hWeightB : |a| * (2:ℝ)^((n+1)^2) ≤ P^d := calc
    _ ≤ (3:ℝ)/2*(2:ℝ)^((b+1)^2) := mul_le_mul ha
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) (by positivity) (by norm_num)
    _ ≤ (2:ℝ)^dB := hWeight.le
    _ ≤ P^dB := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ P^d := pow_le_pow_right₀ hP₁ (le_max_right _ _)
  have hIn (w : List (Fin 3)) (hw : w.length ≤ n) :
      ‖F (w.map axis)‖ ≤ 2*M ∧ ‖Z (w.map axis)‖ ≤ 2*M ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ 2*M := by
    obtain ⟨h₁,h₂,h₃⟩ := hNorm w hw
    have h₂M : M ≤ 2*M := by linarith only [hM]
    exact ⟨h₁.trans h₂M,h₂.trans h₂M,fun i => (h₃ i).1.trans h₂M⟩
  let Dc (s : SpaceTime) := gradient (fun y : Space => c (s.1,y)) s.2
  have hrSlice : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x =
      (((c (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g x,u (t,x)⟫-
        ⟪g x,q (t,x)⟫-((c (t,x))⁻¹)*⟪Dc (t,x),q (t,x)⟫+
        (⟪v (t,x),g x⟫+γ (t,x))*z (t,x)):ℝ) := by
    filter_upwards [hr,ae_timeInterior T] with t ht htI
    filter_upwards [ht] with x hx
    have hD : DifferentiableAt ℝ c (t,x) := (hcJoint.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htI,mem_univ x⟩)).differentiableAt_one
    simpa only [spatialGradient_slice hD,Dc] using hx
  obtain ⟨rJet,hr₀,hrJet,hrNorm⟩ := exists_fixed_weightedMaterialMass_timeJets_of_spatialGradient hT n a R c γ f v u q z Dc r hrSlice
    F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ hA hB hAtrace hBtrace
    (fun j t => memLp_top_of_bound (hA j t).continuous.aestronglyMeasurable (P^dA)
      (Eventually.of_forall (hAcap j [] (by simp only [List.length_nil]; omega) t)))
    hBM hD (by positivity)
    (fun j w hw t x => (hAcap j w (hw.trans_lt hn) t x).trans (pow_le_pow_right₀ hP₁ (le_max_left _ _)))
    (fun j w hw t x => (hBcap j w hw t x).trans hWeightB)
    (fun j w hw => by
      cases j with
      | inl i => exact (hIn w hw).2.2 i
      | inr flag =>
        cases flag
        · exact (hIn w hw).1
        · exact (hIn w hw).2.1)
    (fun i w hw => (norm_add_le _ _).trans ((add_le_add ((hNorm w hw).2.2 i).1
        ((hNorm w hw).2.2 i).2).trans_eq (two_mul M).symm))
  refine ⟨rJet,hr₀,hrJet,?_⟩
  intro w hw
  have hCoeff : (2:ℝ)^w.length*(3:ℝ)^(w.length+1) ≤ (2:ℝ)^b*(3:ℝ)^(b+1) :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) (hw.trans hn.le))
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (hw.trans hn.le))) (by positivity) (by positivity)
  calc
    _ ≤ ‖F (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(P^d*(2*M)) := hrNorm w hw
    _ ≤ M+8*((2:ℝ)^b*(3:ℝ)^(b+1))*(P^d*(2*M)) := add_le_add (hNorm w hw).1
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff (by norm_num)) (by positivity))
    _ = (1+count*P^d)*M := by dsimp only [count]; ring
    _ ≤ ((1+count)*P^d)*M := by
      refine mul_le_mul_of_nonneg_right ?_ hM
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ hP₁) le_rfl
    _ ≤ (P^dN*P^d)*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hCount.le.trans (pow_le_pow_left₀ zero_le_two hP _)) hD) hM
    _ = P^(d+dN)*M := by rw [pow_add,mul_comm (P^d)]

set_option maxHeartbeats 18000000 in
theorem exists_fixed_weightedMaterialMass_timeJets_of_background (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n < b →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c γ f : SpaceTime → ℝ) (v u q : SpaceTime → Space) (z : SpaceTime → ℝ) (r : TimeL2 T L²c),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let g := conjugatingLogGradient a R
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ ∞ c O →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ P^a₀ →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x =
      (((c (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g x,u (t,x)⟫-
        ⟪g x,q (t,x)⟫-((c (t,x))⁻¹)*⟪spatialGradient c (t,x),q (t,x)⟫+
        (⟪v (t,x),g x⟫+γ (t,x))*z (t,x)):ℝ)) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    ∀ {M : ℝ}, 0 ≤ M →
    (∀ w : List (Fin 3), w.length ≤ n → ‖F (w.map axis)‖ ≤ M ∧ ‖Z (w.map axis)‖ ≤ M ∧
      ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M) →
    ∃ rJet : List Space → TimeL2 T L²c, rJet [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n rJet ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖rJet (w.map axis)‖ ≤ P^d*M := by
  obtain ⟨d,h⟩ := exists_fixed_weightedMaterialMass_timeJets_of_sliceBackground b a₀ hb
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha n hn O hO hSlab c γ f v u q z r I τ g hRange hcJoint
  have hSub : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O :=
    fun x hx => hSlab ⟨Ioo_subset_Icc_self hx.1,hx.2⟩
  exact h hT hP hR ha hn c γ f v u q z r hRange ((hcJoint.mono hSub).of_le (by simp))

set_option maxHeartbeats 18000000 in
theorem AcousticDriveSolution.exists_fixedMaterialMass_timeJets_on_originalGraph (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n < b →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ {c f f' : SpaceTime → ℝ} {v u K : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let s := projIcc 0 T hT.le
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let e (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let δ (z : SpaceTime) :=
      weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    let z₀ (z : SpaceTime) := c z*p z
    let b₀ (z : SpaceTime) := c z*e z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫
    let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ ∞ c O →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    (∀ (t : I) i, boundedSobolevCoefficient 1 (fun x : Space => (v (t,x) i:ℂ))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ P^a₀ →
    MemLp e 2 (slabVolume T) → MemLp δ 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) δ →
    ∀ (r B₀ : TimeL2 T L²c) (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B₀ t x = (b₀ (t,x):ℂ)) →
    (∀ᵐ t ∂τ, D (r t) = D (B₀ t)-∑ i, smulLeftCLM ℂ
      (partialCoeff (axis i) (fun x : Space => (v (s t,x) i:ℂ))) (D (Z [] t))) →
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z₀ (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    ∀ {M : ℝ}, 0 ≤ M →
    (∀ w : List (Fin 3), w.length ≤ n → ‖F (w.map axis)‖ ≤ M ∧ ‖Z (w.map axis)‖ ≤ M ∧
      ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M) →
    ∃ rJet : List Space → TimeL2 T L²c, rJet [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n rJet ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖rJet (w.map axis)‖ ≤ P^d*M := by
  obtain ⟨d,hBackground⟩ := exists_fixed_weightedMaterialMass_timeJets_of_background b a₀ hb
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha n hn O hO hSlab c f f' v u K Y I τ s γ p q e δ z₀ b₀ D
    hRange hcJoint hc hv hγ hV G Γ B hG hΓ hG₀ hΓ₀ hLow he hδ hWeak r B₀ F Z Q U hB₀ hr
    hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ M hM hNorm
  have hSub : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O :=
    fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hPos (z : SpaceTime) (hz : z ∈ Ioo 0 T ×ˢ (univ : Set Space)) : c z ≠ 0 := by
    have h := (hRange ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).1
    exact ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le h).ne'
  have hRemainder := Y.materialMassResidual_ae_eq_of_clampedSlices (a := a) (R := R) (f := f) (u := u)
    (hcJoint.mono hSub) hPos
    (fun t ht => (hv ⟨t,Ioo_subset_Icc_self ht⟩).differentiable (by simp))
    (Z []) B₀ r hV hZ₀ hB₀ hr he hδ hWeak
  exact hBackground hT hP hR ha hn hO hSlab c γ f v u q z₀ r hRange hcJoint hc hv hγ
    G Γ B hG hΓ hG₀ hΓ₀ hLow hRemainder F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ hM hNorm

set_option maxHeartbeats 18000000 in
theorem AcousticDriveSolution.exists_fixedMaterialMass_timeJets_on_finiteGraph (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n < b →
    ∀ {c f f' : SpaceTime → ℝ} {v u K : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let e (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let δ (z : SpaceTime) :=
      weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    let z₀ (z : SpaceTime) := c z*p z
    let b₀ (z : SpaceTime) := c z*e z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ P^a₀ →
    MemLp e 2 (slabVolume T) → MemLp δ 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) δ →
    ∀ (r B₀ : TimeL2 T L²c) (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B₀ t x = (b₀ (t,x):ℂ)) →
    ∀ (hV : ∀ (t : ℝ) (i : Fin 3),
      MemLp (partialCoeff (axis i) (fun x : Space => (v (projIcc 0 T hT.le t,x) i:ℂ))) ⊤ (volume : Measure Space)),
    (∀ᵐ t ∂τ, r t = B₀ t-∑ i, scalarCoefficientL2 (hV t i) (Z [] t)) →
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z₀ (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    ∀ {M : ℝ}, 0 ≤ M →
    (∀ w : List (Fin 3), w.length ≤ n → ‖F (w.map axis)‖ ≤ M ∧ ‖Z (w.map axis)‖ ≤ M ∧
      ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M) →
    ∃ rJet : List Space → TimeL2 T L²c, rJet [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n rJet ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖rJet (w.map axis)‖ ≤ P^d*M := by
  obtain ⟨d,hBackground⟩ := exists_fixed_weightedMaterialMass_timeJets_of_sliceBackground b a₀ hb
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha n hn c f f' v u K Y I τ γ p q e δ z₀ b₀
    hRange hcJoint hc hv hγ G Γ B hG hΓ hG₀ hΓ₀ hLow he hδ hWeak r B₀ F Z Q U hB₀ hV hr
    hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ M hM hNorm
  have hPos (z : SpaceTime) (hz : z ∈ Ioo 0 T ×ˢ (univ : Set Space)) : c z ≠ 0 := by
    have h := (hRange ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).1
    exact ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le h).ne'
  have hRemainder := Y.finiteMaterialMassResidual_on_slab_ae_eq_of_clampedSlices (a := a) (R := R) (f := f) (u := u)
    hcJoint hPos
    (fun t ht => (hv ⟨t,Ioo_subset_Icc_self ht⟩).differentiable (by simp))
    (Z []) B₀ r hV hZ₀ hB₀ hr he hδ hWeak
  exact hBackground hT hP hR ha hn c γ f v u q z₀ r hRange hcJoint hc hv hγ
    G Γ B hG hΓ hG₀ hΓ₀ hLow hRemainder F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ hM hNorm

end ChaplyginBlowup.Acoustic
