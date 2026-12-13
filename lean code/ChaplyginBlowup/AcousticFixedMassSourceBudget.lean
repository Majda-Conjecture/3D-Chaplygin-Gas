import ChaplyginBlowup.AcousticFiniteMassSource
import ChaplyginBlowup.AcousticScalarRemainderTimeReadout
import ChaplyginBlowup.AcousticFixedFeedbackTimeBudget
import ChaplyginBlowup.AcousticPressureFixedFeedbackCap
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Read the actual scalar source at a fixed step from the original
drive, with only the predecessor in the feedback remainder budget. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 20000000 in
/-- The same residual and spatial-weight feedbacks as in the original
scalar equation, with a fixed-order polynomial coefficient budget. -/
theorem exists_originalWeightedMassSource_with_fixed_timeBudget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n < b →
    ∀ {c f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' J),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let m := n+1
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let F (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let S := weightedScalarBase a R c f u
    let H (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => B l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    ∀ (U : List Space → Trace T EnergySpace) (V : List Space → Variables ℝ),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) → U [] = Y.energyTrace →
    (∀ l (t : I), (fun x => (V l).kineticPair (t,x)) =ᵐ[volume] U l t) →
    ∀ (D : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m D →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (D [] t x).fst = c (t,x)^2*S (t,x)) →
    MemLp F 2 (slabVolume T) → MemLp H 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) Y.state.p (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) H →
    let W (l : List Space) := traceToLp hT.le (U l)
    let L (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    ∃ (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ))
      (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (M l t z : Space → ℝ) =ᵐ[volume] fun x => orderedDerivative l (L t) x (z x)) ∧
      HasTimeL2SpatialWeakDerivativesTo m X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < m → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l : List Space, l.length ≤ m → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        X l t = orderedJetProduct (fun j => M j s) (fun j => (acousticScalarL2.compLpL 2 τ (D j)) t) l) ∧
      ∀ w : List (Fin 3), w.length = m →
        let l := w.map axis
        ∃ (S : ℝ → HilbertSpatialL2 ℝ) (g : TimeL2 T ℝ),
          (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
            weightedScalarOperator a R c γ v (t,x) ((V l).p (t,x),(V l).q (t,x))+S t x) ∧
          (∀ᵐ t ∂τ, ‖S t‖ ≤ ‖g t‖) ∧
          ‖g‖ = (2:ℝ)^m*P^d*‖timeSpatialWordControl W n‖ := by
  obtain ⟨d,hCap⟩ := exists_physicalAcousticFeedback_fixed_polynomial_cap basis b a₀
  refine ⟨d,?_⟩
  intro T a R P hT hR hP ha n hn c f f' v u J Y I τ m γ F S H hRange hc hv hγ
    B Γ E hB hΓ hB₀ hΓ₀ hLow U V hU hU₀ hRep D hD hD₀ hF hH hEq W L
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hMin : 0 < P⁻¹ := inv_pos.mpr (zero_lt_two.trans_le hP)
  have hLo (t : I) (x : Space) : P⁻¹ ≤ c (t,x) := (hRange t x).1
  have hB' (t : I) : HasSpatialWeakDerivativesTo (m+2) (fun l => B l t) :=
    fun l e hl => hB t l e (by dsimp only [m] at hl; omega)
  have hΓ' (t : I) : HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t) :=
    fun l e hl => hΓ t l e (by dsimp only [m] at hl; omega)
  obtain ⟨M,N,X,G,hM,hN,hX,hG₀,hGL,hGd,hXS,hGS⟩ :=
    Y.exists_fixed_weightedMassSource_spatialJets (a := a) (R := R) (f := f) (u := u)
      basis (zero_lt_one.trans_le hR) hMin hc hv hLo B hB' hB₀ U hU hU₀ D hD hγ Γ hΓ' hΓ₀ hD₀ hF hH hEq
  obtain ⟨_,_,hQ₀,hQ₀j⟩ := weightedScalar_coefficients_of_finite_background (a := a)
    (zero_lt_one.trans_le hR) hMin m hc hv hLo B hB' hB₀
  let Q (s : I) (x : Space) := weightedKineticScalarFeedback a R c γ v (s,x)
  let A (s : I) (x : Space) := scalarGammaFeedbackMap (γ (s,x))
  have hQ (s : I) : ContDiff ℝ ∞ (Q s) := weightedKineticScalarFeedback_contDiff_slice (hQ₀ s) (hγ s)
  have hA (s : I) : ContDiff ℝ ∞ (A s) := scalarGammaFeedbackMap.contDiff.comp (hγ s)
  have hAj : HasContinuousBoundedSpatialDerivativesTo m A :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ _ hγ hΓ' hΓ₀).map
      scalarGammaFeedbackMap hγ
  have hQj : HasContinuousBoundedSpatialDerivativesTo m Q := by
    rw [show Q = fun (s : I) x => weightedKineticScalarFeedback a R c 0 v (s,x)+A s x from
      funext fun s => funext fun x => weightedKineticScalarFeedback_eq_weight_add_gamma a R c γ v (s,x)]
    exact hQ₀j.add hAj hQ₀ hA
  have hCoeff := hCap (a := a) hR hP ha c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLow
    staticScalarFeedbackMap Q hQ (fun _ => Or.inr (Or.inl ⟨rfl,rfl⟩))
  refine ⟨M,X,G,hM,hX,hG₀,hGL,hGd,hXS,?_⟩
  intro w hw l
  obtain ⟨hL,g,hg,hNorm⟩ := exists_acousticFeedbackCommutator_fixed_timeControl hT.le (n := n)
    w hw.le Q hQ hQj (pow_nonneg hP₀ d)
    (fun s j _ hj x => hCoeff s j (hj.trans (Nat.succ_le_of_lt hn)) x) U
  obtain ⟨S,hS,hSrc⟩ := exists_scalarRemainder_timeReadout_of_finiteSource (a := a) (R := R) (γ := γ)
    hT.le U V w N X G g hQ₀ hγ (fun j hj => hN j (hj.trans hw.le)) (hRep l) (hGS w hw.le) hL hg
  exact ⟨S,g,hSrc,hS,by simpa only [hw] using hNorm⟩

end ChaplyginBlowup.Acoustic
