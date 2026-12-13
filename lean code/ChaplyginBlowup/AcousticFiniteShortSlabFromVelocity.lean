import ChaplyginBlowup.AcousticFixedPhysicalExogenous
import ChaplyginBlowup.AcousticFiniteFeedbackFixedPoint
import ChaplyginBlowup.AcousticFinitePhysicalExogenous
import ChaplyginBlowup.TimeL2OnSubinterval

/-! The local physical Cauchy problem with the prescribed weighted force
and the same recovered velocity on every translated subinterval. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 16000000 in
/-- Form the actual raw source once on `[0,T]`. Each short response takes
its restriction and projects it with the same mass projection as the
feedback on that short interval. The prescribed initial jet is attained
at the closed left endpoint. -/
private theorem exists_acousticFinite_shortSlabSolution_of_recoveredVelocity_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 0 < m) {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)))
    (hMode : 5 ≤ m ∨ (0 < T ∧ (∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t)))) :
    ∃ (δ : ℝ) (S : SymmetricSlabCoefficients T AcousticFibre)
      (E : List Space → TimeL2 T EnergySpace), 0 < δ ∧
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (z : EnergySpace), (S.lower t z : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun x => v (t,x)) y) (gradient (fun x => c (t,x)) y)
          (velocityJacobian v (t,y)) (z y)) ∧
      HasTimeL2SpatialWeakDerivativesTo m E ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      ∀ (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T), d < δ →
        let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
        ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
          (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2)
          (Eₛ : List Space → TimeL2 d EnergySpace),
          IsTimeMassGradientProjection ρ hρ Q ∧ HasTimeL2SpatialWeakDerivativesTo m Eₛ ∧
          (∀ l, (Eₛ l : ℝ → EnergySpace) =ᵐ[timeMeasure d] fun s => E l (b+s)) ∧
          ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
          ∃ (Y : FiniteAcousticTraceSpace d m) (F₀ F₁ : List Space → TimeL2 d EnergySpace),
            HasTimeL2SpatialWeakDerivativesTo m F₀ ∧ F₀ [] = acousticProjectedSource Q (Eₛ []) ∧
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F₁ ∧
            (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
            (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ (x []) ((F₀+F₁) [])
              (traceToLp hd.le (Y.spatialJet [])) := by
  have hC (t : Icc (0:ℝ) T) (x : Space) : c (t,x) ≠ 0 := (hMin.trans_le (hLower t x)).ne'
  obtain ⟨E,hE,hE₀⟩ := hMode.elim
    (fun h => exists_weightedAcousticExogenous_mixedSpatialJets basis hT hR h
      hc hC hv hγ G Γ hG hΓ hG₀ hΓ₀ U hU hU₀ J hJ hJ₀)
    (fun h => exists_weightedAcousticExogenous_fixedSpatialJets h.1 hR m
      hc hC hv hγ G Γ h.2.1 h.2.2 hG₀ hΓ₀ U hU hU₀ J hJ hJ₀)
  obtain ⟨δ,S,hδ,hPrincipal,hLowerRep,hShort⟩ := hMode.elim
    (fun h => exists_acousticFinite_shortSlabSolution_onSubintervals basis (a := a)
      hT hR hMin hMax h hContinuous hc hLower hUpper hv G hG hG₀)
    (fun h => exists_acousticFinite_fixedShortSlabSolution_onSubintervals basis (a := a)
      hT hR hMin hMax hm hContinuous hc hLower hUpper hv G h.2.1 hG₀)
  refine ⟨δ,S,E,hδ,hPrincipal,hLowerRep,hE,hE₀,?_⟩
  intro b d hb hd hbd hdδ ρ
  obtain ⟨hρ,Q,hQ,hSolve⟩ := hShort b d hb hd hbd hdδ
  obtain ⟨Eₛ,hEₛ,hShift⟩ := exists_timeL2_spatialJets_onSubinterval (d := d) hb hbd E hE
  exact ⟨hρ,Q,Eₛ,hQ,hEₛ,hShift,fun x hx => hSolve x hx Eₛ hEₛ⟩

set_option maxHeartbeats 16000000 in
/-- Form the actual raw source once on `[0,T]`. Each short response takes
its restriction and projects it with the same mass projection as the
feedback on that short interval. The prescribed initial jet is attained
at the closed left endpoint. -/
theorem exists_acousticFinite_shortSlabSolution_of_recoveredVelocity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 5 ≤ m) {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ (δ : ℝ) (S : SymmetricSlabCoefficients T AcousticFibre)
      (E : List Space → TimeL2 T EnergySpace), 0 < δ ∧
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (z : EnergySpace), (S.lower t z : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun x => v (t,x)) y) (gradient (fun x => c (t,x)) y)
          (velocityJacobian v (t,y)) (z y)) ∧
      HasTimeL2SpatialWeakDerivativesTo m E ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      ∀ (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T), d < δ →
        let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
        ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
          (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2)
          (Eₛ : List Space → TimeL2 d EnergySpace),
          IsTimeMassGradientProjection ρ hρ Q ∧ HasTimeL2SpatialWeakDerivativesTo m Eₛ ∧
          (∀ l, (Eₛ l : ℝ → EnergySpace) =ᵐ[timeMeasure d] fun s => E l (b+s)) ∧
          ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
          ∃ (Y : FiniteAcousticTraceSpace d m) (F₀ F₁ : List Space → TimeL2 d EnergySpace),
            HasTimeL2SpatialWeakDerivativesTo m F₀ ∧ F₀ [] = acousticProjectedSource Q (Eₛ []) ∧
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F₁ ∧
            (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
            (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ (x []) ((F₀+F₁) [])
              (traceToLp hd.le (Y.spatialJet [])) := by
  exact exists_acousticFinite_shortSlabSolution_of_recoveredVelocity_aux basis hT hR hMin hMax (by omega) hContinuous
    hc hLower hUpper hv hγ G Γ hG hΓ hG₀ hΓ₀ U hU hU₀ J hJ hJ₀ (Or.inl hm)

set_option maxHeartbeats 16000000 in
/-- Form the actual raw source once on `[0,T]`. Each short response takes
its restriction and projects it with the same mass projection as the
feedback on that short interval. The prescribed initial jet is attained
at the closed left endpoint. -/
theorem exists_acousticFinite_fixedShortSlabSolution_of_recoveredVelocity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 0 < m) {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ (δ : ℝ) (S : SymmetricSlabCoefficients T AcousticFibre)
      (E : List Space → TimeL2 T EnergySpace), 0 < δ ∧
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (z : EnergySpace), (S.lower t z : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun x => v (t,x)) y) (gradient (fun x => c (t,x)) y)
          (velocityJacobian v (t,y)) (z y)) ∧
      HasTimeL2SpatialWeakDerivativesTo m E ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      ∀ (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T), d < δ →
        let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
        ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
          (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2)
          (Eₛ : List Space → TimeL2 d EnergySpace),
          IsTimeMassGradientProjection ρ hρ Q ∧ HasTimeL2SpatialWeakDerivativesTo m Eₛ ∧
          (∀ l, (Eₛ l : ℝ → EnergySpace) =ᵐ[timeMeasure d] fun s => E l (b+s)) ∧
          ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
          ∃ (Y : FiniteAcousticTraceSpace d m) (F₀ F₁ : List Space → TimeL2 d EnergySpace),
            HasTimeL2SpatialWeakDerivativesTo m F₀ ∧ F₀ [] = acousticProjectedSource Q (Eₛ []) ∧
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F₁ ∧
            (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
            (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ (x []) ((F₀+F₁) [])
              (traceToLp hd.le (Y.spatialJet [])) := by
  exact exists_acousticFinite_shortSlabSolution_of_recoveredVelocity_aux basis hT.le hR hMin hMax hm hContinuous
    hc hLower hUpper hv hγ G Γ (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) (fun t l e hl => hΓ t l e (hl.trans_le (Nat.le_succ _)))
    hG₀ hΓ₀ U hU hU₀ J hJ hJ₀ (Or.inr ⟨hT,hG,hΓ⟩)

end ChaplyginBlowup.Acoustic
