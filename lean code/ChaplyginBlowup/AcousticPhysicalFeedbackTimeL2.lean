import ChaplyginBlowup.AcousticFeedbackTimeL2Budget
import ChaplyginBlowup.AcousticPhysicalFeedbackTame

/-! Use the actual acoustic feedback operators in the spacetime
commutator bound. The top coefficient norm multiplies the fixed
low-order field norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 15000000 in
theorem exists_physicalAcousticFeedback_timeL2_coefficient_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R P : ℝ}, 0 < R → 2 ≤ P → ∀ {b m : ℕ}, 0 < b → b ≤ m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (N : ℕ → ℝ), (∀ j, 0 < N j) →
    (∀ᵐ t ∂timeMeasure T,
      let V (x : Space) := v (t,x)
      let c₀ (x : Space) := c (t,x)
      let G (x : Space) := γ (t,x)
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ c₀ ∧ ContDiff ℝ ∞ G ∧
      (∀ x, c₀ x ∈ Icc P⁻¹ P) ∧
      ∀ j, j = b ∨ j = m →
        (∀ k ≤ j+1, MemLp (iteratedFDeriv ℝ k V) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k V) 2 volume ≤ N j) ∧
        (∀ k ≤ j, MemLp (iteratedFDeriv ℝ k (fun x => c₀ x-1)) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k (fun x => c₀ x-1)) 2 volume ≤ N j) ∧
        ∀ k ≤ j, MemLp (iteratedFDeriv ℝ k G) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k G) 2 volume ≤ N j) →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre),
    (∀ᵐ t ∂timeMeasure T,
      (Q t = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
      (Q t = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
      (Q t = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    (∀ t, ContDiff ℝ ∞ (Q t)) →
    let D (j : ℕ) := C*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*N j
    ∀ᵐ t ∂timeMeasure T,
      let d (l : List Space) := orderedDerivative l
        (fun x => hilbertOperatorEntries B (Q t x-M (conjugatingLogGradient a R x)))
      (∀ l : List Space, l.length ≤ m → MemLp (d l) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ D b) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ D m := by
  obtain ⟨C,hC,hCoefficients⟩ := exists_physicalAcousticFeedback_spatialCoefficientNorm B
  refine ⟨C,hC,?_⟩
  intro T a R P hR hP b m hb hbm c γ v N hN hBackground M Q hQForm hQ D
  filter_upwards [hBackground,hQForm] with t hBackgroundₜ hFormₜ
  rcases hBackgroundₜ with ⟨hV,hc,hγ,hRange,hCoeff⟩
  let d (l : List Space) := orderedDerivative l
    (fun x => hilbertOperatorEntries B (Q t x-M (conjugatingLogGradient a R x)))
  have hWord (j : ℕ) (hj : j = b ∨ j = m) (hp : 0 < j)
      (J : List (Fin 3)) (hJ : J.length ≤ j) :
      MemLp (d (J.map axis)) 2 (volume : Measure Space) ∧
        lpNorm (d (J.map axis)) 2 volume ≤ D j := by
    obtain ⟨hV₂,hc₂,hγ₂⟩ := hCoeff j hj
    exact hCoefficients (a := a) hR hP (hN j) t c γ v j hp hV hc hγ hRange
      hV₂ hc₂ hγ₂ (Q t) M hFormₜ J hJ
  have hSmooth : ContDiff ℝ ∞ (fun x =>
      hilbertOperatorEntries B (Q t x-M (conjugatingLogGradient a R x))) :=
    (hilbertOperatorEntries B).contDiff.comp
      ((hQ t).sub (M.contDiff.comp (conjugatingLogGradient_contDiff a hR)))
  exact ⟨orderedDerivative_memLp_of_spatial_coordinates hSmooth
      (fun J hJ => (hWord m (.inr rfl) (hb.trans_le hbm) J hJ).1),
    fun J hJ => (hWord b (.inl rfl) hb J hJ).2,
    fun J hJ => (hWord m (.inr rfl) (hb.trans_le hbm) J hJ).2⟩

set_option maxHeartbeats 16000000 in
theorem exists_tame_physicalAcousticFeedback_timeL2Comm_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ {T a R P : ℝ}, 0 < R → 2 ≤ P →
    ∀ {n b : ℕ}, 4 ≤ b → ∀ I : List (Fin 3),
    let m := I.length
    b < m → m ≤ n →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
      (N : ℕ → ℝ), (∀ j, 0 < N j) →
    (∀ᵐ t ∂timeMeasure T,
      let V (x : Space) := v (t,x)
      let c₀ (x : Space) := c (t,x)
      let G (x : Space) := γ (t,x)
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ c₀ ∧ ContDiff ℝ ∞ G ∧
      (∀ x, c₀ x ∈ Icc P⁻¹ P) ∧
      ∀ j, j = b ∨ j = m →
        (∀ k ≤ j+1, MemLp (iteratedFDeriv ℝ k V) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k V) 2 volume ≤ N j) ∧
        (∀ k ≤ j, MemLp (iteratedFDeriv ℝ k (fun x => c₀ x-1)) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k (fun x => c₀ x-1)) 2 volume ≤ N j) ∧
        ∀ k ≤ j, MemLp (iteratedFDeriv ℝ k G) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k G) 2 volume ≤ N j) →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre),
    (∀ᵐ t ∂timeMeasure T,
      (Q t = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
      (Q t = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
      (Q t = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (s : List Space → ℝ) (hs : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ s l)
      (U : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo n U →
    let D (j : ℕ) := C₀*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*N j
    let E := ‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
    ∃ g : TimeL2 T ℝ,
      (∀ᵐ t ∂timeMeasure T,
        ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ t) s (hs t))
          (fun j => U j t) (I.map axis)‖ ≤ ‖g t‖) ∧
      ‖g‖ ≤ ((2:ℝ)^m*C₁*‖hilbertMatrixAction B‖*D m)*‖timeSpatialWordControl U b‖+
        ((2:ℝ)^m*(C₁*‖hilbertMatrixAction B‖*D b+E))*‖timeSpatialWordControl U (m-1)‖ := by
  obtain ⟨C₀,hC₀,hCoefficients⟩ := exists_physicalAcousticFeedback_timeL2_coefficient_bounds B
  obtain ⟨C₁,hC₁,hTime⟩ := exists_tame_acousticFeedback_timeL2Comm_budget B
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T a R P hR hP n b hb I m hbm hmn c γ v N hN hBackground M Q hQForm hQ s hs U hU D E
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hD (j : ℕ) : 0 < D j := by
    have hPositive := hN j
    dsimp only [D,acousticFeedbackDerivativeFactor]
    positivity
  exact hTime (a := a) hR hb I hbm hmn M Q hQ s hs U hU (B₀ := D b) (B₁ := D m)
    (hD b) (hD m).le
    (hCoefficients (a := a) hR hP (by omega) hbm.le c γ v N hN hBackground M Q hQForm hQ)

end ChaplyginBlowup.Acoustic
