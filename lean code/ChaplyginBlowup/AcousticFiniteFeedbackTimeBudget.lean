import ChaplyginBlowup.AcousticFeedbackCommutatorTime
import ChaplyginBlowup.AcousticFiniteFeedbackCoefficientData

/-! Use the two actual background Sobolev levels in the time norm of
each physical feedback commutator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 24000000 in
/-- The finite time bound applies to the original scalar and pressure
feedbacks and to the recovered-velocity coefficient. It uses the same
two background orders and the preceding derivatives of the given trace. -/
theorem exists_physicalFeedbackCommutator_timeControl_of_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ {T a R P : ℝ}, 0 < R → 2 ≤ P →
    ∀ (w : List (Fin 3)) (b : ℕ), let m := w.length
    4 ≤ b → b < m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t)) →
    (∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : I → Space → AcousticFibre →L[ℝ] AcousticFibre),
    (∀ t, ContDiff ℝ ∞ (Q t)) →
    (∀ t,
      (Q t = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
      (Q t = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
      (Q t = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    ∀ (U : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m-1) (fun l => U l t)) →
    ∀ hT : 0 ≤ T,
    let V (l : List Space) := traceToLp hT (U l)
    let A (j : ℕ) := C₀*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*
      ((3:ℝ)^(j+1)*weightedInverseBackgroundSobolevNorm j B Γ E)
    let D := ‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
    (∀ s : I, MemLp (acousticFeedbackCommutatorWord (Q s) (fun l => U l s) w) 2
      (volume : Measure Space)) ∧
    ∃ g : TimeL2 T ℝ,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        lpNorm (acousticFeedbackCommutatorWord (Q s) (fun l => U l s) w) 2 volume ≤ ‖g t‖) ∧
      ‖g‖ ≤ (2:ℝ)^m*C₁*A m*‖timeSpatialWordControl V b‖+
        (2:ℝ)^m*(C₁*A b+D)*‖timeSpatialWordControl V (m-1)‖ := by
  obtain ⟨C₀,hC₀,hCoef⟩ := exists_physicalFeedbackCoefficientWords_of_finite_background basis
  obtain ⟨C₁,hC₁,hTime⟩ := exists_tame_acousticFeedbackCommutator_timeControl basis
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T a R P hR hP w b m hb hbm c γ v I hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ M Q hQ hForm U hU hT V A D
  have hWords := hCoef (a := a) hR hP m c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ M Q hQ hForm
  have hLow := hWords b (by omega) hbm.le
  have hHigh := hWords m (by omega) le_rfl
  let L := conjugatingLogGradient a R
  let Q₀ := M ∘ L
  have hL : ContDiff ℝ ∞ L := conjugatingLogGradient_contDiff a hR
  have hQ₀ : ContDiff ℝ ∞ Q₀ := M.contDiff.comp hL
  obtain ⟨K,hK,hUnit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hFixed (l : List (Fin 3)) (_ : l ≠ []) (hl : l.length ≤ m) (x : Space) :
      ‖orderedDerivative (l.map axis) Q₀ x‖ ≤ D := by
    have hDir : ∀ d ∈ l.map axis, ‖d‖ ≤ 1 := by
      intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      simp [axis,PiLp.norm_single]
    rw [show orderedDerivative (l.map axis) Q₀ x =
      M (orderedDerivative (l.map axis) L x) from
      orderedDerivative_map isOpen_univ _ M hL.contDiffOn (mem_univ x)]
    apply (M.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg M)
    exact (hK _ x).trans (by
      rw [hUnit _ hDir,List.length_map]
      exact conjugatingLogGradient_coordinate_growth_le a hR hl)
  have hCoeff (t : I) :
      let F (l : List Space) := orderedDerivative l
        (fun x => hilbertOperatorEntries basis (Q t x-Q₀ x))
      (∀ l, l.length ≤ m → MemLp (F l) 2 (volume : Measure Space)) ∧
      (∀ l : List (Fin 3), l.length ≤ b → lpNorm (F (l.map axis)) 2 volume ≤ A b) ∧
      ∀ l : List (Fin 3), l.length ≤ m → lpNorm (F (l.map axis)) 2 volume ≤ A m := by
    exact ⟨(hHigh.2 t).1,(hLow.2 t).2,(hHigh.2 t).2⟩
  exact hTime hT w b hb hbm Q Q₀ hQ hQ₀ U hU hLow.1 hHigh.1.le
    (by dsimp only [D]; positivity) hCoeff hFixed

end ChaplyginBlowup.Acoustic
