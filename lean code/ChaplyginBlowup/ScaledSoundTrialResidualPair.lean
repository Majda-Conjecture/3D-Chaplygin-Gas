import ChaplyginBlowup.UnweightedTrialSoundTimeLayers
import ChaplyginBlowup.ManuscriptNewtonTrialResidualPairBudget
import ChaplyginBlowup.ManuscriptNewtonResidualSpatialSmoothness

/-! Read the two residual traces of the physical trial from its
weighted graph layers at the two fixed manuscript orders. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem exists_scaledSoundTrialResidualPair_of_timeLayers
    (n b d : ℕ) (hn : 3 ≤ n) (hb : n+8 ≤ b) :
    let D := d+n+9
    let k := (8+2*D)*(n+4)^2+D
    let A (q : ℕ) := (2:ℝ)^(2*(q+2))*(2:ℝ)^(4*(q+3)^3)/Sobolev.angularFourierFactor
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq a R P : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 2 ≤ P → freq ≤ P → max (A (n+4)) (A (n+2)) ≤ P →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
      ContDiff ℝ 1 c → ContDiff ℝ 1 v →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace)
        (hU : ∀ i m t, HasSpatialWeakDerivativesTo m (fun l => U i l t))
        (hUt : ∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t),
      (∀ (t : Icc (0:ℝ) T), (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      ‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖ ≤ P^d →
      ∃ (V : Fin 3 → List Space → Trace T EnergySpace)
        (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ i m t, HasSpatialWeakDerivativesTo m (fun l => V i l t)) ∧
        (∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (V i.castSucc l)) (V i.succ l t) (Icc 0 T) t) ∧
        (∀ t, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) ∧
        (∀ t, (V 1 [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun l => E l t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume]
          fun x => relativeMassResidual (fun q => (c q)⁻¹) v (t,x)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun q => (c q)⁻¹) v) (t,x))) ∧
        ‖spatialSobolevTraceSize (V 0) (n+6)‖ ≤ P^D ∧
        ‖residualPairSobolevTraceSize (n+3) Γ E‖ ≤ C*P^k := by
  intro D k A
  let data := exists_manuscriptNewtonTrialResidualPairBudget n D hn
  let C := data.choose
  obtain ⟨hC,hData⟩ := data.choose_spec
  refine ⟨C,hC,?_⟩
  intro T freq a R P hT hf ha hUpper hR hP hFreq hA c v hc hv hcS hvS hRange U hU hUt hRep hGraph
  obtain ⟨V,hV,hVt,hV₀,hV₁,hLoss⟩ :=
    exists_unweightedTrialSoundTimeLayers_of_weightedState hT ha hUpper hR c v hc hv U hU hUt hRep
  let W := scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hLayer (q : ℕ) (hq : q ≤ n+4) (hAq : A q ≤ P) (i : Fin 3) :
      ‖spatialSobolevTraceSize (V i) (q+2)‖ ≤ P^D := by
    have hNum : q+4 ≤ b := by omega
    have hs : ‖spatialSobolevTraceSize (V i) (q+2)‖ ≤ A q*(freq^(q+4)*‖W‖) :=
      norm_unweightedTrialSoundTimeLayer_le_of_scaledGraph hT hf hNum U V hU hUt hLoss i
    have hFreqPow : freq^(q+4) ≤ P^(n+8) :=
      (pow_le_pow_left₀ (zero_le_one.trans hf) hFreq _).trans
        (pow_le_pow_right₀ hP₁ (by omega))
    calc
      _ ≤ A q*(freq^(q+4)*‖W‖) := hs
      _ ≤ P*(P^(n+8)*P^d) :=
        mul_le_mul hAq (mul_le_mul hFreqPow hGraph (norm_nonneg _) (pow_nonneg hP₀ _))
          (by positivity) hP₀
      _ = P^D := by
        dsimp only [D]
        rw [show d+n+9 = 1+((n+8)+d) by omega,pow_add P 1 ((n+8)+d),
          pow_one,pow_add P (n+8) d]
  have hLow0 : ‖spatialSobolevTraceSize (V 0) (n+6)‖ ≤ P^D :=
    hLayer (n+4) le_rfl ((le_max_left _ _).trans hA) 0
  have hLow1 : ‖spatialSobolevTraceSize (V 1) (n+4)‖ ≤ P^D :=
    hLayer (n+2) (by omega) ((le_max_right _ _).trans hA) 1
  have hRes := soundMomentumResidual_spatialSmooth_of_timeTrace c v hc hv hcS hvS (V 1) (hV 1) hV₁
  have hSpatial (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hDiff (t : Icc (0:ℝ) T) (x : Space) : DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x) :=
    ⟨hc.differentiable (by simp) _,hv.differentiable (by simp) _⟩
  obtain ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,hPair⟩ :=
    @hData T P hT hP c v (V 0) (V 1) hDiff hcS hSpatial hRes hRange
      (hV 0) (hV 1) hV₀ hV₁ (hVt 0) hLow0 hLow1
  exact ⟨V,Γ,E,hV,hVt,hV₀,hV₁,hΓ,hE,hΓ₀,hE₀,hLow0,hPair⟩

end ChaplyginBlowup.Acoustic
