import ChaplyginBlowup.ScaledSoundTrialAffineTimeLayers
import ChaplyginBlowup.ScaledSoundTrialResidualPair
import ChaplyginBlowup.ClosedSoundBackgroundFromNewtonLayers

/-! The actual affine trial graph produces the residual traces and
the closed velocity path used by the relative particle equations. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 20000000 in
theorem exists_scaledSoundTrialResidualPair_of_lifts
    (n b d : ℕ) (hn : 3 ≤ n) (hb : n+8 ≤ b) :
    let D := d+n+9
    let k := (8+2*D)*(n+4)^2+D
    let A (q : ℕ) := (2:ℝ)^(2*(q+2))*(2:ℝ)^(4*(q+3)^3)/Sobolev.angularFourierFactor
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq a R P : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 2 ≤ P → freq ≤ P → max (A (n+4)) (A (n+2)) ≤ P →
      let p := zero_lt_one.trans_le hf
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base z : ScaledSoundCorrectionSpace hT.le p b),
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = base) →
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = z) →
      ‖base+z‖ ≤ P^d →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiff ℝ 1 c → ContDiff ℝ 1 v →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      (∀ (t : Icc (0:ℝ) T), (Z (base+z) t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      ∃ (V : Fin 3 → List Space → Trace T EnergySpace)
        (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ i m t, HasSpatialWeakDerivativesTo m (fun l => V i l t)) ∧
        (∀ t, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun l => E l t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume]
          fun x => relativeMassResidual (fun q => (c q)⁻¹) v (t,x)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun q => (c q)⁻¹) v) (t,x))) ∧
        ‖spatialSobolevTraceSize (V 0) (n+6)‖ ≤ P^D ∧
        ‖residualPairSobolevTraceSize (n+3) Γ E‖ ≤ C*P^k ∧
        Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) := by
  intro D k A
  let data := exists_scaledSoundTrialResidualPair_of_timeLayers n b d hn hb
  let C := data.choose
  obtain ⟨hC,hData⟩ := data.choose_spec
  refine ⟨C,hC,?_⟩
  intro T freq a R P hT hf ha ha' hR hP hFreq hAP p Z base z hBase hCorr hNorm c v hc hv hcS hvS hSound hRep
  obtain ⟨U,hU,hUt,hU₀,hGraph⟩ :=
    @exists_scaledSoundTrial_timeLayers_of_lifts T freq hT p b base z hBase hCorr
  have hURep (t : Icc (0:ℝ) T) : (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    rw [hU₀]
    exact hRep t
  have hBound : ‖scaledSoundCorrectionOfTimeLayers hT.le p b U hU hUt‖ ≤ P^d := by
    rw [hGraph]
    exact hNorm
  obtain ⟨V,Γ,E,hV,hVt,hV₀,_,hΓ,hE,hΓ₀,hE₀,hVL,hRE⟩ :=
    @hData T freq a R P hT hf ha ha' hR hP hFreq hAP c v hc hv hcS hvS hSound U hU hUt hURep hBound
  have hPaths := @exists_closedBackgroundSobolevPaths_of_soundTimeLayers T hT v c V hV hVt hV₀
  exact ⟨V,Γ,E,hV,hV₀,hΓ,hE,hΓ₀,hE₀,hVL,hRE,hPaths⟩

end ChaplyginBlowup.Acoustic
