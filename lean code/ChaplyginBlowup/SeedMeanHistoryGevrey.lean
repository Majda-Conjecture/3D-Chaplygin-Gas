import ChaplyginBlowup.SeedSoundMeanActualGevrey
import ChaplyginBlowup.SeedPreparedMeanUniqueness

/-! Transfer the prepared Gevrey energy bounds to the mean selected by the
actual finite history, with the same forcing and the same endpoint jets. -/
noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 21000000 in
theorem seedSoundMean_existing_Gevrey_polynomial (b : ℕ) {τ r M A : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ {R g d : ℝ}, 0 < R → 0 ≤ g → 0 ≤ d →
      ∃ Q C₀ C₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
        Q ≤ P*(1+R) ∧ C₀ ≤ P*g ∧ C₁ ≤ P*(g+d)*(1+R) ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ*T ≤ τ →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let E := soundFibreEquiv
        ∀ (w : SpaceTime → SoundState), ContDiffOn ℝ ∞ w S →
        ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
          (∀ (t : I) x, E (w (t,x)) = soundRest+Z [] t x) →
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          ∀ {K : Set Space}, IsCompact K → ∀ (F : SpaceTime → SoundState),
          ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
          (∀ t : I, SpatialGevreyL2 (fun x => E (F (t,x))) (g*μ^2) R ∧
            SpatialGevreyL2 (fun x => soundSlabTimeJet S (E ∘ F) 1 (t,x)) (d*μ^3) R) →
          ∀ L : SpaceTime → SoundState, ContDiffOn ℝ ∞ L S → (∀ x, L (0,x) = 0) →
            EqOn (soundJetLinearizationWithin S w L) F S →
            ∀ t : I, SpatialGevreyL2 (fun x => E (L (t,x))) (C₀*μ) Q ∧
              SpatialGevreyL2 (fun x => fderivWithin ℝ (E ∘ L) S (t,x) (1,0)) (C₁*μ^2) Q := by
  obtain ⟨P,hP,hFamily⟩ := exists_seedSoundMean_actualGevrey_polynomial b hτ hr hM hA
  refine ⟨P,hP,?_⟩
  intro R g d hR hg hd
  obtain ⟨Q,C₀,C₁,hQ,hC₀,hC₁,hQBound,hC₀Bound,hC₁Bound,hMean⟩ := hFamily hR hg hd
  refine ⟨Q,C₀,C₁,hQ,hC₀,hC₁,hQBound,hC₀Bound,hC₁Bound,?_⟩
  intro T μ hT hμ hSlow I S E w hw Z V D hwZ hSpace hV hD hTime hBase K hK F hF hOff hInput L hL hInit hEq
  obtain ⟨U,hU,hU₀,hUEq,_,hEst⟩ :=
    hMean hT hμ hSlow w hw Z V D hwZ hSpace hV hD hTime hBase hK F hF hOff hInput
  have he : EqOn L U S := seedSoundMean_eqOn_of_same_data hT Z hw hL hU hwZ hSpace hEq hUEq
    (fun x => (hInit x).trans (hU₀ x).symm)
  have hEU : EqOn (E ∘ L) (E ∘ U) S := fun z hz => congrArg E (he hz)
  intro t
  have hVal : (fun x => E (L (t,x))) = fun x => E (U (t,x)) :=
    funext fun x => hEU (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩)
  have hDt (x : Space) : fderivWithin ℝ (E ∘ L) S (t,x) =
      fderivWithin ℝ (E ∘ U) S (t,x) :=
    fderivWithin_congr hEU (hEU (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩))
  simp only [hVal,hDt]
  exact hEst t
end ChaplyginBlowup.Seed
