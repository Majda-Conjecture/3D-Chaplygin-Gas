import ChaplyginBlowup.SeedMeanActualGevrey
import ChaplyginBlowup.SeedSoundMeanFibreReadout

/-! The physical zero-data mean in the original variables, its
material equation, and its Gevrey estimates all come from the same
Hilbert solution. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 21000000 in
theorem exists_seedSoundMean_actualGevrey_polynomial (b : ℕ) {τ r M A : ℝ}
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
          ∃ L : SpaceTime → SoundState, ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧
            EqOn (soundJetLinearizationWithin S w L) F S ∧
            (∃ B : ℝ, 0 < B ∧ ∀ t ∈ I, tsupport (fun x => L (t,x)) ⊆ Metric.closedBall 0 B) ∧
            ∀ t : I, SpatialGevreyL2 (fun x => E (L (t,x))) (C₀*μ) Q ∧
              SpatialGevreyL2 (fun x => fderivWithin ℝ (E ∘ L) S (t,x) (1,0)) (C₁*μ^2) Q := by
  obtain ⟨P,hP,hMeanUniform⟩ := exists_seedMean_actualGevrey_of_compactSource_polynomial b hτ hr hM hA
  refine ⟨P,hP,?_⟩
  intro R g d hR hg hd
  obtain ⟨Q,C₀,C₁,hQ,hC₀,hC₁,hQBound,hC₀Bound,hC₁Bound,hMean⟩ := hMeanUniform hR hg hd
  refine ⟨Q,C₀,C₁,hQ,hC₀,hC₁,hQBound,hC₀Bound,hC₁Bound,?_⟩
  intro T μ hT hμ hSlow I S E w hw Z V D hwZ hSpace hV hD hTime hBase K hK F hF hOff hInput
  obtain ⟨U,Ud,hU₀,hUx,hUdt,hUEq,hSmooth,hSupport,hGev⟩ :=
    hMean hT hμ hSlow Z V D hSpace hV hD hTime hBase hK (E ∘ F)
      (E.contDiff.comp_contDiffOn hF) (fun t ht x hx => by simp only [Function.comp_apply,hOff t ht x hx,map_zero])
      hInput
  obtain ⟨L,hL,hL₀,hEq,hLr,hLdt⟩ := exists_seedSoundMean_of_fibreReadout hT
    w F Z U Ud hw hwZ hSpace hTime hU₀ hUx hUdt hUEq (hSmooth [])
  obtain ⟨B,hB,hSupp⟩ := hSupport
  refine ⟨L,hL,hL₀,hEq,⟨B,hB,?_⟩,?_⟩
  · intro t ht
    let u : I := ⟨t,ht⟩
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply hSupp u
    apply subset_tsupport _
    intro hz
    apply hx
    exact E.injective ((hLr u x).trans (hz.trans (map_zero E).symm))
  · intro t
    rw [funext (hLr t),funext (hLdt t)]
    exact hGev t


set_option maxHeartbeats 12000000 in
theorem exists_seedSoundMean_actualGevrey (b : ℕ) {τ r M A R g d : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    (hR : 0 < R) (hg : 0 ≤ g) (hd : 0 ≤ d) :
    ∃ Q C₀ C₁ : ℝ, 0 < Q ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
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
          ∃ L : SpaceTime → SoundState, ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧
            EqOn (soundJetLinearizationWithin S w L) F S ∧
            (∃ B : ℝ, 0 < B ∧ ∀ t ∈ I, tsupport (fun x => L (t,x)) ⊆ Metric.closedBall 0 B) ∧
            ∀ t : I, SpatialGevreyL2 (fun x => E (L (t,x))) (C₀*μ) Q ∧
              SpatialGevreyL2 (fun x => fderivWithin ℝ (E ∘ L) S (t,x) (1,0)) (C₁*μ^2) Q := by
  obtain ⟨P,_,hP⟩ := exists_seedSoundMean_actualGevrey_polynomial b hτ hr hM hA
  obtain ⟨Q,C₀,C₁,hQ,hC₀,hC₁,_,_,_,hSolve⟩ := hP hR hg hd
  exact ⟨Q,C₀,C₁,hQ,hC₀,hC₁,hSolve⟩

end ChaplyginBlowup.Seed
