import ChaplyginBlowup.ScaledSoundSymmetricQuadraticSource

/-! Identify the physical linearization from the exact quadratic expansion
of the same three residual traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem weightedSoundBaseTrace_add_ae
    {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : X →L[ℝ] Trace T EnergySpace) (U H : X)
    (t : Icc (0:ℝ) T) (χ : Space → ℝ) (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hU : (W U t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x))
    (hH : (W H t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • energyPairMap (s (t,x),w (t,x))) :
    (W (U+H) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • soundPerturbation (v+w) (c+s) (t,x) := by
  have hh : W (U+H) t = W U t+W H t := by simp only [map_add,ContinuousMap.add_apply]
  rw [hh]
  filter_upwards [hU,hH,Lp.coeFn_add (W U t) (W H t)] with x hu hh hSum
  change (W U t+W H t) x = W U t x+W H t x at hSum
  change W U t x = χ x • soundPerturbation v c (t,x) at hu
  change W H t x = χ x • energyPairMap (s (t,x),w (t,x)) at hh
  rw [hSum,hu,hh,← smul_add,soundPerturbation,← map_add]
  congr 1
  change energyPairMap (c (t,x)-1+s (t,x),v (t,x)+w (t,x)) =
    energyPairMap (c (t,x)+s (t,x)-1,v (t,x)+w (t,x))
  exact congrArg energyPairMap (Prod.ext (by ring) rfl)

set_option maxHeartbeats 6500000 in
theorem weightedSoundLinearization_ae_of_three_traces {T : ℝ}
    (N₀ N₁ Q : Trace T EnergySpace) (t : Icc (0:ℝ) T) (χ : Space → ℝ)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hv : ∀ x, DifferentiableAt ℝ v (t,x)) (hw : ∀ x, DifferentiableAt ℝ w (t,x))
    (hc : ∀ x, DifferentiableAt ℝ c (t,x)) (hs : ∀ x, DifferentiableAt ℝ s (t,x))
    (hNu : (N₀ t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1))
    (hNp : (N₁ t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundResidual (v+w) (c+s) (t,x)).2,(soundResidual (v+w) (c+s) (t,x)).1))
    (hQ : (Q t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundQuadraticResidual w s (t,x)).2,(soundQuadraticResidual w s (t,x)).1)) :
    ((N₁-N₀-Q) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1) := by
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply]
  filter_upwards [hNu,hNp,hQ,Lp.coeFn_sub (N₁ t) (N₀ t),
    Lp.coeFn_sub (N₁ t-N₀ t) (Q t)] with x hu hp hq hSub hSub₂
  change (N₁ t-N₀ t) x = N₁ t x-N₀ t x at hSub
  change ((N₁ t-N₀ t)-Q t) x = (N₁ t-N₀ t) x-Q t x at hSub₂
  change N₀ t x = _ at hu
  change N₁ t x = _ at hp
  change Q t x = _ at hq
  rw [hSub₂,hSub,hu,hp,hq]
  let P : Space × ℝ →L[ℝ] AcousticFibre :=
    (χ x • energyPairMap).comp ((snd ℝ Space ℝ).prod (fst ℝ Space ℝ))
  change P (soundResidual (v+w) (c+s) (t,x))-P (soundResidual v c (t,x))-
      P (soundQuadraticResidual w s (t,x)) = P (soundLinearization v c w s (t,x))
  rw [show soundResidual (v+w) (c+s) (t,x) = soundResidual v c (t,x)+
      soundLinearization v c w s (t,x)+soundQuadraticResidual w s (t,x) from
    soundResidual_add_eq (hv x) (hw x) (hc x) (hs x),map_add,map_add]
  abel

theorem weightedSoundDerivativeTrace_eq_residual_sub
    {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] Trace T EnergySpace) (B : X →L[ℝ] X →L[ℝ] Trace T EnergySpace)
    (U H : X) :
    L H+B U H+B H U = (L (U+H)+B (U+H) (U+H))-(L U+B U U)-B H H := by
  simp only [map_add,add_apply]
  abel

set_option maxHeartbeats 8500000 in
theorem weightedSoundDerivativeTrace_ae_of_residual_expansion
    {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] Trace T EnergySpace) (B : X →L[ℝ] X →L[ℝ] Trace T EnergySpace)
    (U H : X) (t : Icc (0:ℝ) T) (χ : Space → ℝ)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hv : ∀ x, DifferentiableAt ℝ v (t,x)) (hw : ∀ x, DifferentiableAt ℝ w (t,x))
    (hc : ∀ x, DifferentiableAt ℝ c (t,x)) (hs : ∀ x, DifferentiableAt ℝ s (t,x)) :
    let N (z : X) := L z+B z z
    (↑(N U t) : Space → AcousticFibre) =ᵐ[volume] (fun x => χ x •
      energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1)) →
    (↑(N (U+H) t) : Space → AcousticFibre) =ᵐ[volume] (fun x => χ x •
      energyPairMap ((soundResidual (v+w) (c+s) (t,x)).2,(soundResidual (v+w) (c+s) (t,x)).1)) →
    (↑(B H H t) : Space → AcousticFibre) =ᵐ[volume] (fun x => χ x •
      energyPairMap ((soundQuadraticResidual w s (t,x)).2,(soundQuadraticResidual w s (t,x)).1)) →
    (((L H+B U H+B H U) t : EnergySpace) : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x •
        energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1) := by
  intro N hNu hNp hQ
  rw [weightedSoundDerivativeTrace_eq_residual_sub L B U H]
  exact weightedSoundLinearization_ae_of_three_traces (N U) (N (U+H)) (B H H) t χ v w c s
    hv hw hc hs hNu hNp hQ

end ChaplyginBlowup.Acoustic
