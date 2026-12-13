import ChaplyginBlowup.SeedKnownForceComponentGrades

/-! The finite-order induction inputs of the mean source on the physical
closed slab. The angular and spatial jets are derivatives of the indexed
profiles themselves; there is no independent field representing a jet. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def MeanSourceTimeInputs (T μ H R : ℝ) (k n : ℕ) (t : Icc (0:ℝ) T)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (θ : ℝ) : Prop :=
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let J (i : ℕ) (z : SpaceTime) := fderivWithin ℝ (V i) Ω (z,θ)
  let U (i : ℕ) (z : SpaceTime) := V i (z,θ)
  let D (i : ℕ) (a : Fin 3) (z : SpaceTime) := J i z ((0,axis a),0)
  let A (i : ℕ) (z : SpaceTime) := J i z (0,1)
  ∀ b ≤ n,
    let l := List.replicate b ((1,0):SpaceTime)
    let e := if b = 0 then 0 else 1
    let vel := H*μ^(1+e)
    let sound := H*μ^2
    SpatialGevreySup (fun x => orderedDerivativeWithin S l m (t,x)) (H*μ^e) R ∧
    (∀ j, 1 ≤ j → j < k →
      SpatialGevreySup (fun x => orderedDerivativeWithin S l (fun z => (U j z).fst) (t,x)) vel R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S l (fun z => (U j z).snd) (t,x)) sound R ∧
      (∀ a, SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (D j a z).fst) (t,x)) vel R ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (D j a z).snd) (t,x)) sound R) ∧
      (2 ≤ j → SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (A j z).fst) (t,x)) vel R ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (A j z).snd) (t,x)) sound R)) ∧
    SpatialGevreySup (fun x => orderedDerivativeWithin S l (fun z => (U k z).fst) (t,x)) vel R ∧
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => (A 1 z).fst) (t,x)) vel R

end ChaplyginBlowup.Seed
