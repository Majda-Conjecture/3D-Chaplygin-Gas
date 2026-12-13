import ChaplyginBlowup.SoundMeanCoefficientPaths
import ChaplyginBlowup.SpatialL2MultiplierTrace

/-! Lift the exact mean coefficient paths and their derivatives to
the same spatial Hilbert space used in the linearized equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Op" => (H →L[ℝ] H)
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 13000000 in
theorem exists_meanSoundOperatorPaths {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (Z D : List (Fin 3) → Trace T Cᵇ)
    (hSpace : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x)
    (hTime : ∀ l (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Z l)) (D l t) (Icc 0 T) t) :
    let I := Icc (0:ℝ) T
    let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
    let P (t : ℝ) (i : Fin 3) := soundPrincipal (axis i) ∘ W t
    let Q (t : ℝ) := linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (W t)
    let D₀ (t : I) : Space → AcousticFibre := D [] t
    (∀ t i x, S.principal t i x = P t i x) →
    (∀ t (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume] fun x => Q t x (u x)) →
    ∃ (A : ℝ → Fin 3 → List Space → Op) (B : ℝ → List Space → Op)
      (Ad : Fin 3 → List Space → Trace T Op) (Bd : List Space → Trace T Op),
      (∀ t i, A t i [] = S.principalOperator t i) ∧ (∀ t, B t [] = S.lower t) ∧
      (∀ i l, ContinuousOn (fun t => A t i l) I) ∧ (∀ l, ContinuousOn (fun t => B t l) I) ∧
      (∀ t i l e {u w}, IsSpatialWeakDerivative e u w →
        IsSpatialWeakDerivative e (A t i l u) (A t i l w+A t i (e::l) u)) ∧
      (∀ t l e {u w}, IsSpatialWeakDerivative e u w →
        IsSpatialWeakDerivative e (B t l u) (B t l w+B t (e::l) u)) ∧
      (∀ i l (t : I), HasDerivWithinAt (fun s => A s i l) (Ad i l t) I t) ∧
      (∀ l (t : I), HasDerivWithinAt (fun s => B s l) (Bd l t) I t) ∧
      (∀ i l t e {u w}, IsSpatialWeakDerivative e u w →
        IsSpatialWeakDerivative e (Ad i l t u) (Ad i l t w+Ad i (e::l) t u)) ∧
      (∀ l t e {u w}, IsSpatialWeakDerivative e u w →
        IsSpatialWeakDerivative e (Bd l t u) (Bd l t w+Bd (e::l) t u)) ∧
      (∀ t i l (u : H), (A t i l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (P t i) x (u x)) ∧
      (∀ t l (u : H), (B t l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (Q t) x (u x)) ∧
      (∀ i l t (u : H), (Ad i l t u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (soundPrincipal (axis i) ∘ D₀ t) x (u x)) ∧
      ∀ l t (u : H), (Bd l t u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (D₀ t)) x (u x) := by
  intro I W P Q D₀ hS hQ
  obtain ⟨a,ad,b,bd,ha,hb,hda,hdb⟩ := exists_meanSoundCoefficient_uniformTraces hT Z D hSpace hTime
  let A (t : ℝ) (i : Fin 3) (l : List Space) := traceExtension hT.le (spatialL2MultiplierTrace (a i l)) t
  let B (t : ℝ) (l : List Space) := traceExtension hT.le (spatialL2MultiplierTrace (b l)) t
  let Ad (i : Fin 3) (l : List Space) := spatialL2MultiplierTrace (ad i l)
  let Bd (l : List Space) := spatialL2MultiplierTrace (bd l)
  have hW (t : ℝ) : ContDiff ℝ ∞ (W t) :=
    contDiff_const.add (soundSpatialJets_contDiff _ (fun l x => hSpace l (projIcc 0 T hT.le t) x) [])
  have hP (t : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (P t i) :=
    (soundPrincipal (axis i)).contDiff.comp (hW t)
  have hQDiff (t : ℝ) : ContDiff ℝ ∞ (Q t) :=
    linearSoundLowerFromSpatialDerivative.contDiff.comp ((hW t).fderiv_right (by simp))
  have hAr (t : ℝ) (i : Fin 3) (l : List Space) (u : H) :
      (A t i l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (P t i) x (u x) := by
    filter_upwards [boundedSpatialL2Multiplier_ae (a i l (projIcc 0 T hT.le t)) u] with x hx
    exact hx.trans (congrArg (fun L : AcousticFibre →L[ℝ] AcousticFibre => L (u x))
      (ha i l (projIcc 0 T hT.le t) x).1)
  have hBr (t : ℝ) (l : List Space) (u : H) :
      (B t l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (Q t) x (u x) := by
    filter_upwards [boundedSpatialL2Multiplier_ae (b l (projIcc 0 T hT.le t)) u] with x hx
    exact hx.trans (congrArg (fun L : AcousticFibre →L[ℝ] AcousticFibre => L (u x))
      (hb l (projIcc 0 T hT.le t) x).1)
  have hD₁ (t : I) : ContDiff ℝ ∞ (D₀ t) :=
    soundSpatialJets_contDiff (fun j x => D j t x)
      (fun j x => hasFDerivAt_soundTimeJet_spatial hT Z (fun k r => D k r) hSpace hTime j t x) []
  refine ⟨A,B,Ad,Bd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hAr,hBr,?_,?_⟩
  · intro t i
    ext u : 1
    apply Lp.ext
    filter_upwards [hAr t i [] u,spatialCoefficientL2_ae (S.principalMemLp t i) u] with x ha' hs'
    change A t i [] u x = S.principalOperator t i u x
    change S.principalOperator t i u x = S.principal t i x (u x) at hs'
    change A t i [] u x = P t i x (u x) at ha'
    rw [ha',hs',hS]
  · intro t
    ext u : 1
    apply Lp.ext
    exact (hBr t [] u).trans (hQ t u).symm
  · intro i l
    exact ((spatialL2MultiplierTrace (a i l)).continuous.comp continuous_projIcc).continuousOn
  · intro l
    exact ((spatialL2MultiplierTrace (b l)).continuous.comp continuous_projIcc).continuousOn
  · intro t i l e u w h
    exact h.spatialL2MultiplierTrace (a i) (projIcc 0 T hT.le t) (hP t i)
      (fun j x => (ha i j (projIcc 0 T hT.le t) x).1) l
  · intro t l e u w h
    exact h.spatialL2MultiplierTrace b (projIcc 0 T hT.le t) (hQDiff t)
      (fun j x => (hb j (projIcc 0 T hT.le t) x).1) l
  · intro i l t
    exact spatialL2MultiplierTrace_hasDerivWithinAt hT.le (hda i l t)
  · intro l t
    exact spatialL2MultiplierTrace_hasDerivWithinAt hT.le (hdb l t)
  · intro i l t e u w h
    exact h.spatialL2MultiplierTrace (ad i) t
      ((soundPrincipal (axis i)).contDiff.comp (hD₁ t)) (fun j x => (ha i j t x).2) l
  · intro l t e u w h
    exact h.spatialL2MultiplierTrace bd t
      (linearSoundLowerFromSpatialDerivative.contDiff.comp ((hD₁ t).fderiv_right (by simp)))
      (fun j x => (hb j t x).2) l
  · intro i l t u
    filter_upwards [boundedSpatialL2Multiplier_ae (ad i l t) u] with x hx
    exact hx.trans (congrArg (fun L : AcousticFibre →L[ℝ] AcousticFibre => L (u x)) (ha i l t x).2)
  · intro l t u
    filter_upwards [boundedSpatialL2Multiplier_ae (bd l t) u] with x hx
    exact hx.trans (congrArg (fun L : AcousticFibre →L[ℝ] AcousticFibre => L (u x)) (hb l t x).2)

end ChaplyginBlowup.Acoustic
