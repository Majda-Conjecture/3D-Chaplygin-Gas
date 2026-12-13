import ChaplyginBlowup.WeightedSoundConservativeCoefficients
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.OrderedSpatialWordTimeProduct

/-! Only the background and its first spatial derivatives enter the
time-dependent lower coefficient. The weight gradient is time independent. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

private abbrev SoundOperator := AcousticFibre →L[ℝ] AcousticFibre

private def soundScalarInsert : ℝ →L[ℝ] AcousticFibre :=
  energyPairMap.comp (inl ℝ ℝ Space)

private def soundVectorInsert : Space →L[ℝ] AcousticFibre :=
  energyPairMap.comp (inr ℝ ℝ Space)

private def weightedConservativeDivergenceMap : ℝ →L[ℝ] SoundOperator :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((2:ℝ) • soundScalarInsert.comp (WithLp.fstL 2 ℝ ℝ Space)+
      soundVectorInsert.comp (WithLp.sndL 2 ℝ ℝ Space))

private def weightedConservativeSoundGradientMap : (Space →L[ℝ] ℝ) →L[ℝ] SoundOperator :=
  (2:ℝ) • ((compL ℝ AcousticFibre ℝ AcousticFibre) soundScalarInsert).comp
    ((compL ℝ AcousticFibre Space ℝ).flip (WithLp.sndL 2 ℝ ℝ Space))

private def weightedConservativeVelocityGradientMap : (Space →L[ℝ] Space) →L[ℝ] SoundOperator :=
  ((compL ℝ AcousticFibre Space AcousticFibre) soundVectorInsert).comp
    ((compL ℝ AcousticFibre Space Space).flip (WithLp.sndL 2 ℝ ℝ Space))

private theorem weightedSoundConservativeLower_split (g : Space) (Z : AcousticFibre)
    (dc : Space →L[ℝ] ℝ) (dv : Space →L[ℝ] Space) :
    weightedSoundConservativeLower g Z dc dv =
      weightedConservativeDivergenceMap (VectorPotential.coordinateTrace dv)-
        weightedConservativeSoundGradientMap dc-weightedConservativeVelocityGradientMap dv-
        ∑ j : Fin 3, g j • soundPrincipal (axis j) Z := by
  simp only [weightedSoundConservativeLower,sub_left_inj]
  apply ContinuousLinearMap.ext
  intro U
  let S := U.fst
  let W := U.snd
  let d := VectorPotential.coordinateTrace dv
  have he : ((2*d) • S-(2:ℝ) • dc W,d • W-dv W) =
      d • ((2:ℝ) • (S,(0:Space))+((0:ℝ),W))-
        (2:ℝ) • (dc W,(0:Space))-((0:ℝ),dv W) := by
    apply Prod.ext
    · change (2*d)*S-2*dc W = d*(2*S+0)-2*dc W-0
      ring
    · change d • W-dv W = d • ((2:ℝ) • (0:Space)+W)-(2:ℝ) • (0:Space)-dv W
      simp only [smul_zero,zero_add,sub_zero]
  change energyPairMap ((2*d) • S-(2:ℝ) • dc W,d • W-dv W) =
    d • ((2:ℝ) • energyPairMap (S,0)+energyPairMap (0,W))-
      (2:ℝ) • energyPairMap (dc W,0)-energyPairMap (0,dv W)
  simpa only [map_smul,map_add,map_sub] using congrArg energyPairMap he

set_option maxHeartbeats 19500000 in
/-- The actual lower coefficient has all continuous bounded spatial words
from the background and its true spatial gradient paths. -/
theorem weightedSoundConservativeLower_spatial_paths {T : ℝ} {m : ℕ}
    (g : Space → Space) (hg : ContDiff ℝ ∞ g)
    (hgW : ∀ w : List Space, w.length ≤ m → ∃ C : ℝ, ∀ x, ‖orderedDerivative w g x‖ ≤ C)
    (Z : Icc (0:ℝ) T → Space → AcousticFibre)
    (dc : Icc (0:ℝ) T → Space → Space →L[ℝ] ℝ)
    (dv : Icc (0:ℝ) T → Space → Space →L[ℝ] Space)
    (hZ : ∀ t, ContDiff ℝ ∞ (Z t)) (hc : ∀ t, ContDiff ℝ ∞ (dc t)) (hv : ∀ t, ContDiff ℝ ∞ (dv t))
    (hZW : HasContinuousBoundedSpatialDerivativesTo m Z)
    (hcW : HasContinuousBoundedSpatialDerivativesTo m dc)
    (hvW : HasContinuousBoundedSpatialDerivativesTo m dv) :
    let C (t : Icc (0:ℝ) T) (x : Space) := weightedSoundConservativeLower (g x) (Z t x) (dc t x) (dv t x)
    (∀ t, ContDiff ℝ ∞ (C t)) ∧ HasContinuousBoundedSpatialDerivativesTo m C := by
  intro C
  let D := weightedConservativeDivergenceMap.comp VectorPotential.coordinateTrace
  let Q := weightedConservativeSoundGradientMap
  let V := weightedConservativeVelocityGradientMap
  let I := Icc (0:ℝ) T
  let A (j : Fin 3) (t : I) (x : Space) := g x j • soundPrincipal (axis j) (Z t x)
  have hP (j : Fin 3) (t : I) :
      ContDiff ℝ ∞ (fun x : Space => soundPrincipal (axis j) (Z t x)) :=
    (soundPrincipal (axis j)).contDiff.comp (hZ t)
  have hJ (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => g x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hg
  have hg' : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => g) :=
    HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg hgW
  have hAs (j : Fin 3) (t : I) : ContDiff ℝ ∞ (A j t) := (hJ j).smul (hP j t)
  have hAw (j : Fin 3) : HasContinuousBoundedSpatialDerivativesTo m (A j) :=
    (hg'.map (EuclideanSpace.proj j : Space →L[ℝ] ℝ) (fun _ => hg)).bilinear
      (lsmul ℝ ℝ : ℝ →L[ℝ] SoundOperator →L[ℝ] SoundOperator)
      (hZW.map (soundPrincipal (axis j)) hZ) (fun _ => hJ j) (hP j)
  have hSum (s : Finset (Fin 3)) :
      (∀ t : I, ContDiff ℝ ∞ (fun x : Space => ∑ j ∈ s, A j t x)) ∧
      HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) (x : Space) => ∑ j ∈ s, A j t x) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ => contDiff_const,HasContinuousBoundedSpatialDerivativesTo.const 0⟩
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ⟨fun t => (hAs j t).add (ih.1 t), (hAw j).add ih.2 (hAs j) ih.1⟩
  have hD (t : I) : ContDiff ℝ ∞ (fun x => D (dv t x)) := D.contDiff.comp (hv t)
  have hQ (t : I) : ContDiff ℝ ∞ (fun x => Q (dc t x)) := Q.contDiff.comp (hc t)
  have hV (t : I) : ContDiff ℝ ∞ (fun x => V (dv t x)) := V.contDiff.comp (hv t)
  have he : C = fun t x => D (dv t x)-Q (dc t x)-V (dv t x)-∑ j : Fin 3, A j t x := by
    funext t x
    exact weightedSoundConservativeLower_split (g x) (Z t x) (dc t x) (dv t x)
  rw [he]
  exact ⟨fun t => (((hD t).sub (hQ t)).sub (hV t)).sub ((hSum Finset.univ).1 t),
    (((hvW.map D hv).sub (hcW.map Q hc) hD hQ).sub (hvW.map V hv)
      (fun t => (hD t).sub (hQ t)) hV).sub (hSum Finset.univ).2
      (fun t => ((hD t).sub (hQ t)).sub (hV t)) (hSum Finset.univ).1⟩

private abbrev SoundBackgroundGradient :=
  AcousticFibre × ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space))

private def weightedSoundConservativeLowerMap (g : Space) : SoundBackgroundGradient →L[ℝ] SoundOperator :=
  let D := (snd ℝ (Space →L[ℝ] ℝ) (Space →L[ℝ] Space)).comp
    (snd ℝ AcousticFibre ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space)))
  let G := (fst ℝ (Space →L[ℝ] ℝ) (Space →L[ℝ] Space)).comp
    (snd ℝ AcousticFibre ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space)))
  let Z := fst ℝ AcousticFibre ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space))
  ((weightedConservativeDivergenceMap.comp VectorPotential.coordinateTrace).comp D)-
    weightedConservativeSoundGradientMap.comp G-weightedConservativeVelocityGradientMap.comp D-
    ∑ j : Fin 3, g j • (soundPrincipal (axis j)).comp Z

private theorem weightedSoundConservativeLowerMap_apply (g : Space) (B : SoundBackgroundGradient) :
    weightedSoundConservativeLowerMap g B = weightedSoundConservativeLower g B.1 B.2.1 B.2.2 := by
  rw [weightedSoundConservativeLower_split]
  simp only [weightedSoundConservativeLowerMap,sub_apply,sum_apply,smul_apply,comp_apply]
  rfl

set_option maxHeartbeats 13500000 in
/-- Time differentiation of each genuine spatial word of the lower
coefficient replaces the background by its time derivative. The actual
weight gradient remains at the same spatial position. -/
theorem weightedSoundConservativeLower_ordered_hasDerivWithinAt
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (x : Space)
    (g : Space → Space) (hg : ContDiff ℝ ∞ g)
    (B : ℝ → Space → AcousticFibre × ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space)))
    (B₁ : Space → AcousticFibre × ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space)))
    (hB : ∀ s ∈ I, ContDiff ℝ ∞ (B s)) (hB₁ : ContDiff ℝ ∞ B₁)
    (hD : ∀ w : List Space, HasDerivWithinAt
      (fun s => orderedDerivative w (B s) x) (orderedDerivative w B₁ x) I t)
    (w : List Space) :
    let C (s : ℝ) (y : Space) :=
      weightedSoundConservativeLower (g y) (B s y).1 (B s y).2.1 (B s y).2.2
    let C₁ (y : Space) :=
      weightedSoundConservativeLower (g y) (B₁ y).1 (B₁ y).2.1 (B₁ y).2.2
    HasDerivWithinAt (fun s => orderedDerivative w (C s) x) (orderedDerivative w C₁ x) I t := by
  intro C C₁
  let L (y : Space) := weightedSoundConservativeLowerMap (g y)
  have hL : ContDiff ℝ ∞ L := by
    unfold L weightedSoundConservativeLowerMap
    apply contDiff_const.sub
    apply ContDiff.sum
    intro j _
    let A : SoundBackgroundGradient →L[ℝ] SoundOperator := (soundPrincipal (axis j)).comp
      (fst ℝ AcousticFibre ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space)))
    let L : ℝ →L[ℝ] (SoundBackgroundGradient →L[ℝ] SoundOperator) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight A
    have hL : ContDiff ℝ ∞ (L : ℝ → (SoundBackgroundGradient →L[ℝ] SoundOperator)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := SoundBackgroundGradient →L[ℝ] SoundOperator) L
    exact hL.comp ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hg)
  simpa only [L,C,C₁,weightedSoundConservativeLowerMap_apply] using
    orderedDerivative_clm_apply_fixed_hasDerivWithinAt ht x L B B₁ hL hB hB₁ hD w

end ChaplyginBlowup.Acoustic
