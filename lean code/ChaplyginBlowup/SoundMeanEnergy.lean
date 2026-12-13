import ChaplyginBlowup.SoundMeanLinearization
import ChaplyginBlowup.SymmetricSlabContinuous
import ChaplyginBlowup.AcousticPhysicalSlab
import ChaplyginBlowup.AcousticMaterialGradient

/-! The full, unprojected energy solution of the mean acoustic
linearization uses the symmetric principal part and the actual lower
coefficient built from the background spatial derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def linearSoundLowerFromSpatialDerivative : (Space →L[ℝ] AcousticFibre) →L[ℝ] (AcousticFibre →L[ℝ] AcousticFibre) :=
  ∑ i : Fin 3, (soundPrincipal (axis i)).flip.comp (ContinuousLinearMap.apply ℝ AcousticFibre (axis i))

private theorem linearSoundLowerFromSpatialDerivative_apply (P : Space →L[ℝ] AcousticFibre) :
    linearSoundLowerFromSpatialDerivative P = ∑ i : Fin 3, (soundPrincipal (axis i)).flip (P (axis i)) := by
  simp only [linearSoundLowerFromSpatialDerivative,sum_apply,comp_apply,apply_apply]

theorem linearSoundLower_eq_spatial_coefficient {Z : SpaceTime → AcousticFibre} {z : SpaceTime}
    (hZ : DifferentiableAt ℝ Z z) :
    linearSoundLower Z z = linearSoundLowerFromSpatialDerivative (fderiv ℝ (fun x : Space => Z (z.1,x)) z.2) := by
  rw [linearSoundLower,linearSoundLowerFromSpatialDerivative_apply]
  have hsp : HasFDerivAt (fun x : Space => (z.1,x)) (inr ℝ ℝ Space) z.2 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have h : fderiv ℝ (fun x : Space => Z (z.1,x)) z.2 =
      (fderiv ℝ Z z).comp (inr ℝ ℝ Space) := (hZ.hasFDerivAt.comp z.2 hsp).fderiv
  apply Finset.sum_congr rfl
  intro i _
  rw [h,comp_apply] <;> rfl

private theorem soundPrincipal_spatial_memLp (e : Space) {Z : Space → AcousticFibre}
    (hZ : Continuous Z) {K : ℝ≥0} (hK : ∀ x, ‖Z x‖ ≤ K) :
    MemLp (fun x => soundPrincipal e (Z x)) ∞ (volume : Measure Space) := by
  apply memLp_top_of_bound ((soundPrincipal e).continuous.comp hZ).aestronglyMeasurable
    (‖soundPrincipal e‖*(K:ℝ))
  exact Eventually.of_forall fun x => ((soundPrincipal e).le_opNorm (Z x)).trans
    (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))

private theorem meanLower_spatial_memLp {Z : Space → AcousticFibre} (hZ : ContDiff ℝ 1 Z)
    {K : ℝ≥0} (hK : ∀ x, ‖fderiv ℝ Z x‖ ≤ K) :
    MemLp (fun x => linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x)) ∞ (volume : Measure Space) := by
  apply memLp_top_of_bound (linearSoundLowerFromSpatialDerivative.continuous.comp
    (hZ.continuous_fderiv one_ne_zero)).aestronglyMeasurable (‖linearSoundLowerFromSpatialDerivative‖*(K:ℝ))
  exact Eventually.of_forall fun x => (linearSoundLowerFromSpatialDerivative.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))

set_option maxHeartbeats 5600000 in
def meanSoundSlab {T : ℝ} (Z : ℝ → Space → AcousticFibre)
    (hZ : ∀ t, ContDiff ℝ 1 (Z t)) {C K L D : ℝ≥0}
    (hC : ∀ t x, ‖Z t x‖ ≤ C) (hK : ∀ t x, ‖fderiv ℝ (Z t) x‖ ≤ K)
    (hL : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖Z t x-Z s x‖ ≤ L*dist t s)
    (hD : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (Z t) x-fderiv ℝ (Z s) x‖ ≤ D*dist t s) :
    SymmetricSlabCoefficients T AcousticFibre := by
  let P (t : ℝ) (i : Fin 3) (x : Space) := soundPrincipal (axis i) (Z t x)
  let Q (t : ℝ) (x : Space) := linearSoundLowerFromSpatialDerivative (fderiv ℝ (Z t) x)
  have hP (t : ℝ) (i : Fin 3) : MemLp (P t i) ∞ (volume : Measure Space) :=
    soundPrincipal_spatial_memLp (axis i) (hZ t).continuous (hC t)
  have hQ (t : ℝ) : MemLp (Q t) ∞ (volume : Measure Space) :=
    meanLower_spatial_memLp (hZ t) (hK t)
  have hOp {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (B : U →L[ℝ] V) (f : ℝ → Space → U) {M : ℝ≥0}
      (h : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖f t x-f s x‖ ≤ M*dist t s)
      (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      ‖B (f t x)-B (f s x)‖ ≤ ((‖B‖₊*M:ℝ≥0):ℝ)*dist t s := by
    rw [← map_sub,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h t ht s hs x) (norm_nonneg _))
  have hPc (i : Fin 3) : ContinuousOn (fun t => spatialCoefficientL2 (hP t i)) (Icc 0 T) :=
    (spatialCoefficientL2_lipschitzOn (L := ‖soundPrincipal (axis i)‖₊*L) (fun t => hP t i)
      (fun t ht s hs => Eventually.of_forall (fun x => by
        simpa only [P] using hOp (soundPrincipal (axis i)) Z hL t ht s hs x))).continuousOn
  have hQc : ContinuousOn (fun t => spatialCoefficientL2 (hQ t)) (Icc 0 T) :=
    (spatialCoefficientL2_lipschitzOn (L := ‖linearSoundLowerFromSpatialDerivative‖₊*D) hQ
      (fun t ht s hs => Eventually.of_forall (fun x => by
        simpa only [Q] using hOp linearSoundLowerFromSpatialDerivative (fun t => fderiv ℝ (Z t)) hD t ht s hs x))).continuousOn
  refine {
    principal := P
    principalMemLp := hP
    principalContinuous := hPc
    principalSpatial := fun t _ i => (soundPrincipal (axis i)).contDiff.comp (hZ t)
    principalSymmetric := ?_
    principalBound := fun i => ‖soundPrincipal (axis i)‖*(C:ℝ)
    principalNorm := ?_
    derivativeBound := fun i => ‖soundPrincipal (axis i)‖*(K:ℝ)
    derivativeBoundNonneg := fun _ => by positivity
    principalDerivativeNorm := ?_
    lower := fun t => spatialCoefficientL2 (hQ t)
    lowerContinuous := hQc
    lowerBound := ‖linearSoundLowerFromSpatialDerivative‖*(K:ℝ)
    lowerBoundNonneg := by positivity
    lowerNorm := ?_
  }
  · intro t _ i x u w
    unfold P
    rw [soundPrincipal_apply]
    exact acousticPrincipal_inner (axis i) (Z t x).fst (Z t x).snd u w
  · intro t _ i
    exact spatialCoefficientL2_norm_le (hP t i) (by positivity) (Eventually.of_forall fun x =>
      ((soundPrincipal (axis i)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t x) (norm_nonneg _)))
  · intro t _ i x
    have hf := (soundPrincipal (axis i)).hasFDerivAt.comp x ((hZ t).differentiable one_ne_zero x).hasFDerivAt
    change ‖fderiv ℝ (fun y => soundPrincipal (axis i) (Z t y)) x‖ ≤ _
    have hf' : fderiv ℝ (fun y => soundPrincipal (axis i) (Z t y)) x =
        (soundPrincipal (axis i)).comp (fderiv ℝ (Z t) x) := hf.fderiv
    rw [hf']
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hK t x) (norm_nonneg _))
  · intro t _
    exact spatialCoefficientL2_norm_le (hQ t) (by positivity) (Eventually.of_forall fun x =>
      (linearSoundLowerFromSpatialDerivative.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK t x) (norm_nonneg _)))

theorem exists_meanSoundEnergy_zeroTrace {T : ℝ} (hT : 0 < T)
    (Z : ℝ → Space → AcousticFibre) (hZ : ∀ t, ContDiff ℝ 1 (Z t)) {C K L D : ℝ≥0}
    (hC : ∀ t x, ‖Z t x‖ ≤ C) (hK : ∀ t x, ‖fderiv ℝ (Z t) x‖ ≤ K)
    (hL : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖Z t x-Z s x‖ ≤ L*dist t s)
    (hD : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (Z t) x-fderiv ℝ (Z s) x‖ ≤ D*dist t s)
    (F : TimeL2 T (HilbertSpatialL2 AcousticFibre)) :
    let S := meanSoundSlab Z hZ hC hK hL hD
    ∃ U : Trace T (HilbertSpatialL2 AcousticFibre), U (leftEndpoint hT.le) = 0 ∧
      S.IsWeakEvolution ⊤ 0 F (traceToLp hT.le U) := by
  intro S
  let W : Submodule ℝ (HilbertSpatialL2 AcousticFibre) := ⊤
  have hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u) := by
    intro d u
    simp [W,Submodule.starProjection_top]
  have hF : F ∈ timeSubspace W T := by
    apply (mem_timeSubspace_iff W F).mpr
    exact Eventually.of_forall fun _ => Submodule.mem_top
  obtain ⟨U,hU,_,hEq⟩ := exists_symmetricSlabEnergyEvolution hT S W hW F hF (zero_mem _)
  exact ⟨U,hU,hEq⟩

end ChaplyginBlowup.Acoustic
