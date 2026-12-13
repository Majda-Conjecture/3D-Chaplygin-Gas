import ChaplyginBlowup.AcousticSpatialWeakProductC1

/-! The cutoff divergence in the weak pressure equation is an actual
ordinary source, using the same weak gradient of the original potential. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newtonian

/-- Cutoff pressure source with the divergence expanded using the actual
weak gradient. The sign of the cutoff flux is retained. -/
def cutPressureSourceOfWeakGradient (χ : Space → ℝ) (c : SpaceTime → ℝ)
    (U : Variables ℝ) (G : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  χ z.2*G z - ⟪gradient χ z.2,vectorFlux (c z) (v z) (U.q z) (U.p z)⟫ +
    ∑ i : Fin 3,
      let a (w : SpaceTime) := -((c w)⁻¹*gradient χ w.2 i)
      ⟪U.q z,axis i⟫*a z+U.potential z*directional (0,axis i) a z

/-- The original pressure weak equation, localized by the physical
cutoff, has the actual scalar source from the weak product rule. -/
theorem WeakBalanceOn.cut_pressure_with_weakGradient {T : ℝ} {c G : SpaceTime → ℝ}
    {v : SpaceTime → Space} {U : Variables ℝ}
    (hP : WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) G)
    (hU : U.Sobolev (timeMeasure T))
    (hQ : MemLp U.q 2 ((timeMeasure T).prod (volume : Measure Space)))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    let I := Ioo (0:ℝ) T
    let O : Set SpaceTime := Prod.fst ⁻¹' I
    let A (z : SpaceTime) := vectorFlux (c z) (v z)
      (localizedGradient χ U.potential U.q z) (cutField χ U.p z)
    let B (z : SpaceTime) := χ z.2*G z-⟪gradient χ z.2,vectorFlux (c z) (v z) (U.q z) (U.p z)⟫
    ContDiffOn ℝ 1 c O → (∀ z ∈ O, c z ≠ 0) →
    LocallyIntegrableOn U.p O volume →
    (∀ i : Fin 3, LocallyIntegrableOn (fun z => A z i) O volume) →
    LocallyIntegrableOn B O volume →
    WeakBalanceOn I (cutField χ U.p) A (cutPressureSourceOfWeakGradient χ c U G v) := by
  intro I O A B hc hn hP₀ hA hB
  let C (z : SpaceTime) := -((c z)⁻¹*U.potential z) • gradient χ z.2
  let a (i : Fin 3) (z : SpaceTime) := -((c z)⁻¹*gradient χ z.2 i)
  let D (i : Fin 3) (z : SpaceTime) := ⟪U.q z,axis i⟫*a i z+U.potential z*directional (0,axis i) (a i) z
  have hO : IsOpen O := isOpen_Ioo.preimage continuous_fst
  have ha (i : Fin 3) : ContDiffOn ℝ 1 (a i) O := by
    have hg : ContDiff ℝ 1 (fun z : SpaceTime => gradient χ z.2 i) :=
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
        ((smooth_gradient hχ).of_le (by simp))).comp contDiff_snd
    exact ((hc.inv hn).mul hg.contDiffOn).neg
  have hD (i : Fin 3) : IsSlabWeakSpatialDerivative I (axis i) (fun z => C z i) (D i) := by
    have hBase := hU.potential_isSlabWeakSpatialDerivative hQ (axis i)
    have hProd := hBase.mul_contDiffOne isOpen_Ioo (ha i)
    have he : (fun z => U.potential z*a i z) = fun z => C z i := by
      funext z
      simp only [a,C,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [he] at hProd
    exact hProd
  have he : A+C = fun z => χ z.2 • vectorFlux (c z) (v z) (U.q z) (U.p z) := by
    funext z
    simp only [Pi.add_apply,A,C,vectorFlux,localizedGradient,cutField,smul_sub,smul_add,smul_smul]
    module
  have hCut : WeakBalanceOn I (cutField χ U.p) (A+C) B := by
    rw [he]
    exact hP.cut hχ
  have hPc : LocallyIntegrableOn (cutField χ U.p) O volume := by
    have hM : ContinuousOn (fun z : SpaceTime => χ z.2) O := (hχ.continuous.comp continuous_snd).continuousOn
    have h := hP₀.mul_continuousOn hM hO.isLocallyClosed
    convert h using 1
    funext z
    exact mul_comm _ _
  have h := hCut.divergence_to_source hPc hA hB hD
  have hSource : B+∑ i,D i = cutPressureSourceOfWeakGradient χ c U G v := by
    funext z
    simp only [Pi.add_apply,Finset.sum_apply,cutPressureSourceOfWeakGradient,B,D,a]
  rwa [hSource] at h

end ChaplyginBlowup.Acoustic
