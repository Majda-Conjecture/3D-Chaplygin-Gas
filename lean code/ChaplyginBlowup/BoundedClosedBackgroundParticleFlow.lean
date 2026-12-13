import ChaplyginBlowup.ClosedSobolevRadialSoundExtension
import ChaplyginBlowup.ClosedSobolevActualParticleFlow

/-! Choose the positive density representative and the particle flow on
one open neighborhood of the original finite time cylinder. -/

noncomputable section

open Set MeasureTheory
open scoped NNReal BoundedContinuousFunction ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev

/-- The two original closed Sobolev paths supply an admissible density
on the same open neighborhood where the original velocity generates the
initialized forward and backward particle maps. -/
theorem exists_bounded_radial_sound_and_particleFlow_of_closedSobolev {T m : ℝ}
    (hT : 0 < T) (hm : 0 < m) (c : ℝ → Space → ℝ) (v : SpaceTime → Space)
    (Uc Vc Wc : List Space → Trace T (HilbertSpatialL2 ℝ))
    (Uv Vv Wv : List Space → Trace T SpatialL2)
    (hUc : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Uc l t))
    (hVc : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Vc l t))
    (hWc : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Wc l t))
    (hUv : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Uv l t))
    (hVv : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Vv l t))
    (hWv : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Wv l t))
    (hUVc : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Uc l)) (Vc l t) (Icc 0 T) (t:ℝ))
    (hVWc : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Vc l)) (Wc l t) (Icc 0 T) (t:ℝ))
    (hUVv : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Uv l)) (Vv l t) (Icc 0 T) (t:ℝ))
    (hVWv : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Vv l)) (Wv l t) (Icc 0 T) (t:ℝ))
    (hc : ∀ t : Icc (0:ℝ) T, Continuous (c t))
    (hv : ∀ t : Icc (0:ℝ) T, Continuous (fun x => v (t,x)))
    (hC : ∀ t : Icc (0:ℝ) T, (Uc [] t : Space → ℝ) =ᵐ[volume] fun x => c t x-1)
    (hV : ∀ t : Icc (0:ℝ) T, (Uv [] t : Space → Space) =ᵐ[volume] fun x => v (t,x))
    (hMin : ∀ t ∈ Icc (0:ℝ) T, ∀ x, m ≤ c t x)
    {B : ℝ → ℝ} (hBm : Measurable B) (hB : ∀ r, 0 ≤ B r)
    (hRad : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖)
    (hSmall : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤
      ENNReal.ofReal (annularDensityThreshold*m/4)) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ∃ (η : ℝ) (C : SpaceTime → ℝ) (V : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space),
      let O := Ioo (-η) (T+η) ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      0 < η ∧ S ⊆ O ∧ Continuous C ∧ ContDiffOn ℝ 2 C O ∧
      EqOn C (Function.uncurry c) S ∧ (∀ t, ContDiff ℝ ∞ (fun x => C (t,x))) ∧
      (∀ z, m/2 ≤ C z) ∧ (∀ t x, |relativeDensity (fun y => (C (t,y))⁻¹) x| ≤ annularDensityThreshold) ∧
      (∃ M K : ℝ≥0, ∀ t x, |C (t,x)| ≤ M ∧ ‖fderiv ℝ (fun y => C (t,y)) x‖ ≤ K) ∧
      Continuous V ∧ ContDiffOn ℝ 2 V O ∧ (∀ t, ContDiff ℝ ∞ (fun x => V (t,x))) ∧
      (∃ M K : ℝ≥0, ∀ t x, ‖V (t,x)‖ ≤ M ∧ ‖fderiv ℝ (fun y => V (t,y)) x‖ ≤ K) ∧ EqOn V v S ∧ Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ 2 X O ∧
      (∀ x, X (0,x) = x) ∧ EqOn (directional (1,0) X) (V ∘ flowLift X) O ∧
      (∀ t x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) ∧
      (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ)) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x))) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => Y (t,x))) := by
  intro S
  obtain ⟨η,C,hη,hCapsC,hCc,hCS,hCJ,hCs,hLower,hDensity⟩ :=
    exists_bounded_closedSobolev_sound_with_radial_density hT hm c Uc Vc Wc
      hUc hVc hWc hUVc hVWc hc hC hMin hBm hB hRad hSmall
  obtain ⟨V,Φ,hVJ,hVs,hCaps,hVS,hXc,hYc,hXJ,hX₀,hFlow,hDer,hXs,hYs⟩ :=
    exists_locally_bounded_particle_flow_of_closedSobolev_velocity hT hη v Uv Vv Wv hUv hVv hWv hUVv hVWv hv hV
  let J := Icc (-η) (T+η)
  let O := Ioo (-η) (T+η) ×ˢ (univ : Set Space)
  have hEnds : -η ≤ T+η := by linarith
  let clip (t : ℝ) : J := projIcc (-η) (T+η) hEnds t
  let V' (z : SpaceTime) := V (clip z.1,z.2)
  have heJ (z : SpaceTime) (hz : z.1 ∈ J) : V' z = V z := by
    dsimp only [V',clip]
    rw [projIcc_of_mem hEnds hz]
  have hSO : S ⊆ O := fun z hz => ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,mem_univ _⟩
  obtain ⟨M,K,hMK⟩ := hCaps (-η) (T+η)
  have hV' : Continuous V' := hVJ.continuous.comp
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨η,C,V',Φ,hη,hSO,hCc,hCJ,hCS,hCs,hLower,hDensity,hCapsC,hV',
    hVJ.contDiffOn.congr (fun z hz => heJ z (Ioo_subset_Icc_self hz.1)),
    fun t => hVs (clip t),⟨M,K,fun t x => hMK (clip t) (clip t).property x⟩,
    fun z hz => (heJ z (Ioo_subset_Icc_self (hSO hz).1)).trans (hVS hz),
    hXc,hYc,hXJ,hX₀,?_,fun t x => ⟨(Φ t).apply_symm_apply x,(Φ t).symm_apply_apply x⟩,
    hDer,hXs,hYs⟩
  intro z hz
  exact (hFlow hz).trans (heJ (flowLift (fun y : SpaceTime => Φ y.1 y.2) z) (Ioo_subset_Icc_self hz.1)).symm

end ChaplyginBlowup.Acoustic
