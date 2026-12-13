import ChaplyginBlowup.AcousticSpatialFluxMollifierLimit
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! A spatially localized coefficient has the required multiplier
continuity on the original closed time slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 2500000 in
/-- A compact spatial cutoff supplies the uniform norms needed to pass
the pure spatial commutator to its limit on the original closed time slab. -/
theorem spatialMollificationError_derivative_timeL2_zero_of_compactCoefficient
    {T : ℝ} (hT : 0 ≤ T) {S : Set Space} (hS : IsCompact S)
    (A : SpaceTime → K →L[ℝ] K)
    (hAc : ContinuousOn A (Icc 0 T ×ˢ S))
    (hAx : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x => A (t,x)))
    (hADc : ContinuousOn (fun z : SpaceTime => fderiv ℝ (fun x => A (z.1,x)) z.2)
      (Icc 0 T ×ˢ S))
    (hAs : ∀ t ∈ Icc 0 T, ∀ x ∉ S, A (t,x) = 0) (e : Space) (u : TimeL2 T L²) :
    ∃ M Me : ℝ → L² →L[ℝ] L²,
      (∀ t ∈ Icc 0 T, ∀ w : L², ∀ᵐ x ∂volume, M t w x = A (t,x) (w x)) ∧
      (∀ t ∈ Icc 0 T, ∀ w : L², ∀ᵐ x ∂volume,
        Me t w x = (fderiv ℝ (fun y => A (t,y)) x e) (w x)) ∧
      let J (n : ℕ) := spatialMollifier (K := K) n
      let Jd (n : ℕ) := spatialMollifierDerivative (K := K) n e
      let W (n : ℕ) (t : ℝ) := (Jd n).comp (M t) - (M t).comp (Jd n) - (Me t).comp (J n)
      ∃ hW : ∀ n, MemLp (W n) ∞ (timeMeasure T),
        (∀ n, ∀ᵐ t ∂timeMeasure T,
          IsSpatialWeakDerivative e (J n (M t (u t)) - M t (J n (u t)))
            (boundedL2Multiplier (hW n) u t)) ∧
        Tendsto (fun n => boundedL2Multiplier (hW n) u) atTop (𝓝 0) := by
  let I := Icc (0:ℝ) T
  let p := projIcc 0 T hT
  let B (t : ℝ) (x : Space) := A (p t,x)
  have hp (t : ℝ) : (p t : ℝ) ∈ I := (p t).property
  have hB₁ (t : ℝ) : ContDiff ℝ 1 (B t) := hAx (p t) (hp t)
  have hsB (t : ℝ) (x : Space) (hx : x ∉ S) : B t x = 0 := hAs (p t) (hp t) x hx
  have hsupp (t : ℝ) : tsupport (B t) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    exact not_imp_comm.mp (hsB t x) hx
  have hB (t : ℝ) : MemLp (B t) ∞ (volume : Measure Space) :=
    (hB₁ t).continuous.memLp_of_hasCompactSupport
      (hS.of_isClosed_subset (isClosed_tsupport _) (hsupp t))
  have hBeq (t : ℝ) (ht : t ∈ I) : B t = fun x => A (t,x) := by
    funext x
    exact congrArg (fun r : I => A (r,x)) (projIcc_of_mem hT ht)
  have hBc : ContinuousOn (fun z : SpaceTime => B z.1 z.2) (I ×ˢ S) :=
    hAc.congr (fun z hz => congrFun (hBeq z.1 hz.1) z.2)
  have hDerivc : ContinuousOn (fun z : SpaceTime => fderiv ℝ (B z.1) z.2) (I ×ˢ S) :=
    hADc.congr (fun z hz => by rw [hBeq z.1 hz.1])
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod hS
    |>.exists_bound_of_continuousOn (f := fun z : SpaceTime => fderiv ℝ (fun x => A (z.1,x)) z.2) hADc
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hD₀ (t : ℝ) (x : Space) (hx : x ∉ S) : fderiv ℝ (B t) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hx' => hx (hsupp t hx'))
  have hBD (t : ℝ) (x : Space) : ‖fderiv ℝ (B t) x‖ ≤ C := by
    by_cases hx : x ∈ S
    · exact (hD (p t,x) ⟨hp t,hx⟩).trans (le_max_left _ _)
    · rw [hD₀ t x hx,show ‖(0 : Space →L[ℝ] K →L[ℝ] K)‖ = 0 from ContinuousLinearMap.opNorm_zero]
      exact hC
  let hBe (t : ℝ) := memLp_spatialCoefficientDerivative (hB₁ t) (hBD t) e
  let M (t : ℝ) := spatialCoefficientL2 (hB t)
  let Me (t : ℝ) := spatialCoefficientL2 (hBe t)
  have hMc : ContinuousOn M I :=
    continuousOn_spatialCoefficientL2_of_common_support isCompact_Icc hS hBc (fun t _ => hsB t) hB
  have hMec : ContinuousOn Me I :=
    continuousOn_spatialCoefficientL2_of_common_support isCompact_Icc hS
      (hDerivc.clm_apply continuousOn_const)
      (fun t _ x hx => by rw [hD₀ t x hx,zero_apply]) hBe
  refine ⟨M,Me,?_,?_,?_⟩
  · intro t ht w
    simpa only [M,hBeq t ht] using spatialCoefficientL2_ae (hB t) w
  · intro t ht w
    simpa only [Me,hBeq t ht] using spatialCoefficientL2_ae (hBe t) w
  · exact spatialMollificationError_derivative_timeL2_zero B hB hB₁ hC hBD e u hMc hMec

end ChaplyginBlowup
