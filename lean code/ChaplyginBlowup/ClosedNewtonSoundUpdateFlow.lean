import ChaplyginBlowup.ClosedSoundSolutionToChaplyginFlow
import ChaplyginBlowup.PhysicalSoundCorrectionConstraints

/-! The same positive Newton solution determines the physical flow,
the original initial density, and the required reflection symmetries. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 11500000 in
theorem closedNewtonSoundUpdate_flow {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ)
    (base z : ScaledSoundCorrectionSpace hT.le hf b)
    (hz : scaledSoundCorrectionConstraint hT.le hf b z = 0)
    (u₀ u : Icc (0:ℝ) T → Space → AcousticFibre) (hu₀ : ∀ t, Continuous (u₀ t))
    (hSmooth : ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    (hEq : ∀ (t : Icc (0:ℝ) T) (x : Space),
      HasDerivWithinAt (fun s => u (projIcc 0 T hT.le s) x)
        (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x))
        (Icc 0 T) (t:ℝ))
    (hPos : ∀ (t : Icc (0:ℝ) T) x, 0 < (u t x).fst+1) :
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    let χ := conjugatingWeight a R
    W base = soundTraceReflection T (W base) →
    (∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u₀ t x) →
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u t x) →
    let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
      fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
    SolvesOn flow T ∧
    (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
    ∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x := by
  intro W χ hReflect hBase hRep flow
  have hu (t : Icc (0:ℝ) T) : Continuous (u t) := by
    have h := hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    change Continuous (u (projIcc 0 T hT.le (t:ℝ))) at h
    rwa [projIcc_of_mem hT.le t.property] at h
  obtain ⟨hInit,hSym⟩ := physicalSoundUpdate_constraints (a := a) (R := R) hT.le hf b base z hz
    u₀ u hu₀ hu hReflect hBase hRep
  refine ⟨solvesOn_of_closedSoundSolution hT u hSmooth hEq hPos,?_,?_⟩
  · intro x
    change ((u (projIcc 0 T hT.le 0) x).fst+1)⁻¹ = _
    have hZero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
    have hProj : projIcc 0 T hT.le 0 = leftEndpoint hT.le := projIcc_of_mem hT.le hZero
    rw [hProj,hInit]
  · intro t x
    have hPair := hSym t x
    rw [soundFibreReflection_apply] at hPair
    have hC := congrArg (fun q : AcousticFibre => q.fst) hPair
    change (u t x).fst = (u t (-x)).fst at hC
    have hV : (u t x).snd = -(u t (-x)).snd := congrArg (fun q : AcousticFibre => q.snd) hPair
    change ((u (projIcc 0 T hT.le t) (-x)).fst+1)⁻¹ = ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹ ∧
      (u (projIcc 0 T hT.le t) (-x)).snd = -(u (projIcc 0 T hT.le t) x).snd
    rw [projIcc_of_mem hT.le t.property]
    exact ⟨congrArg (fun q : ℝ => (q+1)⁻¹) hC.symm,
      by simpa only [neg_neg] using (congrArg Neg.neg hV).symm⟩

end ChaplyginBlowup.Acoustic
