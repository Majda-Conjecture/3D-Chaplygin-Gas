import ChaplyginBlowup.AcousticVelocityCoefficientNorms
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.PiolaLabelNormBounds

/-! The Eulerian drift entering the Piola equation uses the real
vorticity matrix and the derivative of the fixed logarithmic weight.
Its highest norm is linear in the physical velocity norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def conjugatingTransport (a R : ℝ) (v : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  ⟪v z,conjugatingLogGradient a R z.2⟫

set_option maxHeartbeats 12500000 in
theorem conjugatingTransport_coordinateBound {a R t : ℝ} (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    {m : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hNorm : CoordinateL2Bound (fun x : Space => v (t,x)) m V) :
    let B := |a| * (max 1 R⁻¹)^(m+1)*(2:ℝ)^((m+1)^2)
    CoordinateL2Bound (fun x => conjugatingTransport a R v (t,x)) m ((2:ℝ)^m*(B*V)) := by
  intro B I hI
  let f (x : Space) := v (t,x)
  let g := conjugatingLogGradient a R
  let P : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  let U (p : List (Fin 3) × List (Fin 3)) (x : Space) :=
    ⟪orderedDerivative (p.1.map axis) f x,orderedDerivative (p.2.map axis) g x⟫
  have hEq : orderedDerivative (I.map axis) (fun x => conjugatingTransport a R v (t,x)) =
      ((derivativePartitions I).map U).sum := by
    funext x
    have h := orderedDerivative_clm_apply isOpen_univ (I.map axis)
      (P.contDiff.comp hv).contDiffOn hg.contDiffOn (mem_univ x)
    change orderedDerivative (I.map axis) (fun x => conjugatingTransport a R v (t,x)) x = _ at h
    rw [h]
    simp only [derivativePartitions_map,List.map_map]
    let ev : (Space → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x
    change _ = ev (((derivativePartitions I).map U).sum)
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro J _
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (orderedDerivative (J.2.map axis) g x))
      (orderedDerivative_map isOpen_univ (J.1.map axis) P hv.contDiffOn (mem_univ x))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hTerm (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ derivativePartitions I) :
      MemLp (U p) 2 (volume : Measure Space) ∧ lpNorm (U p) 2 volume ≤ B*V := by
    have hLen := derivativePartitions_length hp
    let F := orderedDerivative (p.1.map axis) f
    let G := orderedDerivative (p.2.map axis) g
    obtain ⟨hF,hFV⟩ := hNorm p.1 (by omega)
    have hFc : Continuous F := (orderedDerivative_contDiffOn isOpen_univ _
      hv.contDiffOn).continuousOn |> continuousOn_univ.mp
    have hGc : Continuous G := (orderedDerivative_contDiffOn isOpen_univ _
      hg.contDiffOn).continuousOn |> continuousOn_univ.mp
    have hU : Continuous (U p) := hFc.inner hGc
    have hDom (x : Space) : ‖U p x‖ ≤ B*‖F x‖ := by
      have h := norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR p.2
        (by omega : p.2.length ≤ m) x
      exact ((abs_real_inner_le_norm (F x) (G x)).trans
        (mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans_eq (mul_comm _ _)
    have hg₀ := hF.of_le_mul hU.aestronglyMeasurable (Eventually.of_forall hDom)
    have hLp := lpNorm_mono_real (hF.norm.const_mul B) hDom
    change lpNorm (U p) 2 volume ≤ lpNorm (B • fun x => ‖F x‖) 2 volume at hLp
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hB,lpNorm_norm hF.1] at hLp
    exact ⟨hg₀,hLp.trans (mul_le_mul_of_nonneg_left hFV hB)⟩
  rw [hEq]
  obtain ⟨hMem,hSum⟩ := lpNorm_list_sum_le_of_uniform (derivativePartitions I) U (B*V) hTerm
  refine ⟨hMem,hSum.trans ?_⟩
  rw [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) (mul_nonneg hB hV)

set_option maxHeartbeats 9500000 in
theorem conjugatedPiolaDrift_coordinateBound {a R t : ℝ} (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    {m : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hNorm : CoordinateL2Bound (fun x : Space => v (t,x)) m V)
    (hGrad : ∀ j ≤ m+1,
      MemLp (iteratedFDeriv ℝ j (fun x : Space => v (t,x))) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x : Space => v (t,x))) 2 volume ≤ V) :
    let B := |a| * (max 1 R⁻¹)^(m+1)*(2:ℝ)^((m+1)^2)
    let H := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
    CoordinateL2Bound (fun x => spatialOperatorEntries
      (velocitySkew v (t,x)+conjugatingTransport a R v (t,x) • 1)) m
      (‖spatialOperatorEntries‖*((2+‖H‖*((2:ℝ)^m*B))*V)) := by
  intro B H
  let f (x : Space) := velocitySkew v (t,x)
  let g (x : Space) := conjugatingTransport a R v (t,x)
  let ad : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hd : ContDiff ℝ ∞ (fun x => velocityJacobian v (t,x)) := hv.fderiv_right (by simp)
  have hf : ContDiff ℝ ∞ f := hd.sub (ad.toContinuousLinearEquiv.contDiff.comp hd)
  have hg : ContDiff ℝ ∞ g := hv.inner ℝ (conjugatingLogGradient_contDiff a hR)
  have hSkew : CoordinateL2Bound f m (2*V) := by
    intro I hI
    have hi := hGrad (I.length+1) (Nat.succ_le_succ hI)
    obtain ⟨hMem,hB⟩ := lpNorm_velocitySkew_coordinate_le hv I hi.1
    exact ⟨hMem,hB.trans (mul_le_mul_of_nonneg_left hi.2 (by norm_num))⟩
  have hG : CoordinateL2Bound g m ((2:ℝ)^m*(B*V)) :=
    conjugatingTransport_coordinateBound (a := a) hR hv hV hNorm
  have h : CoordinateL2Bound (spatialOperatorEntries ∘ (f+H ∘ g)) m
      (‖spatialOperatorEntries‖*(2*V+‖H‖*((2:ℝ)^m*(B*V)))) :=
    (hSkew.add hf (H.contDiff.comp hg) (hG.map H hg)).map spatialOperatorEntries
      (hf.add (H.contDiff.comp hg))
  have hCost : 2*V+‖H‖*((2:ℝ)^m*(B*V)) = (2+‖H‖*((2:ℝ)^m*B))*V := by ring
  have hCoeff :
      (fun x => spatialOperatorEntries (velocitySkew v (t,x)+conjugatingTransport a R v (t,x) • 1)) =
        spatialOperatorEntries ∘ (f+H ∘ g) := by
    funext x
    simp only [Function.comp_apply,Pi.add_apply,H,smulRight_apply,id_apply,f,g]
  rw [hCoeff,← hCost]
  exact h

end ChaplyginBlowup.Acoustic
