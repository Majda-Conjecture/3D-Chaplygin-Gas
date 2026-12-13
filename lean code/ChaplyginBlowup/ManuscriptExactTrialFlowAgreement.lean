import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ReanchoredFiniteParticleFlow
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths

/-! Recover the homeomorphisms of the original closed trial flow. ODE
uniqueness preserves the maps whose distortion was already estimated. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 16500000 in
theorem ManuscriptNewtonTrialLowGeometry.exists_same_closed_flow_homeomorphisms
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R : ℝ} {bLin : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
    (hT : 0 < T) (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      EqOn X g.X S ∧ EqOn Y g.Y S ∧ ContDiffOn ℝ 2 X S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
      (∀ t : I, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤ (volume : Measure Space) ≤
        ENNReal.ofReal g.flow_bound) ∧
      ∀ t : I, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤ (volume : Measure Space) ≤
        ENNReal.ofReal g.flow_bound := by
  intro I S
  have hData := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)
  obtain ⟨A,hA⟩ := exists_smoothTimeField_of_spatial_trace (fun (t : I) x => v (t,x)) hData.1 hData.2.2.2.1
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let V (z : SpaceTime) := A.field (projIcc 0 T hT.le z.1) z.2
  have hV : EqOn V v S := by
    intro z hz
    change A.field (projIcc 0 T hT.le z.1) z.2 = v z
    rw [projIcc_of_mem _ hz.1]
    exact hA ⟨z.1,hz.1⟩ z.2
  have hV₁ : ContDiffOn ℝ 1 V S := (hv.of_le (by norm_num)).contDiffOn.congr hV
  obtain ⟨Φ,_,_,hInit,hODE,hX,hXs,hYs⟩ := exists_contDiffTwo_particleFlow_with_anchor hT A t₀ hV₁
  let X (z : SpaceTime) := Φ z.1 z.2
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  let L := ‖A.derivative.field‖₊
  have hLip (t : I) : LipschitzWith L (fun x => v (t,x)) := by
    have hFun : (fun x => v (t,x)) = A.field t := (funext (hA t)).symm
    rw [hFun]
    apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth t).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (A.field t : Space → Space) x‖ ≤ ‖A.derivative.field‖
    rw [← A.derivativeField_eq]
    exact ((A.derivative.field t).norm_coe_le_norm x).trans (A.derivative.field.norm_coe_le_norm t)
  have hXeq : EqOn X g.X S := by
    rintro ⟨t,x⟩ ht
    have hRate (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun r => X (r,x)) (v (s,X (s,x))) s := by
      have h := hODE s x
      change HasDerivAt (fun r => X (r,x)) (V (s,X (s,x))) s at h
      rwa [hV ⟨hs,mem_univ _⟩] at h
    have hRight (s : ℝ) (hs : s ∈ Ico 0 T) :
        HasDerivWithinAt (fun r => g.X (r,x)) (v (s,g.X (s,x))) (Ici s) s := by
      apply (g.flow_rate ⟨s,Ico_subset_Icc_self hs⟩ x).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with r hr₀ hr₁
      exact ⟨hs.1.trans hr₀,hr₁.le⟩
    have hSame : EqOn (fun s => X (s,x)) (fun s => g.X (s,x)) I :=
      ODE_solution_unique_of_mem_Icc_right (v := fun s y => v (s,y)) (s := fun _ => univ)
        (fun s hs => (hLip ⟨s,Ico_subset_Icc_self hs⟩).lipschitzOnWith)
        (fun s hs => (hRate s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hRate s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (fun s hs => (g.flow_rate ⟨s,hs⟩ x).continuousWithinAt)
        hRight (fun _ _ => mem_univ _) ((hInit x).trans (g.flow_initial x).symm)
    exact hSame ht.1
  have hYeq : EqOn Y g.Y S := by
    rintro ⟨t,x⟩ ht
    apply (Φ t).injective
    change Φ t ((Φ t).symm x) = X (t,g.Y (t,x))
    have hAt : (t,g.Y (t,x)) ∈ S := ⟨ht.1,mem_univ _⟩
    rw [(Φ t).apply_symm_apply,hXeq hAt,g.flow_inverse t ht.1]
  refine ⟨Φ,hXeq,hYeq,hX,fun t => ⟨hXs t,hYs t⟩,?_,?_⟩
  · intro t
    rw [show (fun x : Space => X (t,x)) = fun x => g.X (t,x) from funext fun x => hXeq ⟨t.property,mem_univ x⟩]
    exact g.flow_forward_bound t
  · intro t
    rw [show (fun x : Space => Y (t,x)) = fun x => g.Y (t,x) from funext fun x => hYeq ⟨t.property,mem_univ x⟩]
    exact g.flow_inverse_bound t

end ChaplyginBlowup.Acoustic
