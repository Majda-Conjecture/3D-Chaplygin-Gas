import ChaplyginBlowup.ClosedSpatialJetComposition
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.AcousticSkewCoefficientPath

/-! The physical coefficients of the actual Jacobi solution retain their
spatial differentiability under the two time derivatives of the manuscript. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem materialDerivative_eq_time_add_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : SpaceTime → Space} {f : SpaceTime → E} {z : SpaceTime}
    (h : DifferentiableAt ℝ f z) :
    materialDerivative v f z = directional (1,0) f z
      + fderiv ℝ (fun y => f (z.1,y)) z.2 (v z) := by
  have hSlice : HasFDerivAt (fun x : Space => (z.1,x)) (inr ℝ ℝ Space) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hSliceDeriv : fderiv ℝ (fun y : Space => f (z.1,y)) z.2 =
      (fderiv ℝ f z).comp (inr ℝ ℝ Space) :=
    (h.hasFDerivAt.comp z.2 hSlice).fderiv
  rw [hSliceDeriv]
  change fderiv ℝ f z (1,v z) =
    fderiv ℝ f z (1,0)+fderiv ℝ f z (0,v z)
  rw [← map_add, show ((1,0):SpaceTime)+(0,v z) = (1,v z) by simp]

theorem residuals_contDiff_spaceSlice_of_contDiffTwo {O : Set SpaceTime}
    (hO : IsOpen O) {t : ℝ} (ht : ∀ x : Space, (t,x) ∈ O)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c O) (hv : ContDiffOn ℝ 2 v O)
    (hPos : ∀ x : Space, 0 < c (t,x))
    (hcs : ContDiff ℝ ∞ (fun x => c (t,x))) (hvs : ContDiff ℝ ∞ (fun x => v (t,x)))
    (hct : ContDiff ℝ ∞ (fun x => directional (1,0) c (t,x)))
    (hvt : ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    ContDiff ℝ ∞ (fun x => relativeMassResidual ρ v (t,x)) ∧
    ContDiff ℝ ∞ (fun x => momentumResidual ρ v (t,x)) := by
  intro ρ
  have cD (x : Space) : DifferentiableAt ℝ c (t,x) :=
    (hc.contDiffAt (hO.mem_nhds (ht x))).differentiableAt (by norm_num)
  have vD (x : Space) : DifferentiableAt ℝ v (t,x) :=
    (hv.contDiffAt (hO.mem_nhds (ht x))).differentiableAt (by norm_num)
  have hDc := hct.add ((hcs.fderiv_right (m := ∞) (by simp)).clm_apply hvs)
  have hDv := hvt.add ((hvs.fderiv_right (m := ∞) (by simp)).clm_apply hvs)
  have hDiv : ContDiff ℝ ∞ (fun x => divergence (fun y => v (t,y)) x) := by
    apply ContDiff.sum
    intro i _
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      ((hvs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  constructor
  · have hEq : (fun x => relativeMassResidual ρ v (t,x)) = fun x =>
        divergence (fun y => v (t,y)) x -
          (directional (1,0) c (t,x) + fderiv ℝ (fun y => c (t,y)) x (v (t,x))) / c (t,x) := by
      funext x
      rw [relativeMassResidual_inv_sound (cD x) (hPos x).ne',
        materialDerivative_eq_time_add_slice (cD x)]
      rfl
    rw [hEq]
    exact hDiv.sub (hDc.div hcs (fun x => (hPos x).ne'))
  · have hForm : chaplyginEnthalpy ρ = fun z => (1-(c z)^2)/2 := funext fun z => by
      simp only [chaplyginEnthalpy,ρ,inv_inv]
    have hh : ContDiffOn ℝ 2 (chaplyginEnthalpy ρ) O := by
      rw [hForm]
      exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
    have hhs : ContDiff ℝ ∞ (fun x => chaplyginEnthalpy ρ (t,x)) := by
      rw [hForm]
      exact (contDiff_const.sub (hcs.pow 2)).div_const 2
    have he : (fun x => momentumResidual ρ v (t,x)) = fun x =>
        directional (1,0) v (t,x) + fderiv ℝ (fun y => v (t,y)) x (v (t,x)) +
          gradient (fun y => chaplyginEnthalpy ρ (t,y)) x := by
      funext x
      unfold momentumResidual
      rw [materialDerivative_eq_time_add_slice (vD x),
        spatialGradient_slice ((hh.contDiffAt (hO.mem_nhds (ht x))).differentiableAt (by norm_num))]
    rw [he]
    exact hDv.add (smooth_gradient hhs)

theorem rho_and_weightDrift_spatialJets_contDiffOn_one {T a R : ℝ}
    (hR : 0 < R) {c : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ (t : I) x, 0 < c (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ j (fun x => c (z.1,x)) z.2) S) →
    (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ j (fun x => v (z.1,x)) z.2) S) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
    (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => ρ (z.1,x)) z.2) S) ∧
    (∀ j, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ j (fun x => β (z.1,x)) z.2) S) := by
  intro I S hPos hc hv hC hV ρ β
  refine ⟨fun j => contDiffOn_one_iteratedSpatialMap (f := c) (L := Inv.inv) j
    (fun z hz => (hc ⟨z.1,hz.1⟩).contDiffAt)
    (fun z hz => contDiffAt_inv ℝ (hPos ⟨z.1,hz.1⟩ z.2).ne') hC,?_⟩
  intro j
  let W := conjugatingLogGradient a R
  let B (z : SpaceTime) := (v z,W z.2)
  have hW : ContDiff ℝ ∞ W := conjugatingLogGradient_contDiff a hR
  have hN (j : ℕ) : (1:ℕ∞ω)+(j:ℕ∞ω) ≤ ∞ := by
    simpa only [Nat.cast_succ,add_comm] using
      (ENat.natCast_le_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl (j+1))
  have hWj (j : ℕ) : ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ j (fun x => W x) z.2) S :=
    ((hW.iteratedFDeriv_right (m := 1) (hN j)).comp contDiff_snd).contDiffOn
  have hB (j : ℕ) : ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ j (fun x => B (z.1,x)) z.2) S :=
    contDiffOn_one_iteratedSpatialPair (f := v) (g := fun z : SpaceTime => W z.2) j
      (fun z hz => (hv ⟨z.1,hz.1⟩).contDiffAt) (fun _ _ => hW.contDiffAt) (hV j) (hWj j)
  have hBs (z : SpaceTime) (hz : z ∈ S) : ContDiffAt ℝ ∞ (fun x => B (z.1,x)) z.2 :=
    ((hv ⟨z.1,hz.1⟩).prodMk hW).contDiffAt
  exact contDiffOn_one_iteratedSpatialMap
    (L := fun w : Space × Space => ⟪w.1,w.2⟫) j hBs
    (fun _ _ => (contDiff_fst.inner ℝ contDiff_snd).contDiffAt) hB

end ChaplyginBlowup.Acoustic
