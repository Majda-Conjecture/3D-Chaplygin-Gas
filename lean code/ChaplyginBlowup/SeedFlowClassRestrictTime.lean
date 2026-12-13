import ChaplyginBlowup.SeedFullParticleFlowDerivativeClass

/-! A shorter packet window uses the very same particle maps and
their time derivatives at both of its endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic

private theorem closed_time_derivative_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T U : ℝ} (hT : 0 < T) (hU : T ≤ U) {P : SpaceTime → E}
    (smooth : ContDiffOn ℝ ∞ P (Icc 0 U ×ˢ (univ : Set Space)))
    (n : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    iteratedDerivWithin n (fun s => P (s,x)) (Icc 0 T) (t:ℝ) =
      iteratedDerivWithin n (fun s => P (s,x)) (Icc 0 U) (t:ℝ) := by
  have sp : ContDiffOn ℝ n (fun s => P (s,x)) (Icc 0 U) :=
    (smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hs => ⟨hs,mem_univ x⟩)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc_right hU) (uniqueDiffOn_Icc hT)
    (uniqueDiffOn_Icc (hT.trans_le hU)) sp t.property]

set_option maxHeartbeats 8500000 in
theorem SeedFlowSpatialTimeJets.restrict_time {T U a R A r H : ℝ} {Φ : ℝ → Space ≃ₜ Space}
    (hT : 0 < T) (hTU : T ≤ U) {v : SpaceTime → Space} :
    let Q := Icc 0 U ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ClosedSlabFlowRegularity U X v →
    ContDiffOn ℝ ∞ X Q → ContDiffOn ℝ ∞ Y Q →
    SeedFlowSpatialTimeJets U a R A r H Φ → SeedFlowSpatialTimeJets T a R A r H Φ := by
  intro Q X Y regular smoothX smoothY data
  let D (z : SpaceTime) := velocityJacobian X z
  let Dinv (z : SpaceTime) := inverseFlowJacobian X z
  let F (z : SpaceTime) := D z-1
  let G (z : SpaceTime) := Dinv z-1
  have sd : ContDiffOn ℝ ∞ D Q := (closedSlab_spatialJacobian_time_derivative (hT.trans_le hTU) smoothX).1
  have sdi : ContDiffOn ℝ ∞ Dinv Q := by
    intro z hz
    obtain ⟨u,hu⟩ := regular.jacobian_isUnit ⟨z.1,hz.1⟩ z.2
    have eq : (u:FlowMatrix) = D z := hu
    have inv : ContDiffAt ℝ ∞ (Ring.inverse : FlowMatrix → FlowMatrix) (D z) :=
      eq ▸ contDiffAt_ringInverse ℝ u
    exact inv.comp_contDiffWithinAt z (sd z hz)
  have sF : ContDiffOn ℝ ∞ F Q := sd.sub contDiffOn_const
  have sG : ContDiffOn ℝ ∞ G Q := sdi.sub contDiffOn_const
  have sx : ContDiffOn ℝ ∞ (fun z : SpaceTime => X z-z.2) Q := smoothX.sub contDiff_snd.contDiffOn
  have sy : ContDiffOn ℝ ∞ (fun z : SpaceTime => Y z-z.2) Q := smoothY.sub contDiff_snd.contDiffOn
  intro i t
  let t' : Icc (0:ℝ) U := ⟨t,Icc_subset_Icc_right hTU t.property⟩
  have short {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {P : SpaceTime → E} (sm : ContDiffOn ℝ ∞ P Q) :
      (fun x => iteratedDerivWithin i.val (fun s => P (s,x)) (Icc 0 T) (t:ℝ)) =
        fun x => iteratedDerivWithin i.val (fun s => P (s,x)) (Icc 0 U) (t':ℝ) :=
    funext (closed_time_derivative_restrict hT hTU sm i.val t)
  obtain ⟨x,y,f,g⟩ := data i t'
  exact ⟨(short sx).symm ▸ x,(short sy).symm ▸ y,(short sF).symm ▸ f,(short sG).symm ▸ g⟩

end ChaplyginBlowup.Seed
