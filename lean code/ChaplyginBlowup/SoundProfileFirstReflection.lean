import ChaplyginBlowup.SoundProfileFirstAcousticDrive
import ChaplyginBlowup.SoundProfileReflection

/-! Reflection of the actual first transverse wave and of the acoustic
primitive defined from its closed physical source. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray Angle

private theorem fderiv_apply_at_neg_of_smul_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space → E} (hF : Differentiable ℝ F) (s : ℝ)
    (h : ∀ x, F (-x) = s • F x) (x d : Space) :
    fderiv ℝ F (-x) d = (-s) • fderiv ℝ F x d := by
  have he : F ∘ (fun y : Space => -y) = s • F := funext h
  have hNeg := ((hF (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg).fderiv
  have hScale := ((hF x).hasFDerivAt.const_smul s).fderiv
  change fderiv ℝ (F ∘ (fun y : Space => -y)) x =
    (fderiv ℝ F (-x)).comp (-ContinuousLinearMap.id ℝ Space) at hNeg
  rw [he,hScale] at hNeg
  have hApply := congrArg (fun L : Space →L[ℝ] E => L d) hNeg
  change s • fderiv ℝ F x d = fderiv ℝ F (-x) (-d) at hApply
  rw [map_neg] at hApply
  rw [neg_smul, hApply, neg_neg]

theorem closedFirstAcousticDrive_reflect {T : ℝ} (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (b a : SpaceTime → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧ b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
    ∀ (t : I) x, closedFirstAcousticDrive v c b a (t,-x) = -soundStateReflect (closedFirstAcousticDrive v c b a (t,x)) := by
  intro I S hv hc ha hParity t x
  have hRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : SpaceTime → E}
      (hF : ContDiffOn ℝ ∞ F S) : Differentiable ℝ (fun y : Space => F (t,y)) := by
    have hPath : ContDiff ℝ ∞ (fun y : Space => ((t:ℝ),y)) := contDiff_const.prodMk contDiff_id
    exact differentiableOn_univ.mp ((hF.differentiableOn (by simp)).comp
      (hPath.differentiable (by simp)).differentiableOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have hDv (d : Space) : velocityJacobian v (t,-x) d = velocityJacobian v (t,x) d := by
    change fderiv ℝ (fun y : Space => v (t,y)) (-x) d = fderiv ℝ (fun y : Space => v (t,y)) x d
    have h := fderiv_apply_at_neg_of_smul_reflect (hRestrict hv) (-1)
      (fun y => by simpa only [neg_one_smul] using (hParity t y).1) x d
    simpa only [neg_neg,one_smul] using h
  have hDc (d : Space) : fderiv ℝ (fun y : Space => c (t,y)) (-x) d = -fderiv ℝ (fun y : Space => c (t,y)) x d := by
    have h := fderiv_apply_at_neg_of_smul_reflect (hRestrict hc) 1
      (fun y => by simpa only [one_smul] using (hParity t y).2.1) x d
    simpa only [neg_one_smul] using h
  have hDa (d : Space) : fderiv ℝ (fun y : Space => a (t,y)) (-x) d = -fderiv ℝ (fun y : Space => a (t,y)) x d := by
    have h := fderiv_apply_at_neg_of_smul_reflect (hRestrict ha) 1
      (fun y => by simpa only [one_smul] using (hParity t y).2.2.2) x d
    simpa only [neg_one_smul] using h
  have hDiv : spatialDivergence a (t,-x) = -spatialDivergence a (t,x) := by
    change divergence (fun y : Space => a (t,y)) (-x) = -divergence (fun y : Space => a (t,y)) x
    unfold divergence
    simp only [hDa,PiLp.neg_apply,Finset.sum_neg_distrib]
  obtain ⟨hvx,hcx,hbx,hax⟩ := hParity t x
  apply Prod.ext
  · simp only [closedFirstAcousticDrive,soundStateReflect_apply,Prod.fst_neg,neg_neg,hax,hbx,hDv]
  · simp only [closedFirstAcousticDrive,soundStateReflect_apply,Prod.snd_neg,hax,hcx,hDc,hDiv]
    ring

set_option maxHeartbeats 15000000 in
theorem closedFirstProfiles_reflect {T p : ℝ} (hp : 0 < p)
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (b a : SpaceTime → Space) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hPer : Function.Periodic f p) (hf₀ : averageOf p f = 0)
    (hfOdd : ∀ β, f (-β) = -f β) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let K (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R (z.1,β)) z.2
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧ b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
    ∀ w ∈ S ×ˢ (univ : Set ℝ), K (soundProfileInputReflect w) = soundStateReflect (K w) ∧
      R (soundProfileInputReflect w) = soundStateReflect (R w) ∧ P (soundProfileInputReflect w) = soundStateReflect (P w) := by
  intro I S Z κ K R P hv hc ha hSym
  have hRread (z : SpaceTime) (hz : z ∈ S) (β : ℝ) : R (z,β) = f β • closedFirstAcousticDrive v c b a z :=
    closedFirstAcousticDrive_readout (T := T) v c b a f hf hv hc ha ⟨hz,mem_univ β⟩
  rintro ⟨⟨t,x⟩,β⟩ hw
  let tt : I := ⟨t,hw.1.1⟩
  let z : SpaceTime := (t,x)
  have hz : z ∈ S := hw.1
  have hz' : soundSpaceReflect z ∈ S := ⟨hw.1.1,mem_univ _⟩
  obtain ⟨hvx,hcx,hbx,hax⟩ := hSym tt x
  have hDrive : closedFirstAcousticDrive v c b a (soundSpaceReflect z) =
      -soundStateReflect (closedFirstAcousticDrive v c b a z) := closedFirstAcousticDrive_reflect v c b a hv hc ha hSym tt x
  have hR (s : ℝ) : R (soundSpaceReflect z,-s) = soundStateReflect (R (z,s)) := by
    rw [hRread _ hz',hRread _ hz,hDrive,hfOdd,neg_smul,smul_neg,neg_neg,map_smul]
  let D := closedFirstAcousticDrive v c b a z
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight D
  have hSlice : (fun s => R (z,s)) = L ∘ f := funext (hRread z hz)
  have hCont : Continuous (fun s => R (z,s)) := by
    rw [hSlice]
    exact L.continuous.comp hf.continuous
  have hPeriodic : Function.Periodic (fun s => R (z,s)) p := by
    rw [hSlice]
    exact hPer.comp L
  have hAvg : averageOf p (fun s => R (z,s)) = 0 := by
    rw [hSlice]
    unfold averageOf
    rw [show (∫ s in 0..p, (L ∘ f) s) = L (∫ s in 0..p, f s) from
      L.intervalIntegral_comp_comm (hf.continuous.intervalIntegrable _ _),← map_smul]
    change L (averageOf p f) = 0
    rw [hf₀,map_zero]
  refine ⟨?_,hR β,?_⟩
  · change (f (-β) • a (t,-x),(0:ℝ)) = (-(f β • a (t,x)),0)
    rw [hax,hfOdd,neg_smul]
  · change longitudinalProfile p (c (soundSpaceReflect z)) (b (soundSpaceReflect z))
        (fun s => R (soundSpaceReflect z,s)) (-β) = soundStateReflect
      (longitudinalProfile p (c z) (b z) (fun s => R (z,s)) β)
    simpa only [longitudinalProfile_eq] using longitudinalPrimitive_reflect hp hcx hbx hCont hPeriodic hAvg hR β

end ChaplyginBlowup.Acoustic
