import ChaplyginBlowup.SoundProfileTransverseSpatialSource
import ChaplyginBlowup.SoundProfileTransverseForceTrace
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.ClosedParameterIntegral

/-! The projected forcing of the transverse recursion is spatial in the
longitudinal profile on the whole closed time window. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open Angle

/-- The vector in the true transverse source before projection. The gradient
acts in physical space at fixed time and angle. -/
def profileTransverseSpatialInput (p : ℝ) (v m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (ell sigma : SpaceTime × ℝ → ℝ) (G : SoundProfile) (w : SpaceTime × ℝ) : Space :=
  ell w • velocitySkew v w.1 (m w.1) -
    gradient (fun x => c (w.1.1,x) * sigma ((w.1.1,x),w.2)) w.1.2 +
    (G w).fst - (averageOf p (fun θ => G (w.1,θ))).fst

private theorem contDiffOn_profileSpatialGradient {T : ℝ} (hT : 0 < T)
    {u : SpaceTime × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun w => gradient (fun x => u ((w.1.1,x),w.2)) w.1.2)
      ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) := by
  let arrange (w : SpaceTime × ℝ) : ℝ × (Space × ℝ) := (w.1.1,(w.1.2,w.2))
  let unpack (w : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((w.1,w.2.1),w.2.2)
  let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  let D := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
  have ha : ContDiff ℝ ∞ arrange :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hb : ContDiff ℝ ∞ unpack :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have ham : MapsTo arrange Ω D := fun w hw => ⟨hw.1.1,mem_univ _⟩
  have hbm : MapsTo unpack D Ω := fun w hw => ⟨⟨hw.1,mem_univ _⟩,mem_univ _⟩
  have hr : ContDiffOn ℝ ∞ (u ∘ unpack) D := hu.comp hb.contDiffOn hbm
  have hD := (Ray.profile_timeJet_spatialSliceDerivative hT isOpen_univ hr 0).1
  let L : ((Space × ℝ) →L[ℝ] ℝ) →L[ℝ] Space :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((compL ℝ Space (Space × ℝ) ℝ).flip (inl ℝ Space ℝ))
  refine (L.contDiff.comp_contDiffOn (hD.comp ha.contDiffOn ham)).congr ?_
  intro w hw
  let slice (z : Space × ℝ) := u ((w.1.1,z.1),z.2)
  have hs : Differentiable ℝ slice := differentiableOn_univ.mp <|
    (hr.differentiableOn (by simp)).comp
      ((differentiable_const (c := w.1.1)).prodMk differentiable_id).differentiableOn
      (fun z _ => ⟨hw.1.1,mem_univ z⟩)
  have hj : HasFDerivAt (fun x : Space => u ((w.1.1,x),w.2))
      ((fderiv ℝ slice (w.1.2,w.2)).comp (inl ℝ Space ℝ)) w.1.2 := by
    have hj₁ : HasFDerivAt (fun x : Space => (x,w.2)) (inl ℝ Space ℝ) w.1.2 :=
      hasFDerivAt_prodMk_left w.1.2 w.2
    exact (hs (w.1.2,w.2)).hasFDerivAt.comp w.1.2 hj₁
  rw [gradient,hj.fderiv]
  rfl

theorem profileTransverseSpatialInput_contDiffOn {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {v m : SpaceTime → Space} {c : SpaceTime → ℝ}
    {ell sigma : SpaceTime × ℝ → ℝ} {G : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ sigma Ω → ContDiffOn ℝ ∞ G Ω →
    ContDiffOn ℝ ∞ (profileTransverseSpatialInput p v m c ell sigma G) Ω := by
  intro S Ω hv hm hc hell hσ hG
  have hfst : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ hw => hw.1
  have hA : ContDiffOn ℝ ∞ (velocityJacobian v) S :=
    (Ray.profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hSkew : ContDiffOn ℝ ∞ (velocitySkew v) S :=
    hA.sub (adj.contDiff.comp_contDiffOn hA)
  have hVel := hell.smul
    ((hSkew.comp contDiff_fst.contDiffOn hfst).clm_apply (hm.comp contDiff_fst.contDiffOn hfst))
  have hGrad := contDiffOn_profileSpatialGradient hT ((hc.comp contDiff_fst.contDiffOn hfst).mul hσ)
  have hAvg : ContDiffOn ℝ ∞ (fun z => averageOf p (fun θ => G (z,θ))) S :=
    (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
      hp hG).const_smul p⁻¹
  exact (((hVel.sub hGrad).add hG.fst).sub (hAvg.comp contDiff_fst.contDiffOn hfst).fst)

private theorem contDiffOn_neg_phaseTransverse_apply {S : Set (ℝ × (Space × ℝ))}
    {b u : ℝ × (Space × ℝ) → Space} (hb : ContDiffOn ℝ ∞ b S)
    (hu : ContDiffOn ℝ ∞ u S) (hN : ∀ w ∈ S, b w ≠ 0) :
    ContDiffOn ℝ ∞ (fun w => -phaseTransverse (b w) (u w)) S := by
  have hSq : ContDiffOn ℝ ∞ (fun w => ‖b w‖ ^ 2) S := (contDiff_norm_sq ℝ).comp_contDiffOn hb
  have hNZ : ∀ w ∈ S, ‖b w‖ ^ 2 ≠ 0 := fun w hw =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hN w hw))
  refine ((hu.sub (((hb.inner ℝ hu).div hSq hNZ).smul hb)).neg).congr ?_
  intro w _
  rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply]
  rfl

set_option maxHeartbeats 9200000 in
/-- Close the cancellation of the longitudinal time derivative along the
same particle flow. The phase need only be nonzero on the label region. -/
theorem profile_transverseForce_eq_spatialSource_on_closedLabels {T p : ℝ}
    (hT : 0 < T) (hp : 0 ≤ p) {O : Set Space} (hO : IsOpen O)
    (X Y v m : SpaceTime → Space) (c : SpaceTime → ℝ) (M : SpaceTime → SoundState)
    (ell sigma : SpaceTime × ℝ → ℝ) (G R : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let U := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ∩ Y ⁻¹' O
    let D := I ×ˢ (O ×ˢ (univ : Set ℝ))
    let pull (w : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((w.1,X (w.1,w.2.1)),w.2.2)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let mean (w : SpaceTime × ℝ) : SoundState := M w.1
    let P (w : SpaceTime × ℝ) : SoundState := (ell w • m w.1,sigma w)
    ContDiffOn ℝ ∞ X S → ContinuousOn Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    DifferentiableOn ℝ M U → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ sigma Ω →
    ContDiffOn ℝ ∞ G Ω → ContDiffOn ℝ ∞ R Ω →
    (∀ t ∈ I, ∀ y ∈ O, Y (t,X (t,y)) = y) →
    (∀ t ∈ I, ∀ x, Y (t,x) ∈ O → X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ O, m (t,X (t,y)) ≠ 0) →
    (∀ z ∈ U, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    EqOn R (fun w => profileLinearized Z (fun a => mean a + P a) w + G w)
      (U ×ˢ (univ : Set ℝ)) →
    (∀ w ∈ U ×ˢ (univ : Set ℝ), profileLinearized Z mean w =
      -averageOf p (fun θ => G (w.1,θ))) →
    EqOn (fun w => -phaseTransverse (m (pull w).1) (R (pull w)).fst)
      (fun w => -phaseTransverse (m (pull w).1)
        (profileTransverseSpatialInput p v m c ell sigma G (pull w))) D := by
  intro I S Ω U D pull Z mean P hX hY hv hm hc hM hell hσ hG hR hYX hXY hN hMove hRem hMean
  have hOpen : IsOpen U :=
    (hY.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).isOpen_inter_preimage
      (isOpen_Ioo.prod isOpen_univ) hO
  have hUS : U ⊆ S := fun _ h => ⟨Ioo_subset_Icc_self h.1.1,h.1.2⟩
  have hUΩ : U ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hUS Subset.rfl
  have hNU (z : SpaceTime) (hz : z ∈ U) : m z ≠ 0 := by
    have he := hN z.1 (hUS hz).1 (Y z) hz.2
    rwa [hXY z.1 (hUS hz).1 z.2 hz.2,Prod.mk.eta] at he
  have hInterior := profile_transverseRemainder_eq_spatialSource hOpen v m c M ell sigma G R
    (hv.differentiableOn (by simp) |>.mono hUS) (hc.differentiableOn (by simp) |>.mono hUS) hM
    (hm.differentiableOn (by simp) |>.mono hUS) (hell.differentiableOn (by simp) |>.mono hUΩ)
    (hσ.differentiableOn (by simp) |>.mono hUΩ) hNU hMove hRem hMean
  let collapse (w : ℝ × (Space × ℝ)) : SpaceTime := (w.1,w.2.1)
  have hCol : ContDiff ℝ ∞ collapse := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hXC : ContDiffOn ℝ ∞ (X ∘ collapse) D :=
    hX.comp hCol.contDiffOn (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have hPull : ContDiffOn ℝ ∞ pull D :=
    (contDiff_fst.contDiffOn.prodMk hXC).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
  have hMap : MapsTo pull D Ω := fun w hw => ⟨⟨hw.1,mem_univ _⟩,mem_univ _⟩
  have hb : ContDiffOn ℝ ∞ (fun w => m (pull w).1) D :=
    hm.comp (contDiff_fst.comp_contDiffOn hPull) (fun w hw => (hMap hw).1)
  have hbN (w : ℝ × (Space × ℝ)) (hw : w ∈ D) : m (pull w).1 ≠ 0 :=
    hN w.1 hw.1 w.2.1 hw.2.1
  have hLeft := contDiffOn_neg_phaseTransverse_apply hb (hR.comp hPull hMap).fst hbN
  have hInput := profileTransverseSpatialInput_contDiffOn hT hp hv hm hc hell hσ hG
  have hRight := contDiffOn_neg_phaseTransverse_apply hb (hInput.comp hPull hMap) hbN
  let J := Ioo (0:ℝ) T ×ˢ (O ×ˢ (univ : Set ℝ))
  have hJD : J ⊆ D := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hDense : D ⊆ closure J := by
    rw [show J = Ioo (0:ℝ) T ×ˢ (O ×ˢ (univ : Set ℝ)) from rfl,
      closure_prod_eq,closure_Ioo hT.ne]
    exact prod_mono Subset.rfl subset_closure
  apply Set.EqOn.of_subset_closure (s := J) (t := D) _ hLeft.continuousOn hRight.continuousOn hJD hDense
  intro w hw
  let a := pull w
  have ha : a ∈ U ×ˢ (univ : Set ℝ) := by
    refine ⟨⟨⟨hw.1,mem_univ _⟩,?_⟩,mem_univ _⟩
    change Y (w.1,X (w.1,w.2.1)) ∈ O
    rw [hYX w.1 (hJD hw).1 w.2.1 hw.2.1]
    exact hw.2.1
  have haΩ := hUΩ ha
  have hn : Ω ∈ 𝓝 a :=
    Filter.mem_of_superset ((hOpen.prod isOpen_univ).mem_nhds ha) hUΩ
  have hσa : DifferentiableAt ℝ (fun z : SpaceTime => sigma (z,a.2)) a.1 :=
    (((hσ.differentiableOn (by simp)) a haΩ).differentiableAt hn).comp a.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hca : DifferentiableAt ℝ c a.1 :=
    ((hc.differentiableOn (by simp)) a.1 haΩ.1).differentiableAt
      (Filter.mem_of_superset (hOpen.mem_nhds ha.1) hUS)
  have hGradient : spatialGradient (fun z : SpaceTime => c z * sigma (z,a.2)) a.1 =
      gradient (fun x => c (a.1.1,x) * sigma ((a.1.1,x),a.2)) a.1.2 := by
    exact spatialGradient_slice (u := fun z => c z * sigma (z,a.2)) (hca.mul hσa)
  change -phaseTransverse (m a.1) (R a).fst =
    -phaseTransverse (m a.1) (profileTransverseSpatialInput p v m c ell sigma G a)
  apply congrArg Neg.neg
  simpa only [profileTransverseSpatialInput,velocitySkew,hGradient] using hInterior a ha

end ChaplyginBlowup.Acoustic
