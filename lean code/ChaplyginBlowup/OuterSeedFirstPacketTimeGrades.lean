import ChaplyginBlowup.OuterSeedFirstPacketPhysicalSpatial
import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.ClosedSlabTimeLeibniz
import ChaplyginBlowup.WeightedSlabJetNorm

/-! The Eulerian time grades of the actual first packet follow from its
original material equation on the closed slab. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 10000000 in
/-- Read the material equation from the chosen leading-profile witness.
The label formula and support identify it with the constructed amplitude. -/
theorem FirstOuterRayPhysicalFlow.leading_amplitude_material_equation
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    ∀ z ∈ Ω, ⟪m z,a z⟫_ℝ = 0 ∧
      fderivWithin ℝ a Ω z (1,v z) = amplitudeRhs (velocityJacobian v z) (m z) (a z) := by
  intro Ω Y m
  obtain ⟨U,b,_,_,_,_,hRead,hOnFlow,hSupp,hMat⟩ := ray.exists_packet_amplitude hμ hℓ
  have hData := hProfiles
  rcases hData with ⟨_,_,_,hLabels,_⟩
  have hEq : EqOn a b Ω := by
    rintro ⟨s,x⟩ hz
    let t : Icc (0:ℝ) (S/μ) := ⟨s,hz.1⟩
    let y : Space := (ray.maps t).symm x
    have hXY : ray.maps t y = x := (ray.maps t).apply_symm_apply x
    by_cases hy : y ∈ Metric.closedBall (0:Space) ℓ
    · change a (t,x) = b (t,x)
      rw [← hXY,hLabels t ⟨y,hy⟩,hOnFlow t y,hRead t ⟨y,hy⟩]
    · have hOutside : x ∉ (ray.maps t : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2) := by
        rintro ⟨y',hy',hx⟩
        have he : y' = y := (ray.maps t).injective (hx.trans hXY.symm)
        have hSub : Metric.closedBall (0:Space) (ℓ/2) ⊆ Metric.closedBall (0:Space) ℓ :=
          Metric.closedBall_subset_closedBall (by linarith only [hℓ])
        exact hy (he ▸ hSub hy')
      have ha := (ray.leading_amplitude_support hℓ hℓ₁ hK hProfiles t).1 x hOutside
      have hb : b (t,x) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => b (t,y)) (fun hx => hOutside (hSupp t hx))
      exact ha.trans hb.symm
  intro z hz
  rw [fderivWithin_congr' hEq hz,hEq hz]
  exact hMat z hz

set_option maxHeartbeats 16000000 in
/-- On the actual closed physical slab, each Eulerian time grade of the
leading amplitude is computed from the lower grades, the ray coefficient,
and the spatial derivative in the advection term. -/
theorem FirstOuterRayPhysicalFlow.leading_amplitude_time_jet_recursion
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let aJet (i : ℕ) := orderedDerivativeWithin Ω (d i) a
    let vJet (i : ℕ) := orderedDerivativeWithin Ω (d i) v
    let bJet (i : ℕ) := orderedDerivativeWithin Ω (d i) B
    ContDiffOn ℝ ∞ B Ω ∧
    ∀ i z, z ∈ Ω →
      aJet (i+1) z =
        (∑ j ∈ Finset.range (i+1), i.choose j • bJet j z (aJet (i-j) z)) -
        (∑ j ∈ Finset.range (i+1), i.choose j •
          velocityJacobian (aJet j) z (vJet (i-j) z)) := by
  intro Ω Y m B d aJet vJet bJet
  have hT : 0 < S/μ := ray.time_pos
  have hΩ : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ha : ContDiffOn ℝ ∞ a Ω := hProfiles.2.2.1
  have hv : ContDiffOn ℝ ∞ v Ω := ray.smooth_velocity
  obtain ⟨_,hm,_,_,_,_,hne⟩ := ray.closed_material_phase n₀
  have hn₀ : n₀ ≠ 0 := by
    rw [first_outer_phase_normal_eq_axis_two]
    intro he
    have h : ‖axis (2:Fin 3)‖ = 1 := by simp [axis,PiLp.norm_single]
    rw [he,norm_zero] at h
    exact zero_ne_one h
  have hInv : ContDiffOn ℝ ∞ (fun z => (‖m z‖^2)⁻¹) Ω := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hm.inner ℝ hm).inv (fun z hz => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hne hn₀ z hz)))
  have hP : ContDiffOn ℝ ∞ (phaseLongitudinal ∘ m) Ω := by
    have hSpan := (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).contDiff.comp_contDiffOn hm
    have hInner := (innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hm
    exact hInv.smul (hSpan.clm_comp hInner)
  have hDv := (closedSlab_spatialJacobian_time_derivative hT hv).1
  have hB : ContDiffOn ℝ ∞ B Ω :=
    (((hP.clm_comp hDv).const_smul (2:ℝ)).sub hDv)
  refine ⟨hB,?_⟩
  obtain ⟨hJ,hJRead⟩ := spatialJacobian_time_jet hT a ha
  let f (z : SpaceTime) := B z (a z)
  let g (z : SpaceTime) := velocityJacobian a z (v z)
  have hf : ContDiffOn ℝ ∞ f Ω := hB.clm_apply ha
  have hg : ContDiffOn ℝ ∞ g Ω := hJ.clm_apply hv
  have hRate : EqOn (fun z => fderivWithin ℝ a Ω z (1,0)) (fun z => f z-g z) Ω := by
    intro z hz
    have hm := (ray.leading_amplitude_material_equation hμ hℓ hℓ₁ hK hProfiles z hz).2
    have hSplit : fderivWithin ℝ a Ω z (1,v z) =
        fderivWithin ℝ a Ω z (1,0)+fderivWithin ℝ a Ω z (0,v z) := by
      rw [← map_add]
      congr 1
      simp
    have hSlice := congrArg (fun L : Space →L[ℝ] Space => L (v z))
      (fderiv_spaceSlice (ha.differentiableOn (by simp)) hz.1 z.2)
    change g z = fderivWithin ℝ a Ω z (0,v z) at hSlice
    have hfRead : f z = amplitudeRhs (velocityJacobian v z) (m z) (a z) :=
      rayAmplitudeCoefficient_apply _ _ _
    rw [hSplit,← hSlice,← hfRead] at hm
    exact eq_sub_of_add_eq hm
  intro i z hz
  have hRec := orderedDerivativeWithin_slab_directional hT (d i) ((1,0):SpaceTime) ha hz
  change orderedDerivativeWithin Ω (d i) (fun q => fderivWithin ℝ a Ω q (1,0)) z =
    aJet (i+1) z at hRec
  have hFG : (fun q => f q-g q) = f+((-ContinuousLinearMap.id ℝ Space) ∘ g) :=
    funext fun q => sub_eq_add_neg (f q) (g q)
  have hDiff := orderedDerivativeWithin_congr_eqOn hRate (d i) hz
  rw [hFG,orderedDerivativeWithin_add_eq hΩ hf
    ((-ContinuousLinearMap.id ℝ Space).contDiff.comp_contDiffOn hg) (d i) hz,Pi.add_apply,
    orderedDerivativeWithin_map hΩ hg (-ContinuousLinearMap.id ℝ Space) (d i) hz] at hDiff
  have hForm : aJet (i+1) z = orderedDerivativeWithin Ω (d i) f z -
      orderedDerivativeWithin Ω (d i) g z := hRec.symm.trans hDiff
  have hF := orderedDerivativeWithin_slab_time_clm_apply hT i hB ha hz
  have hG := orderedDerivativeWithin_slab_time_clm_apply hT i hJ hv hz
  rw [hForm,show orderedDerivativeWithin Ω (d i) f z = _ from hF,
    show orderedDerivativeWithin Ω (d i) g z = _ from hG]
  apply congrArg (_ - ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [hJRead j hz]
  rfl

end ChaplyginBlowup.Seed
