import ChaplyginBlowup.SeedFirstAcousticProfiles

/-! The component formulas for the first acoustic profile extend to
both time faces using the same differentiable spatial slices. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic Angle

set_option maxHeartbeats 14500000 in
theorem firstAcoustic_formula_on_closedSlab {T p : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Continuous f)
    {c : SpaceTime → ℝ} {v m a : SpaceTime → Space} {P₂ : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let d (z : SpaceTime) := fderiv ℝ (fun y => c (z.1,y)) z.2 (a z)/c z-spatialDivergence a z
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ P₂ (S ×ˢ (univ : Set ℝ)) →
    (∀ z ∈ S, c z ≠ 0 ∧ m z ≠ 0) →
    (∀ z ∈ O ×ˢ (univ : Set ℝ), (P₂ z).fst =
      (normalizedPrimitive p f z.2*(fderiv ℝ c z.1 (0,a z.1)/c z.1-spatialDivergence a z.1)/‖m z.1‖^2) •
        m z.1) →
    (∀ z ∈ O ×ˢ (univ : Set ℝ), (P₂ z).snd =
      (2*⟪m z.1,velocityJacobian v z.1 (a z.1)⟫/(c z.1*‖m z.1‖^2))*normalizedPrimitive p f z.2) →
    (∀ z ∈ S ×ˢ (univ : Set ℝ), (P₂ z).fst =
      (normalizedPrimitive p f z.2*d z.1/‖m z.1‖^2) • m z.1) ∧
    (∀ z ∈ S ×ˢ (univ : Set ℝ), (P₂ z).snd =
      (2*⟪m z.1,velocityJacobian v z.1 (a z.1)⟫/(c z.1*‖m z.1‖^2))*normalizedPrimitive p f z.2) ∧
    ContDiffOn ℝ ∞ d S := by
  intro S O d hc hv hm ha hP₂ hn hVec hSound
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Set.Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hCD : ContDiffOn ℝ ∞
      (fun z : SpaceTime => fderiv ℝ (fun y => c (z.1,y)) z.2) S := by
    refine ((hc.fderivWithin hUnique (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := inr ℝ ℝ Space))).congr ?_
    intro z hz
    exact fderiv_spaceSlice (hc.differentiableOn (by simp)) hz.1 z.2
  have hVD : ContDiffOn ℝ ∞ (velocityJacobian v) S := by
    refine ((hv.fderivWithin hUnique (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := inr ℝ ℝ Space))).congr ?_
    intro z hz
    exact fderiv_spaceSlice (hv.differentiableOn (by simp)) hz.1 z.2
  have hAD : ContDiffOn ℝ ∞
      (fun z : SpaceTime => fderiv ℝ (fun y => a (z.1,y)) z.2) S := by
    refine ((ha.fderivWithin hUnique (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := inr ℝ ℝ Space))).congr ?_
    intro z hz
    exact fderiv_spaceSlice (ha.differentiableOn (by simp)) hz.1 z.2
  have hDiv : ContDiffOn ℝ ∞ (spatialDivergence a) S := by
    have hD (i : Fin 3) : ContDiffOn ℝ ∞
        (fun z : SpaceTime => fderiv ℝ (fun y => a (z.1,y)) z.2 (axis i) i) S :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hAD.clm_apply (contDiffOn_const (c := axis i)))
    refine (ContDiffOn.sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => hD i).congr ?_
    intro z _
    exact VectorPotential.divergence_eq_coordinate_sum (fun y => a (z.1,y)) z.2
  have hd : ContDiffOn ℝ ∞ d S :=
    ((hCD.clm_apply ha).div hc (fun z hz => (hn z hz).1)).sub hDiv
  let Ω := S ×ˢ (univ : Set ℝ)
  let Q := O ×ˢ (univ : Set ℝ)
  have hQS : Q ⊆ Ω := prod_mono hOS Set.Subset.rfl
  have hCl : Ω ⊆ closure Q := by
    simp only [Ω,Q,S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have hθ : Continuous (normalizedPrimitive p f) := continuous_iff_continuousAt.mpr
    fun θ => (normalizedPrimitive_hasDerivAt p hf θ).continuousAt
  have hAng : ContinuousOn (fun z : SpaceTime × ℝ => normalizedPrimitive p f z.2) Ω :=
    (hθ.comp continuous_snd).continuousOn
  have hMap : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ hz => hz.1
  have hM : ContinuousOn (fun z : SpaceTime × ℝ => m z.1) Ω :=
    hm.continuousOn.comp continuous_fst.continuousOn hMap
  have hC : ContinuousOn (fun z : SpaceTime × ℝ => c z.1) Ω :=
    hc.continuousOn.comp continuous_fst.continuousOn hMap
  have hD : ContinuousOn (fun z : SpaceTime × ℝ => d z.1) Ω :=
    hd.continuousOn.comp continuous_fst.continuousOn hMap
  have hJac : ContinuousOn (fun z : SpaceTime × ℝ => velocityJacobian v z.1 (a z.1)) Ω :=
    (hVD.clm_apply ha).continuousOn.comp continuous_fst.continuousOn hMap
  have hmDen (z : SpaceTime × ℝ) (hz : z ∈ Ω) : ‖m z.1‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hn z.1 hz.1).2)
  have hVel : ContinuousOn
      (fun z : SpaceTime × ℝ => (normalizedPrimitive p f z.2*d z.1/‖m z.1‖^2) • m z.1) Ω :=
    (((hAng.mul hD).div (hM.norm.pow 2) hmDen).smul hM)
  have hSnd : ContinuousOn
      (fun z : SpaceTime × ℝ =>
        (2*⟪m z.1,velocityJacobian v z.1 (a z.1)⟫/(c z.1*‖m z.1‖^2))*normalizedPrimitive p f z.2) Ω :=
    (((continuousOn_const (c := (2:ℝ))).mul (hM.inner hJac)).div (hC.mul (hM.norm.pow 2))
      (fun z hz => mul_ne_zero (hn z.1 hz.1).1 (hmDen z hz))).mul hAng
  refine ⟨Set.EqOn.of_subset_closure (s := Q) (t := Ω) ?_ hP₂.fst.continuousOn hVel hQS hCl,
    Set.EqOn.of_subset_closure (s := Q) (t := Ω) hSound hP₂.snd.continuousOn hSnd hQS hCl,hd⟩
  intro z hz
  have hcz : fderiv ℝ (fun y => c (z.1.1,y)) z.1.2 (a z.1) =
      fderiv ℝ c z.1 (0,a z.1) := by
    rw [fderiv_spaceSlice (hc.differentiableOn (by simp)) (hOS hz.1).1,
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hz.1) hOS)]
    rfl
  change (P₂ z).fst = (normalizedPrimitive p f z.2*d z.1/‖m z.1‖^2) • m z.1
  simpa only [d,hcz] using hVec z hz

end ChaplyginBlowup.Seed
