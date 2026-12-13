import ChaplyginBlowup.SoundProfileClosedCoefficients
import ChaplyginBlowup.SoundProfilePretransverseAcousticReadout

/-! The surviving finite coefficients contain the last slow term and the
actual two quadratic sums, including the derivatives at the time faces. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem closedProfilePhase_spatialPairing {T : ℝ} (hT : 0 < T)
    (φ : SpaceTime → ℝ) (b : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ φ S → ContinuousOn b S → EqOn b (spatialGradient φ) O →
    ∀ z ∈ S, ∀ e : Space, fderivWithin ℝ φ S z (0,e) = ⟪b z,e⟫ := by
  intro S O hφ hb hPhase z hz e
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hC : S ⊆ closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hD : ContinuousOn (fun z => fderivWithin ℝ φ S z (0,e)) S :=
    ((hφ.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hB : ContinuousOn (fun z => ⟪b z,e⟫) S := hb.inner (𝕜 := ℝ) continuousOn_const
  refine EqOn.of_subset_closure (s := O) (t := S) ?_ hD hB hOS hC hz
  intro x hx
  have hMem : S ∈ 𝓝 x := Filter.mem_of_superset (hO.mem_nhds hx) hOS
  have hd := ((hφ.mono hOS).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  simp only [fderivWithin_of_mem_nhds hMem,hPhase hx,spatialGradient_inner hd]

private theorem soundSpaceOperator_smulRight_of_spatialPairing
    (D : SpaceTime →L[ℝ] ℝ) (b : Space) (U W : SoundState)
    (hD : ∀ e : Space, D (0,e) = ⟪b,e⟫) :
    soundSpaceOperator U (D.smulRight W) = profileFastProduct b U W := by
  let ψ : SpaceTime → ℝ := D
  have hd : DifferentiableAt ℝ ψ (0:SpaceTime) := D.differentiableAt
  have hψ : fderiv ℝ ψ (0:SpaceTime) = D := D.fderiv
  have hb : spatialGradient ψ 0 = b := by
    apply ext_inner_right ℝ
    intro e
    rw [spatialGradient_inner hd,hψ,hD]
  simpa only [hψ,hb,profileFastProduct] using soundSpaceOperator_phaseJet hd U W

theorem soundProfileCoefficientWithin_eq_slow_spatial_angular_of_le
    {T : ℝ} {N k : ℕ} (hk : N ≤ k) (Z : SpaceTime → SoundState)
    (φ : SpaceTime → ℝ) (b : SpaceTime → Space) (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ e : Space, fderivWithin ℝ φ S w.1 (0,e) = ⟪b w.1,e⟫) →
    soundProfileCoefficientWithin S N k Z φ V w =
      (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), closedProfileSlowLinearization T Z (V j) w) +
      (∑ ij ∈ profileLevelPairs 1 N k, closedProfileSpatialProduct T (V ij.1) (V ij.2) w) +
      ∑ ij ∈ profileLevelPairs 1 N (k+1), closedProfileFastProduct T b (V ij.1) (V ij.2) w := by
  intro S hP
  have hEmpty : (Finset.Icc 1 N).filter (fun j => j-1 = k) = ∅ := by
    ext j
    simp only [mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false]
    omega
  unfold soundProfileCoefficientWithin profileResidualCoefficient
  simp only [hEmpty,sum_empty,add_zero]
  apply congrArg (fun f : SoundState =>
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), closedProfileSlowLinearization T Z (V j) w) +
    (∑ ij ∈ profileLevelPairs 1 N k, closedProfileSpatialProduct T (V ij.1) (V ij.2) w) + f)
  apply Finset.sum_congr rfl
  intro ij _
  exact soundSpaceOperator_smulRight_of_spatialPairing _ _ _ _ hP

end ChaplyginBlowup.Acoustic
