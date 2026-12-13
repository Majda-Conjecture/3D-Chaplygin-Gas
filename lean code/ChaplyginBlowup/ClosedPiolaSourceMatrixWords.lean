import ChaplyginBlowup.ClosedSpatialJetComposition
import ChaplyginBlowup.FiniteFlowJacobianSlabWordsC1

/-! The adjoint Jacobian and its product with the pulled-back adjoint
velocity Jacobian use the actual spatial jets of the same flow. -/

noncomputable section

open Set ContinuousLinearMap Function
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 4000000 in
theorem piolaSourceMatrices_spatialWords_of_actual_slices {T : ℝ} {X v : SpaceTime → Space}
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hvs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hX : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) (slabInterior T))
    (hv : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) (slabInterior T)) :
    let F := velocityJacobian X
    let J := velocityJacobian v ∘ flowLift X
    let C (z : SpaceTime) := (F z).adjoint
    let D (z : SpaceTime) := (C z).comp (J z).adjoint
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => J (t,x))) ∧
      (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) C) (slabInterior T)) ∧
      ∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) D) (slabInterior T) := by
  intro F J C D
  let I := Icc (0:ℝ) T
  let O : Set SpaceTime := slabInterior T
  let M := Space →L[ℝ] Space
  let A := velocityJacobian v
  let adj : M ≃ₗᵢ[ℝ] M := ContinuousLinearMap.adjoint
  let μ (p : M × M) : M := (p.1.adjoint).comp (p.2.adjoint)
  let B (z : SpaceTime) : M × M := (F z,J z)
  have hD_eq : D = μ ∘ B := rfl
  have hFs (t : I) : ContDiff ℝ ∞ (fun x => F (t,x)) := (hXs t).fderiv_right (by simp)
  have hAs (t : I) : ContDiff ℝ ∞ (fun x => A (t,x)) := (hvs t).fderiv_right (by simp)
  have hJs (t : I) : ContDiff ℝ ∞ (fun x => J (t,x)) := by
    change ContDiff ℝ ∞ (fun x => A (t,X (t,x)))
    exact (hAs t).comp (hXs t)
  have hCs (t : I) : ContDiff ℝ ∞ (fun x => C (t,x)) :=
    adj.toContinuousLinearEquiv.contDiff.comp (hFs t)
  have hμ : ContDiff ℝ ∞ μ :=
    (adj.toContinuousLinearEquiv.contDiff.comp contDiff_fst).clm_comp
      (adj.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have hDs (t : I) : ContDiff ℝ ∞ (fun x => D (t,x)) := by
    rw [hD_eq]
    change ContDiff ℝ ∞ (μ ∘ fun x : Space => (F (t,x),J (t,x)))
    exact hμ.comp ((hFs t).prodMk (hJs t))
  have hF := velocityJacobian_spatialJet_contDiffOn_one (X := X) hX
  have hA := velocityJacobian_spatialJet_contDiffOn_one (X := v) hv
  have hMap : MapsTo (fun z : SpaceTime => (z.1,X z)) O O := by
    intro z hz
    change (z.1,X z) ∈ Ioo 0 T ×ˢ (univ : Set Space)
    exact ⟨hz.1,mem_univ _⟩
  have hJ (n : ℕ) : ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => J (z.1,x)) z.2) O := by
    change ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => A (z.1,X (z.1,x))) z.2) O
    exact contDiffOn_one_iteratedSpatialComposition (S := O) (O := O) (A := A) (B := X) n
      (contDiffOn_one_of_spatialJet_zero (hX 0)) hMap
      (fun z hz => (hAs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt)
      (fun z hz => (hXs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt)
      (fun k _ => hA k) (fun k _ => hX k)
  have hf (z : SpaceTime) (hz : z ∈ O) : ContDiffAt ℝ ∞ (fun x => F (z.1,x)) z.2 :=
    (hFs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt
  have hj (z : SpaceTime) (hz : z ∈ O) : ContDiffAt ℝ ∞ (fun x => J (z.1,x)) z.2 :=
    (hJs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt
  have hC (k : ℕ) : ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => C (z.1,x)) z.2) O :=
    contDiffOn_one_iteratedSpatialMap (f := F) (L := adj) k hf
      (fun _ _ => adj.toContinuousLinearEquiv.contDiff.contDiffAt) hF
  have hD (k : ℕ) : ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => D (z.1,x)) z.2) O := by
    rw [hD_eq]
    exact contDiffOn_one_iteratedSpatialMap (f := B) (L := μ) k
      (fun z hz => (hf z hz).prodMk (hj z hz)) (fun _ _ => hμ.contDiffAt)
      (fun j => contDiffOn_one_iteratedSpatialPair (f := F) (g := J) j hf hj (hF j) (hJ j))
  exact ⟨hFs,hJs,orderedSpatialWords_of_sliceJets (fun t ht => hCs ⟨t,Ioo_subset_Icc_self ht⟩) hC,
    orderedSpatialWords_of_sliceJets (fun t ht => hDs ⟨t,Ioo_subset_Icc_self ht⟩) hD⟩

end ChaplyginBlowup.Acoustic
