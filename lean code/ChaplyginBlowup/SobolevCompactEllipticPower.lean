import ChaplyginBlowup.SobolevCompactSliceJets
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! The local differential operator corresponding to the even-order
Fourier weight preserves joint smoothness and common compact support. -/

noncomputable section

open Set InnerProductSpace Laplacian
open scoped ContDiff Laplacian

namespace ChaplyginBlowup.Sobolev

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spatialLaplacian (f : SpaceTime → E) (z : SpaceTime) : E :=
  Δ (fun x : Space => f (z.1,x)) z.2

private def secondDirectionEvaluation (e : Space) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space) E →L[ℝ] E :=
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space) E →ₗ[ℝ] E :=
    { toFun := fun A => A ![e,e]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous (∏ i : Fin 2, ‖(![e,e] : Fin 2 → Space) i‖) fun A =>
    (A.le_opNorm ![e,e]).trans_eq (mul_comm _ _)

theorem laplacian_contDiff {f : Space → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply ContDiff.sum
  intro i _
  exact (secondDirectionEvaluation (E := E) ((EuclideanSpace.basisFun (Fin 3) ℝ) i)).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (i := 2) (by exact le_rfl))

theorem contDiffOn_spatialLaplacian {T : ℝ} {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (spatialLaplacian f) (Ico 0 T ×ˢ (univ : Set Space)) := by
  let G (z : SpaceTime) := iteratedFDeriv ℝ 2 (fun x : Space => f (z.1,x)) z.2
  have hG := contDiffOn_spatialSlice_iteratedFDeriv hf 2
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hC : ContDiffOn ℝ ∞ (fun z => ∑ i : Fin 3, secondDirectionEvaluation (E := E) (e i) (G z))
      (Ico 0 T ×ˢ (univ : Set Space)) :=
    ContDiffOn.sum fun i _ => (secondDirectionEvaluation (E := E) (e i)).contDiff.comp_contDiffOn hG
  apply hC.congr
  intro z _
  unfold spatialLaplacian
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  rfl

theorem spatialLaplacian_zero_outside {T : ℝ} {f : SpaceTime → E} {K : Set Space}
    (hK : IsClosed K) (hz : ∀ t ∈ Ico 0 T, ∀ x ∉ K, f (t,x) = 0) :
    ∀ t ∈ Ico 0 T, ∀ x ∉ K, spatialLaplacian f (t,x) = 0 := by
  intro t ht x hx
  let g (y : Space) := f (t,y)
  have hg : tsupport g ⊆ K := closure_minimal (fun y hy => by
    by_contra h
    exact hy (hz t ht y h)) hK
  have hD : iteratedFDeriv ℝ 2 g x = 0 := by
    by_contra h
    exact hx (hg (support_iteratedFDeriv_subset 2 h))
  change Δ g x = 0
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [hD,ContinuousMultilinearMap.zero_apply,Finset.sum_const_zero]

def spatialEllipticPower : ℕ → (SpaceTime → E) → SpaceTime → E
  | 0,f => f
  | n+1,f => spatialEllipticPower n f - spatialLaplacian (spatialEllipticPower n f)

theorem spatialEllipticPower_smooth_and_support {T : ℝ} {f : SpaceTime → E} {K : Set Space}
    (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set Space))) (hK : IsClosed K)
    (hz : ∀ t ∈ Ico 0 T, ∀ x ∉ K, f (t,x) = 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (spatialEllipticPower n f) (Ico 0 T ×ˢ (univ : Set Space)) ∧
      ∀ t ∈ Ico 0 T, ∀ x ∉ K, spatialEllipticPower n f (t,x) = 0 := by
  induction n with
  | zero => exact ⟨hf,hz⟩
  | succ n hn =>
    refine ⟨hn.1.sub (contDiffOn_spatialLaplacian hn.1),fun t ht x hx => ?_⟩
    simp only [spatialEllipticPower,Pi.sub_apply,hn.2 t ht x hx,
      spatialLaplacian_zero_outside hK hn.2 t ht x hx,sub_zero]

end ChaplyginBlowup.Sobolev
