import ChaplyginBlowup.AcousticMaterialGradient
import ChaplyginBlowup.SobolevCompactEllipticPower

/-! The actual transport commutator used in the acoustic Bessel gain. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace Laplacian
open scoped ContDiff Laplacian

namespace ChaplyginBlowup.Acoustic

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem directional_variable_apply {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → E} {b : SpaceTime → SpaceTime}
    (hu : ContDiffOn ℝ ∞ u O) (hb : ContDiffOn ℝ ∞ b O)
    {z : SpaceTime} (hz : z ∈ O) (d : SpaceTime) :
    directional d (fun y => fderiv ℝ u y (b y)) z =
      directional (b z) (directional d u) z+directional (directional d b z) u z := by
  have hN := hO.mem_nhds hz
  have hA := ((hu.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt hN).differentiableAt (by simp)
  have hB := (hb.contDiffAt hN).differentiableAt (by simp)
  have hConst : directional d (directional (b z) u) z = directional d (fderiv ℝ u) z (b z) := by
    change directional d (fun y => fderiv ℝ u y (b z)) z = _
    rw [directional_clm_apply hA (differentiableAt_const (b z))]
    simp [directional]
  rw [directional_clm_apply hA hB,← hConst,directional_comm hO d (b z) hu hz]
  rfl

private theorem directional_const_fst {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → Space} (hu : ContDiffOn ℝ ∞ u O) {z : SpaceTime} (hz : z ∈ O)
    (c : ℝ) (d : SpaceTime) :
    directional d (fun y => (c,u y)) z = (0,directional d u z) := by
  have h := (hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [directional,((hasFDerivAt_const c z).prodMk h.hasFDerivAt).fderiv]
  rfl

theorem directional_materialDerivative_eq {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → E} {v : SpaceTime → Space}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) (d : SpaceTime) :
    EqOn (directional d (materialDerivative v u))
      (fun z => materialDerivative v (directional d u) z+directional (0,directional d v z) u z) O := by
  intro z hz
  have h := directional_variable_apply hO hu (contDiffOn_const.prodMk hv) hz d
    (b := fun y => ((1:ℝ),v y))
  rw [directional_const_fst hO hv hz] at h
  exact h

private theorem directional_slice_eq {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u O) {t : ℝ} {x : Space}
    (hx : (t,x) ∈ O) (d : Space) :
    directional d (fun y => u (t,y)) x = directional (0,d) u (t,x) := by
  have h := (hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  change (fderiv ℝ (u ∘ Prod.mk t) x) d = fderiv ℝ u (t,x) (0,d)
  rw [(h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv] <;> rfl

theorem spatialLaplacian_eq_sum_directional {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (spatialLaplacian u)
      (fun z => ∑ i : Fin 3, directional (0,axis i) (directional (0,axis i) u) z) O := by
  rintro ⟨t,x⟩ hx
  let U : Set Space := Prod.mk t ⁻¹' O
  have hU : IsOpen U := hO.preimage (continuous_const.prodMk continuous_id)
  have hx' : x ∈ U := hx
  let f (y : Space) := u (t,y)
  have hf : ContDiffOn ℝ ∞ f U :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (Prod.mk t) U O from fun _ hy => hy)
  have hD := ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
    (hU.mem_nhds hx')).differentiableAt (by simp)
  change Δ f x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change fderiv ℝ (fderiv ℝ f) x (axis i) (axis i) = _
  have he : fderiv ℝ (fderiv ℝ f) x (axis i) (axis i) =
      directional (axis i) (directional (axis i) f) x := by
    change _ = directional (axis i) (fun y => fderiv ℝ f y (axis i)) x
    rw [directional_clm_apply hD (differentiableAt_const _)]
    simp [directional]
  rw [he,directional_congr hU (axis i) (fun y hy =>
    directional_slice_eq hO hu hy (axis i)) hx',
    directional_slice_eq hO (directional_contDiffOn hO _ hu) hx (axis i)]

set_option maxHeartbeats 9100000 in
theorem materialDerivative_spatialLaplacian_commutator {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → E} {v : SpaceTime → Space}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) :
    EqOn (fun z => materialDerivative v (spatialLaplacian u) z-spatialLaplacian (materialDerivative v u) z)
      (fun z => -(∑ i : Fin 3,
        ((2:ℝ) • directional (0,directional (0,axis i) v z) (directional (0,axis i) u) z +
          directional (0,directional (0,axis i) (directional (0,axis i) v) z) u z))) O := by
  intro z hz
  let d (i : Fin 3) : SpaceTime := (0,axis i)
  have hD {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f O) :
      ContDiffOn ℝ ∞ (materialDerivative v f) O :=
    (hf.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply (contDiffOn_const.prodMk hv)
  have hI (i : Fin 3) :
      directional (d i) (directional (d i) (materialDerivative v u)) z =
        materialDerivative v (directional (d i) (directional (d i) u)) z+
        (2:ℝ) • directional (0,directional (d i) v z) (directional (d i) u) z+
        directional (0,directional (d i) (directional (d i) v) z) u z := by
    let p := directional (d i) u
    let w (y : SpaceTime) := ((0:ℝ),directional (d i) v y)
    let g (y : SpaceTime) := directional (w y) u y
    have hp := directional_contDiffOn hO (d i) hu
    have hw : ContDiffOn ℝ ∞ w O := contDiffOn_const.prodMk (directional_contDiffOn hO (d i) hv)
    have hg : ContDiffOn ℝ ∞ g O := (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply hw
    have h₁ := directional_congr hO (d i) (directional_materialDerivative_eq hO hu hv (d i)) hz
    change directional (d i) (directional (d i) (materialDerivative v u)) z =
      directional (d i) (fun y => materialDerivative v p y+g y) z at h₁
    rw [h₁]
    have h₂ := orderedDerivative_add hO [d i] (hD hp) hg hz
    change directional (d i) (fun y => materialDerivative v p y+g y) z =
      directional (d i) (materialDerivative v p) z+directional (d i) g z at h₂
    rw [h₂,directional_materialDerivative_eq hO hp hv (d i) hz]
    have h₃ := directional_variable_apply hO hu hw hz (d i)
    change directional (d i) g z =
      directional (w z) p z+directional (directional (d i) w z) u z at h₃
    rw [h₃,directional_const_fst hO (directional_contDiffOn hO (d i) hv) hz]
    change materialDerivative v (directional (d i) p) z+directional (w z) p z+
      (directional (w z) p z+_) = materialDerivative v (directional (d i) p) z+
      (2:ℝ) • directional (w z) p z+_
    rw [two_smul]
    abel
  have hLeft : materialDerivative v (spatialLaplacian u) z =
      ∑ i : Fin 3, materialDerivative v (directional (d i) (directional (d i) u)) z := by
    let a : SpaceTime := (1,v z)
    have he := directional_congr hO a (spatialLaplacian_eq_sum_directional hO hu) hz
    change materialDerivative v (spatialLaplacian u) z =
      directional a (fun y => ∑ i : Fin 3, directional (d i) (directional (d i) u) y) z at he
    rw [he]
    exact orderedDerivative_finset_sum hO [a] Finset.univ _ (fun i _ =>
      directional_contDiffOn hO (d i) (directional_contDiffOn hO (d i) hu)) hz
  change materialDerivative v (spatialLaplacian u) z-spatialLaplacian (materialDerivative v u) z = _
  rw [hLeft,spatialLaplacian_eq_sum_directional hO (hD hu) hz,← Finset.sum_sub_distrib]
  change (∑ i : Fin 3, (materialDerivative v (directional (d i) (directional (d i) u)) z -
    directional (d i) (directional (d i) (materialDerivative v u)) z)) =
    -(∑ i : Fin 3, ((2:ℝ) • directional (0,directional (d i) v z) (directional (d i) u) z +
      directional (0,directional (d i) (directional (d i) v) z) u z))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hI i]
  abel

end ChaplyginBlowup.Acoustic
