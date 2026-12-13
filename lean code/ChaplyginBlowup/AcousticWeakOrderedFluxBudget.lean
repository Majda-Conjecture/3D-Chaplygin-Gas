import ChaplyginBlowup.AcousticWeakFluxCommutator
import ChaplyginBlowup.AcousticFamilySourceNorm
import ChaplyginBlowup.AcousticFluxSpatialBound

/-! The radial estimate also applies to the actual finite weak jet
family. No differentiability of the highest solution derivatives is
needed to bound either same-order source. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weakAcousticFluxFirstSlot {n : ℕ} (I : Fin (n+1) → Fin 3) (d : Fin 3)
    (a : SpaceTime → (ℝ × Space) →L[ℝ] E) (U : List Space → Variables ℝ) (z : SpaceTime) : E :=
  ∑ k : Fin (n+1),
    let V := U (axis d::List.ofFn (fun j => axis (k.removeNth I j)))
    directional (spatialDirection (I k)) a z (V.p z,V.q z)

def weakAcousticFluxGradientFirst {n : ℕ} (I : Fin (n+1) → Fin 3)
    (a : SpaceTime → (ℝ × Space) →L[ℝ] ℝ) (U : List Space → Variables ℝ) (z : SpaceTime) : Space :=
  ∑ d : Fin 3, weakAcousticFluxFirstSlot I d a U z • axis d

def weakAcousticFluxDivergenceFirst {n : ℕ} (I : Fin (n+1) → Fin 3)
    (a : SpaceTime → (ℝ × Space) →L[ℝ] Space) (U : List Space → Variables ℝ) (z : SpaceTime) : ℝ :=
  ∑ d : Fin 3, weakAcousticFluxFirstSlot I d a U z d

theorem weakAcousticScalarFluxFirstSlot_eq {n : ℕ} (I : Fin (n+1) → Fin 3) (d : Fin 3)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (U : List Space → Variables ℝ) :
    weakAcousticFluxFirstSlot I d (fun w => scalarFluxMap (c w) (v w)) U z =
      ∑ k : Fin (n+1),
        let W := U (axis d::List.ofFn (fun j => axis (k.removeNth I j)))
        directional (spatialDirection (I k)) (fun w => (c w)^3) z * W.p z -
          inner ℝ (directional (spatialDirection (I k)) v z) (W.q z) := by
  unfold weakAcousticFluxFirstSlot
  apply Finset.sum_congr rfl
  intro k _
  simp only [directional,scalarFluxMap_slice_fderiv hc hv,sub_apply,smul_apply,comp_apply,
    innerSL_apply_apply,smul_eq_mul]
  rfl

theorem weakAcousticVectorFluxFirstSlot_eq {n : ℕ} (I : Fin (n+1) → Fin 3) (d : Fin 3)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) (hc₀ : c z ≠ 0)
    (U : List Space → Variables ℝ) :
    weakAcousticFluxFirstSlot I d (fun w => vectorFluxMap (c w) (v w)) U z =
      ∑ k : Fin (n+1),
        let W := U (axis d::List.ofFn (fun j => axis (k.removeNth I j)))
        directional (spatialDirection (I k)) (fun w => (c w)⁻¹) z • W.q z-
          W.p z • directional (spatialDirection (I k)) v z := by
  unfold weakAcousticFluxFirstSlot
  apply Finset.sum_congr rfl
  intro k _
  simp only [directional,vectorFluxMap_slice_fderiv hc hv hc₀,sub_apply,smul_apply,smulRight_apply]
  rfl

private theorem componentNorm_sum_three_le {A : Type*} [Fintype A]
    (F : Fin 3 → A → SpaceTime → E) (z : SpaceTime) :
    componentNorm (fun i w => ∑ d : Fin 3, F d i w) z ≤ ∑ d : Fin 3, componentNorm (F d) z := by
  simp only [Fin.sum_univ_three]
  exact (componentNorm_add_le (F 0+F 1) (F 2) z).trans
    (add_le_add (componentNorm_add_le (F 0) (F 1) z) le_rfl)

set_option maxHeartbeats 10000000 in
theorem weakAcousticFluxFirstSlot_radialBound {n : ℕ}
    (d : Fin 3) (a : SpaceTime → (ℝ × Space) →L[ℝ] E) (U : List Space → Variables ℝ)
    {z : SpaceTime} (ha : DifferentiableAt ℝ a z) {B : ℝ} (hB : 0 ≤ B)
    (h : ‖fderiv ℝ (fun x : Space => a (z.1,x)) z.2‖ ≤ B) :
    let W (i : Fin (n+1) → Fin 3) := U (List.ofFn (fun j => axis (i j)))
    componentNorm (fun i : Fin (n+1) → Fin 3 => weakAcousticFluxFirstSlot i d a U) z ≤
      (((n:ℝ)+1)*(Real.sqrt 3*B))*‖familyKinetic W z‖ := by
  intro W
  let L (i : Fin 3) := directional (spatialDirection i) a
  let V (j : List Space) (w : SpaceTime) := ((U j).p w,(U j).q w)
  let J (i : Fin (n+1) → Fin 3) := V (List.ofFn (fun j => axis (i j)))
  have hJ : componentNorm J z ≤ ‖familyKinetic W z‖ := by
    rw [Real.norm_of_nonneg (componentNorm_nonneg _ _)]
    apply componentNorm_mono
    intro i
    change ‖((W i).p z,(W i).q z)‖ ≤ ‖(W i).kinetic z‖
    rw [Prod.norm_def,show ‖(W i).kinetic z‖ = (W i).kinetic z from
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact max_le ((W i).p_le_kinetic z) ((W i).q_le_kinetic z)
  have hx : HasFDerivAt (fun x : Space => a (z.1,x))
      ((fderiv ℝ a z).comp (inr ℝ ℝ Space)) z.2 :=
    ha.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hL (i : Fin 3) : ‖L i z‖ ≤ B := by
    have he : L i z = fderiv ℝ (fun x : Space => a (z.1,x)) z.2 (axis i) := by
      rw [hx.fderiv,comp_apply]
      rfl
    rw [he]
    exact ((fderiv ℝ (fun x : Space => a (z.1,x)) z.2).le_of_opNorm_le h (axis i)).trans_eq
      (by simp [axis,EuclideanSpace.norm_single])
  have hNorm : componentNorm L z ≤ Real.sqrt 3*B := by
    have hSquare : (∑ i : Fin 3, ‖L i z‖^2) ≤ 3*B^2 :=
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hL i) 2).trans_eq
        (by simp [nsmul_eq_mul])
    exact (Real.sqrt_le_sqrt hSquare).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq hB])
  have hFirst := ordered_weak_first_coefficient_bound (n := n) d L V z
  refine hFirst.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hNorm (by positivity)) hJ (componentNorm_nonneg _ _) (by positivity)

theorem weak_acoustic_flux_first_radial_bound {n : ℕ}
    (F : SpaceTime → (ℝ × Space) →L[ℝ] ℝ) (J : SpaceTime → (ℝ × Space) →L[ℝ] Space)
    (U : List Space → Variables ℝ) {z : SpaceTime}
    (hF : DifferentiableAt ℝ F z) (hJ : DifferentiableAt ℝ J z) {B : ℝ} (hB : 0 ≤ B)
    (hFc : ‖fderiv ℝ (fun x : Space => F (z.1,x)) z.2‖ ≤ B)
    (hJc : ‖fderiv ℝ (fun x : Space => J (z.1,x)) z.2‖ ≤ B) :
    let W (i : Fin (n+1) → Fin 3) := U (List.ofFn (fun j => axis (i j)))
    componentNorm (fun i : Fin (n+1) → Fin 3 => weakAcousticFluxGradientFirst i F U) z ≤
      (3*(((n:ℝ)+1)*(Real.sqrt 3*B)))*‖familyKinetic W z‖ ∧
    componentNorm (fun i : Fin (n+1) → Fin 3 => weakAcousticFluxDivergenceFirst i J U) z ≤
      (3*(((n:ℝ)+1)*(Real.sqrt 3*B)))*‖familyKinetic W z‖ := by
  intro W
  let C := (((n:ℝ)+1)*(Real.sqrt 3*B))*‖familyKinetic W z‖
  have hSum : (∑ _ : Fin 3, C) = (3*(((n:ℝ)+1)*(Real.sqrt 3*B)))*‖familyKinetic W z‖ := by
    simp only [C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  constructor
  · apply (componentNorm_sum_three_le
      (fun d (i : Fin (n+1) → Fin 3) w => weakAcousticFluxFirstSlot i d F U w • axis d) z).trans
    rw [← hSum]
    apply Finset.sum_le_sum
    intro d _
    refine (componentNorm_mono (v := fun i : Fin (n+1) → Fin 3 => weakAcousticFluxFirstSlot i d F U)
      fun i => ?_).trans (weakAcousticFluxFirstSlot_radialBound (n := n) d F U hF hB hFc)
    simp [norm_smul,axis]
  · apply (componentNorm_sum_three_le
      (fun d (i : Fin (n+1) → Fin 3) w => weakAcousticFluxFirstSlot i d J U w d) z).trans
    rw [← hSum]
    apply Finset.sum_le_sum
    intro d _
    exact (componentNorm_mono fun i => PiLp.norm_apply_le (weakAcousticFluxFirstSlot i d J U z) d).trans
      (weakAcousticFluxFirstSlot_radialBound (n := n) d J U hJ hB hJc)

end ChaplyginBlowup.Acoustic
