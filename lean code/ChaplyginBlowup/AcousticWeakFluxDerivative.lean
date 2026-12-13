import ChaplyginBlowup.AcousticWeakSpatialBalance

/-! The first weak spatial derivative of the original acoustic system
has the same principal flux and the explicit coefficient commutators. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem IsSlabWeakSpatialDerivative.zero (I : Set ℝ) (e : Space) :
    IsSlabWeakSpatialDerivative I e 0 0 := by
  refine ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,?_⟩
  intro φ hφ hK hS
  simp only [Pi.zero_apply,zero_mul,integral_zero,neg_zero]

theorem IsSlabWeakSpatialDerivative.add {I : Set ℝ} {e : Space} {u u' w w' : SpaceTime → ℝ}
    (hu : IsSlabWeakSpatialDerivative I e u u') (hw : IsSlabWeakSpatialDerivative I e w w') :
    IsSlabWeakSpatialDerivative I e (u+w) (u'+w') := by
  refine ⟨hu.value_local.add hw.value_local,hu.derivative_local.add hw.derivative_local,?_⟩
  intro φ hφ hK hS
  let f := directional (0,e) φ
  have hf : Continuous f :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hfK : HasCompactSupport f := hK.fderiv_apply ℝ (0,e)
  have hfS : tsupport f ⊆ Prod.fst ⁻¹' I := (tsupport_fderiv_apply_subset ℝ (0,e)).trans hS
  have huI := hu.integrable_test hφ.continuous hK hS
  have hwI := hw.integrable_test hφ.continuous hK hS
  have huD := hu.integrable_test hf hfK hfS
  have hwD := hw.integrable_test hf hfK hfS
  have hLeft : (∫ z, u' z*φ z+w' z*φ z) = (∫ z, u' z*φ z)+(∫ z, w' z*φ z) :=
    integral_add huI.2 hwI.2
  have hRight : (∫ z, u z*f z+w z*f z) = (∫ z, u z*f z)+(∫ z, w z*f z) :=
    integral_add huD.1 hwD.1
  change (∫ z, (u' z+w' z)*φ z) = -(∫ z, (u z+w z)*f z)
  simp only [add_mul]
  rw [hLeft,hRight,hu.test_eq φ hφ hK hS,hw.test_eq φ hφ hK hS]
  change -(∫ z, u z*f z)+ -(∫ z, w z*f z) = -((∫ z, u z*f z)+(∫ z,w z*f z))
  ring

theorem IsSlabWeakSpatialDerivative.neg {I : Set ℝ} {e : Space} {u u' : SpaceTime → ℝ}
    (hu : IsSlabWeakSpatialDerivative I e u u') :
    IsSlabWeakSpatialDerivative I e (-u) (-u') := by
  refine ⟨hu.value_local.neg,hu.derivative_local.neg,?_⟩
  intro φ hφ hK hS
  simp only [Pi.neg_apply,neg_mul,integral_neg,hu.test_eq φ hφ hK hS]

theorem IsSlabWeakSpatialDerivative.sub {I : Set ℝ} {e : Space} {u u' w w' : SpaceTime → ℝ}
    (hu : IsSlabWeakSpatialDerivative I e u u') (hw : IsSlabWeakSpatialDerivative I e w w') :
    IsSlabWeakSpatialDerivative I e (u-w) (u'-w') := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

theorem weakSpatialDerivative_finsetSum {ι : Type*} (s : Finset ι)
    {I : Set ℝ} {e : Space} {u u' : ι → SpaceTime → ℝ}
    (h : ∀ i ∈ s, IsSlabWeakSpatialDerivative I e (u i) (u' i)) :
    IsSlabWeakSpatialDerivative I e (∑ i ∈ s, u i) (∑ i ∈ s, u' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsSlabWeakSpatialDerivative.zero I e
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 6800000 in
theorem weak_acoustic_spatialDerivative {I : Set ℝ} (hI : IsOpen I) {e : Space}
    {c p p' ψ ψ' G G' β β' : SpaceTime → ℝ} {v q q' : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' I)) (hc₀ : ∀ z ∈ Prod.fst ⁻¹' I, c z ≠ 0)
    (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' I))
    (hMass : WeakBalanceOn I p (fun z => vectorFlux (c z) (v z) (q z) (p z)) G)
    (hPotential : WeakBalanceOn I ψ 0 (fun z => scalarFlux (c z) (v z) (q z) (p z)+β z))
    (hp : IsSlabWeakSpatialDerivative I e p p') (hψ : IsSlabWeakSpatialDerivative I e ψ ψ')
    (hq : ∀ i : Fin 3, IsSlabWeakSpatialDerivative I e (fun z => q z i) (fun z => q' z i))
    (hG : IsSlabWeakSpatialDerivative I e G G') (hβ : IsSlabWeakSpatialDerivative I e β β') :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let c₃ (z : SpaceTime) := c z^3
    let dv (z : SpaceTime) : Space :=
      WithLp.toLp 2 (fun i => directional (0,e) (fun w => v w i) z)
    WeakBalanceOn I p' (fun z =>
      vectorFlux (c z) (v z) (q' z) (p' z)+
        directional (0,e) ρ z • q z-p z • dv z) G' ∧
    WeakBalanceOn I ψ' 0 (fun z =>
      scalarFlux (c z) (v z) (q' z) (p' z)+
        p z*directional (0,e) c₃ z-⟪dv z,q z⟫+β' z) := by
  intro ρ c₃ dv
  have hρ : ContDiffOn ℝ ∞ ρ (Prod.fst ⁻¹' I) := hc.inv hc₀
  have hV (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => v z i) (Prod.fst ⁻¹' I) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  refine ⟨hMass.spatialDerivative hp (fun i => ?_) hG,hPotential.spatialDerivative hψ
    (fun _ => IsSlabWeakSpatialDerivative.zero I e) ?_⟩
  · have hi := ((hq i).mul_smooth hI hρ).sub (hp.mul_smooth hI (hV i))
    convert hi using 1 <;> funext z <;>
      simp only [vectorFlux,ρ,dv,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      <;> ring
  · have hInner := weakSpatialDerivative_finsetSum (Finset.univ : Finset (Fin 3))
      (fun i _ => (hq i).mul_smooth hI (hV i))
    have hSrc := ((hp.mul_smooth hI (show ContDiffOn ℝ ∞ c₃ _ from hc.pow 3)).sub hInner).add hβ
    convert hSrc using 1 <;> funext z <;>
      simp [scalarFlux,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
        mul_comm,Finset.sum_add_distrib,c₃,dv] <;> ring

end ChaplyginBlowup.Acoustic
