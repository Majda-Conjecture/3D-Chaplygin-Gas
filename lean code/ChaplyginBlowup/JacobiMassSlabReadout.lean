import ChaplyginBlowup.JacobiCorrectedMaterialEquation
import ChaplyginBlowup.MassProjectionSoundSlab
import ChaplyginBlowup.AcousticVectorMaterialTest
import ChaplyginBlowup.JacobiRadialForcing

/-! Reading the multipliers and the two projections of (3.40) on physical time slices. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

theorem massField_adjoint_pointwise {T : ℝ} {ρ : SpaceTime → ℝ}
    {A : SpaceTime → Space →L[ℝ] Space} (hA : MemLp A ∞ (slabMassMeasure T ρ))
    (u : MassSlabL2 T ρ) :
    let M := operatorFieldOnL2 (slabMassMeasure T ρ) (hA.toLp A)
    ∀ᵐ y ∂slabMassMeasure T ρ, M.adjoint u y = (A y).adjoint (u y) := by
  intro M
  let μ := slabMassMeasure T ρ
  let B (y : SpaceTime) := (A y).adjoint
  have hB : MemLp B ∞ μ := adjoint.isometry.lipschitz.comp_memLp (map_zero adjoint) hA
  let N := operatorFieldOnL2 μ (hB.toLp B)
  have hN : ∀ᵐ y ∂μ, N u y = (A y).adjoint (u y) := by
    filter_upwards [operatorFieldOnL2_ae μ (hB.toLp B) u,hB.coeFn_toLp] with y ht he
    exact ht.trans (congrArg (fun L : Space →L[ℝ] Space => L (u y)) he)
  have heq : M.adjoint u = N u := by
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [operatorFieldOnL2_ae μ (hA.toLp A) z,hA.coeFn_toLp,hN] with y hz ha hu
    change ⟪u y, M z y⟫ = ⟪N u y,z y⟫
    rw [hu,adjoint_inner_left,show M z y = A y (z y) from hz.trans (congrArg (fun L : Space →L[ℝ] Space => L (z y)) ha)]
  rw [heq]
  exact hN

set_option maxHeartbeats 2800000 in
/-- A single linear identification with unweighted time-space L² respects both mass
projections. Thus the slab Sobolev bound applies to every occurrence of Q in (3.40). -/
theorem exists_massSlab_projection_readout {T k d : ℝ} {ρ : SpaceTime → ℝ} (hk : 0 < k)
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)) ∧
      ∀ x : Space, k ≤ ρ (t,x) ∧ ρ (t,x) ≤ d)
    (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (hQ : IsSliceSolenoidalProjection ρ Q) :
    ∃ N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2,
      (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) ∧
      ∀ f : MassSlabL2 T ρ, IsPhysicalSlabProjection ρ false (N f) (N (Q f)) ∧
        IsPhysicalSlabProjection ρ true (N f) (N (f-Q f)) := by
  let τ := timeMeasure T
  let ν : Measure Space := volume
  have hLo : ∀ᵐ y ∂slabVolume T, k ≤ ρ y :=
    (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)))).mono (fun y hy => ((hρ y.1 hy.1).2 y.2).1)
  have hCmp := slabVolume_le_massMeasure hk hLo
  rw [slabVolume_eq_prod] at hCmp
  have hac : τ.prod ν ≪ slabMassMeasure T ρ := Measure.absolutelyContinuous_of_le_smul hCmp
  obtain ⟨J,_,hJ⟩ := exists_L2_measureComparison (E := Space) (inv_nonneg.mpr hk.le) hCmp
  let S : JointL2 Space τ ν ≃ₗᵢ[ℝ] TimeL2 T SpatialL2 := productL2Slices
  let N := S.toLinearIsometry.toContinuousLinearMap.comp J
  have hN (f : MassSlabL2 T ρ) : ∀ᵐ t ∂τ, ∀ᵐ x ∂ν, N f t x = f (t,x) := by
    filter_upwards [productL2Slices_ae (J f),Measure.ae_ae_eq_curry_of_prod (hJ f)] with t h₁ h₂
    filter_upwards [h₁,h₂] with x h₁ h₂
    exact h₁.trans h₂
  refine ⟨N,hN,?_⟩
  intro f
  obtain ⟨g,hg,hEq,hGrad⟩ := hQ f
  have hg' : (fun y => (f-Q f) y) =ᵐ[τ.prod ν] g := by
    rw [← hEq]
    exact hac.ae_le hg.coeFn_toLp
  have he (gradient : Bool) :
      IsPhysicalSlabProjection ρ gradient (N f) (if gradient then N (f-Q f) else N (Q f)) := by
    filter_upwards [hGrad,ae_timeInterior T,hN f,hN (Q f),hN (f-Q f),
      Measure.ae_ae_eq_curry_of_prod hg',Measure.ae_ae_eq_curry_of_prod (hac.ae_le (Lp.coeFn_sub f (Q f)))]
        with t hG ht hf hq hdiff hrepr hsub
    let μ := massMeasure (fun x : Space => ρ (t,x))
    have hAC : μ ≪ ν := withDensity_absolutelyContinuous _ _
    obtain ⟨E,_,hE,_⟩ := exists_massProjection_fixedComparison (hρ t ht).1 hk
      (hk.le.trans (((hρ t ht).2 0).1.trans ((hρ t ht).2 0).2))
      (fun x => ((hρ t ht).2 x).1) (fun x => ((hρ t ht).2 x).2)
    obtain ⟨hft,hgt,hproj⟩ := hG
    have hinput : hft.toLp (fun x => f (t,x)) = E (N f t) := by
      apply Lp.ext
      filter_upwards [hft.coeFn_toLp,hAC.ae_le hf,hE (N f t)] with x hft hf he
      exact hft.trans (hf.symm.trans he.symm)
    have hcomp : E (N (f-Q f) t) = hgt.toLp (fun x => g (t,x)) := by
      apply Lp.ext
      filter_upwards [hE (N (f-Q f) t),hAC.ae_le hdiff,hAC.ae_le hrepr,hgt.coeFn_toLp] with x he hd hr hg
      exact he.trans (hd.trans (hr.trans hg.symm))
    have hsub' : E (N f t)-E (N (Q f) t) = E (N (f-Q f) t) := by
      rw [← map_sub]
      apply congrArg E
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (N f t) (N (Q f) t),hf,hq,hdiff,hsub] with x hs hf hq hd hr
      change (f-Q f) (t,x) = f (t,x)-Q f (t,x) at hr
      exact hs.trans (by simpa only [Pi.sub_apply,hf,hq,hd] using hr.symm)
    rw [hinput] at hproj
    refine ⟨E,hE,?_⟩
    cases gradient with
    | true => exact hcomp.trans hproj
    | false =>
      change E (N (Q f) t) = E (N f t)-projection μ (E (N f t))
      rw [← hproj,← hcomp,← hsub',sub_sub_cancel]
  exact ⟨he false,he true⟩

end ChaplyginBlowup.Acoustic
