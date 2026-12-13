import ChaplyginBlowup.SymmetricSlabWeakExistence
import ChaplyginBlowup.AcousticPhysicalTestPath
import ChaplyginBlowup.ProductL2Slices

/-! The adjoint identity from the Bochner energy evolution is the usual
spacetime testing identity with the physical coefficient fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K]

private theorem spatialCoefficientL2_adjoint_ae {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (u : HilbertSpatialL2 K) :
    (spatialCoefficientL2 hA).adjoint u =ᵐ[volume] fun x => (A x).adjoint (u x) := by
  let a := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := K) (F := K)
  have ha : MemLp (fun x => a (A x)) ∞ (volume : Measure Space) :=
    a.isometry.lipschitz.comp_memLp a.map_zero hA
  have he : (spatialCoefficientL2 hA).adjoint u = spatialCoefficientL2 ha u := by
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spatialCoefficientL2_ae hA v,spatialCoefficientL2_ae ha u] with x hv hu
    rw [hv,hu,adjoint_inner_right]
  rw [he]
  exact spatialCoefficientL2_ae ha u

theorem ae_eq_of_timeSlices {T : ℝ}
    {f g : SpaceTime → K} (hf : AEStronglyMeasurable f ((timeMeasure T).prod (volume : Measure Space)))
    (hg : AEStronglyMeasurable g ((timeMeasure T).prod (volume : Measure Space)))
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), f (t,x) = g (t,x)) :
    f =ᵐ[(timeMeasure T).prod volume] g := by
  refine hf.ae_eq_mk.trans (EventuallyEq.trans ?_ hg.ae_eq_mk.symm)
  apply (Measure.ae_prod_iff_ae_ae (hf.stronglyMeasurable_mk.measurableSet_eq_fun
    hg.stronglyMeasurable_mk)).2
  filter_upwards [h,Measure.ae_ae_eq_curry_of_prod hf.ae_eq_mk,
    Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk] with t ht hft hgt
  filter_upwards [ht,hft,hgt] with x hx hfx hgx
  exact hfx.symm.trans (hx.trans hgx)

variable [TopologicalSpace.SeparableSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem joint_representative_ae {T : ℝ} (u : TimeL2 T L²) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      u t x = ((productL2Slices (E := K) (μ := timeMeasure T) (ν := volume)).symm u) (t,x) := by
  let e := productL2Slices (E := K) (μ := timeMeasure T) (ν := (volume : Measure Space))
  have h := productL2Slices_ae (e.symm u)
  change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (e (e.symm u)) t x = (e.symm u) (t,x) at h
  rwa [e.apply_symm_apply] at h

theorem timeSlab_prod_eq_restrict (T : ℝ) :
    ((timeMeasure T).prod (volume : Measure Space)) =
      (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' Ioc 0 T) := by
  change ((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Space) =
    ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Prod.fst ⁻¹' Ioc 0 T)
  rw [show Prod.fst ⁻¹' Ioc 0 T = Ioc 0 T ×ˢ (univ : Set Space) by ext z; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]

theorem integral_zero_of_supported_slab {T : ℝ} {f : SpaceTime → ℝ}
    (hSupp : ∀ z, z.1 ∉ Ioc 0 T → f z = 0)
    (hI : Integrable f ((timeMeasure T).prod (volume : Measure Space)))
    (hEq : (∫ z, f z ∂((timeMeasure T).prod (volume : Measure Space))) = 0) :
    Integrable f volume ∧ (∫ z, f z) = 0 := by
  let K : Set SpaceTime := Prod.fst ⁻¹' Ioc 0 T
  have hm : ((timeMeasure T).prod (volume : Measure Space)) =
      (volume : Measure SpaceTime).restrict K := timeSlab_prod_eq_restrict T
  have hMeas : MeasurableSet K := measurableSet_Ioc.preimage measurable_fst
  have hind : K.indicator f = f := by
    funext z
    by_cases hz : z ∈ K
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz,hSupp z hz]
  rw [hm] at hI
  have hIntegrable : Integrable (K.indicator f) volume :=
    (integrable_indicator_iff hMeas).2 hI
  rw [hind] at hIntegrable
  rw [hm,← integral_indicator hMeas,hind] at hEq
  exact ⟨hIntegrable,hEq⟩

namespace SymmetricSlabCoefficients

variable {T : ℝ}

/-- The pointwise spatial adjoint test for an operator whose lower part
is the multiplication by Q. -/
def physicalAdjointTest (S : SymmetricSlabCoefficients T K)
    (Q : SpaceTime → K →L[ℝ] K) (φ : SpaceTime → K) (z : SpaceTime) : K :=
  -(∑ i : Fin 3, (S.principal z.1 i z.2 (fderiv ℝ φ z (0,axis i)) +
    (fderiv ℝ (S.principal z.1 i) z.2 (axis i)) (φ z))) + (Q z).adjoint (φ z)

set_option maxHeartbeats 5300000 in
private theorem onSobolevTest_physical_ae (S : SymmetricSlabCoefficients T K)
    {Q : SpaceTime → K →L[ℝ] K}
    (hQmem : ∀ t, MemLp (fun x => Q (t,x)) ∞ (volume : Measure Space))
    (hQ : ∀ t, S.lower t = spatialCoefficientL2 (hQmem t))
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : SpaceTime → K) {u : L²} {D : Fin 3 → L²}
    (hu : u =ᵐ[volume] fun x => f (t,x))
    (hD : ∀ i, (D i : Space → K) =ᵐ[volume] fun x => fderiv ℝ f (t,x) (0,axis i)) :
    S.onSobolevTest ⊤ t u D =ᵐ[volume] fun x => S.physicalAdjointTest Q f (t,x) := by
  rw [onSobolevTest,dif_pos ht,Submodule.starProjection_top,id_apply,hQ t]
  let A (i : Fin 3) := S.principalOperator t i (D i)
  let B (i : Fin 3) := S.differentiatedPrincipal t ht i u
  let C := (spatialCoefficientL2 (hQmem t)).adjoint u
  let M (i : Fin 3) := A i + B i
  let N := ∑ i, M i
  change (-(N : L²) + C : L²) =ᵐ[volume] fun x => S.physicalAdjointTest Q f (t,x)
  have hA (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
      A i x = S.principal t i x (D i x) := spatialCoefficientL2_ae (S.principalMemLp t i) (D i)
  have hB (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
      B i x = (fderiv ℝ (S.principal t i) x (axis i)) (u x) :=
    spatialCoefficientL2_ae _ u
  have hM (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), M i x = A i x + B i x :=
    Lp.coeFn_add (A i) (B i)
  filter_upwards [Lp.coeFn_add (-N) C,Lp.coeFn_neg N,Lp.coeFn_fun_finsetSum Finset.univ M,
    spatialCoefficientL2_adjoint_ae (hQmem t) u,ae_all_iff.mpr hA,ae_all_iff.mpr hB,
    ae_all_iff.mpr hM,ae_all_iff.mpr hD,hu] with x h₁ h₂ h₃ h₄ hAx hBx hMx hDx hUx
  change (-(N : L²) + C : L²) x = (-N) x + C x at h₁
  change (-N) x = -(N x) at h₂
  change N x = ∑ i, M i x at h₃
  change C x = (Q (t,x)).adjoint (u x) at h₄
  rw [h₁,h₂,h₃,h₄,hUx]
  simp only [physicalAdjointTest,hMx,hAx,hBx,hDx,hUx]

set_option maxHeartbeats 7800000 in
/-- Test a genuine solution with a compact C¹ physical field. No extra
time or spatial differentiability of the physical solution is assumed. -/
theorem IsWeakEvolution.test_physical_of_contDiffOne (S : SymmetricSlabCoefficients T K)
    {x : L²} {F y : TimeL2 T L²} (hY : S.IsWeakEvolution ⊤ x F y)
    {Q : SpaceTime → K →L[ℝ] K}
    (hQmem : ∀ t, MemLp (fun a => Q (t,a)) ∞ (volume : Measure Space))
    (hQ : ∀ t, S.lower t = spatialCoefficientL2 (hQmem t))
    {φ : SpaceTime → K} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ)
    (hφT : ∀ a : Space, φ (T,a) = 0) (hφ₀ : ∀ a : Space, φ (0,a) = 0)
    (hm : AEStronglyMeasurable (S.physicalAdjointTest Q φ) ((timeMeasure T).prod (volume : Measure Space))) :
    let e := productL2Slices (E := K) (μ := timeMeasure T) (ν := (volume : Measure Space))
    let Y := e.symm y
    let G := e.symm F
    let B := fun z => ⟪Y z,fderiv ℝ φ z (1,0)⟫ + ⟪Y z,S.physicalAdjointTest Q φ z⟫ + ⟪G z,φ z⟫
    Integrable B ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∫ z, B z ∂((timeMeasure T).prod (volume : Measure Space))) = 0 := by
  intro e Y G B
  obtain ⟨u,d,D,hUD,hD,hDS,hDC,hRep⟩ := exists_physicalTestPath_of_contDiffOne hφ hK
  have h₀ : u 0 = 0 := by
    apply Lp.ext
    filter_upwards [(hRep 0).1,Lp.coeFn_zero K 2 (volume : Measure Space)] with x h₁ h₂
    exact h₁.trans ((hφ₀ x).trans h₂.symm)
  have hT : u T = 0 := by
    apply Lp.ext
    filter_upwards [(hRep T).1,Lp.coeFn_zero K 2 (volume : Measure Space)] with x h₁ h₂
    exact h₁.trans ((hφT x).trans h₂.symm)
  have hC : ContinuousOn u (Icc 0 T) := fun t _ => (hUD t).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hEq⟩ := hY.2 u d D (fun t _ => hUD t) hD.continuousOn hT
    (fun _ _ => Submodule.mem_top) (fun t _ => hDS t) (fun i => (hDC i).continuousOn)
  have hEq' : ⟪y,continuousTimeL2 hD.continuousOn⟫ + ⟪y,a⟫ + ⟪F,continuousTimeL2 hC⟫ = 0 := by
    simpa only [h₀,inner_zero_right,add_zero] using hEq
  let U := e.symm (continuousTimeL2 hC)
  let V := e.symm (continuousTimeL2 hD.continuousOn)
  let Z := e.symm a
  let μ := (timeMeasure T).prod (volume : Measure Space)
  have hU : (U : SpaceTime → K) =ᵐ[μ] φ := by
    apply ae_eq_of_timeSlices (Lp.aestronglyMeasurable U) hφ.continuous.aestronglyMeasurable
    filter_upwards [joint_representative_ae (continuousTimeL2 hC),continuousTimeL2_ae hC] with t hJ ht
    rw [ht] at hJ
    filter_upwards [hJ,(hRep t).1] with x h₁ h₂
    exact h₁.symm.trans h₂
  have hV : (V : SpaceTime → K) =ᵐ[μ] fun z => fderiv ℝ φ z (1,0) := by
    apply ae_eq_of_timeSlices (Lp.aestronglyMeasurable V)
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
    filter_upwards [joint_representative_ae (continuousTimeL2 hD.continuousOn),
      continuousTimeL2_ae hD.continuousOn] with t hJ ht
    rw [ht] at hJ
    filter_upwards [hJ,(hRep t).2.1] with x h₁ h₂
    exact h₁.symm.trans h₂
  have hZ : (Z : SpaceTime → K) =ᵐ[μ] S.physicalAdjointTest Q φ := by
    apply ae_eq_of_timeSlices (Lp.aestronglyMeasurable Z) hm
    filter_upwards [joint_representative_ae a,ha,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with t hJ ht hI
    rw [ht] at hJ
    filter_upwards [hJ,S.onSobolevTest_physical_ae hQmem hQ (Ioc_subset_Icc_self hI) φ
      (hRep t).1 (hRep t).2.2] with x h₁ h₂
    exact h₁.symm.trans h₂
  have hp : B =ᵐ[μ] fun z => ⟪Y z,V z⟫ + ⟪Y z,Z z⟫ + ⟪G z,U z⟫ := by
    filter_upwards [hV,hU,hZ] with z hV' hU' hZ'
    simp only [B,hV',hU',hZ']
  have hIV := L2.integrable_inner (𝕜 := ℝ) Y V
  have hIZ := L2.integrable_inner (𝕜 := ℝ) Y Z
  have hIU := L2.integrable_inner (𝕜 := ℝ) G U
  refine ⟨((hIV.add hIZ).add hIU).congr hp.symm,?_⟩
  rw [integral_congr_ae hp]
  have hAdd₁ := integral_add (hIV.add hIZ) hIU
  have hAdd₂ := integral_add hIV hIZ
  simp only [Pi.add_apply] at hAdd₁ hAdd₂
  change (∫ z, ⟪Y z,V z⟫+⟪Y z,Z z⟫+⟪G z,U z⟫ ∂((timeMeasure T).prod volume)) = 0
  rw [hAdd₁,hAdd₂,← L2.inner_def,← L2.inner_def,← L2.inner_def]
  have hJ (u v : TimeL2 T L²) : ⟪e.symm u,e.symm v⟫ = ⟪u,v⟫ := e.symm.inner_map_map u v
  exact (by simpa only [Y,G,U,V,Z,hJ] using hEq')

theorem IsWeakEvolution.test_physical (S : SymmetricSlabCoefficients T K)
    {x : L²} {F y : TimeL2 T L²} (hY : S.IsWeakEvolution ⊤ x F y)
    {Q : SpaceTime → K →L[ℝ] K}
    (hQmem : ∀ t, MemLp (fun a => Q (t,a)) ∞ (volume : Measure Space))
    (hQ : ∀ t, S.lower t = spatialCoefficientL2 (hQmem t))
    {φ : SpaceTime → K} (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hφT : ∀ a : Space, φ (T,a) = 0) (hφ₀ : ∀ a : Space, φ (0,a) = 0)
    (hm : AEStronglyMeasurable (S.physicalAdjointTest Q φ) ((timeMeasure T).prod (volume : Measure Space))) :
    let e := productL2Slices (E := K) (μ := timeMeasure T) (ν := (volume : Measure Space))
    let Y := e.symm y
    let G := e.symm F
    let B := fun z => ⟪Y z,fderiv ℝ φ z (1,0)⟫ + ⟪Y z,S.physicalAdjointTest Q φ z⟫ + ⟪G z,φ z⟫
    Integrable B ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∫ z, B z ∂((timeMeasure T).prod (volume : Measure Space))) = 0 :=
  IsWeakEvolution.test_physical_of_contDiffOne S hY hQmem hQ (hφ.of_le (by simp)) hK hφT hφ₀ hm

end SymmetricSlabCoefficients

end ChaplyginBlowup
