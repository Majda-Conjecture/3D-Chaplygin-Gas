import ChaplyginBlowup.AcousticScalarAdjoint
import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.AcousticMassSourceSplits

/-! The continuous symmetric energy solution satisfies the original
distributional mass equation, including its off-shell source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private def acousticMassTestField (c φ : SpaceTime → ℝ) (z : SpaceTime) : AcousticFibre :=
  energyPairMap ((c z ^ 2)⁻¹ * φ z,0)

private theorem acousticMassTestField_support (c φ : SpaceTime → ℝ) :
    tsupport (acousticMassTestField c φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  have hh : φ z = 0 := Function.notMem_support.mp (fun h => hn (subset_tsupport _ h))
  exact hz (by
    simp only [acousticMassTestField,hh,mul_zero]
    exact energyPairMap.map_zero)

private theorem acousticMassTestField_derivative {c φ : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hφ : DifferentiableAt ℝ φ z) (h₀ : c z ≠ 0) (d : SpaceTime) :
    fderiv ℝ (acousticMassTestField c φ) z d =
      energyPairMap (fderiv ℝ (fun w => (c w ^ 2)⁻¹ * φ w) z d,0) := by
  let η := fun w => (c w ^ 2)⁻¹ * φ w
  have hη : DifferentiableAt ℝ η z := ((hc.pow 2).inv (pow_ne_zero _ h₀)).mul hφ
  let P := energyPairMap.comp (inl ℝ ℝ Space)
  have h := P.hasFDerivAt.comp z hη.hasFDerivAt
  change HasFDerivAt (acousticMassTestField c φ) _ z at h
  rw [h.fderiv]
  rfl

set_option maxHeartbeats 4000000 in
private theorem acoustic_mass_test_point {T : ℝ} (S : SymmetricSlabCoefficients T AcousticFibre)
    {c φ : SpaceTime → ℝ} {v : SpaceTime → Space} {Q : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    {z : SpaceTime} (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z)
    (hφ : DifferentiableAt ℝ φ z) (h₀ : c z ≠ 0)
    (hP : ∀ i, S.principal z.1 i = fun x => acousticPrincipal (axis i) (c (z.1,x)) (v (z.1,x)))
    (hQ : Q z = acousticLower (spatialDivergence v z) (spatialGradient c z) (velocityJacobian v z))
    (u f : AcousticFibre) :
    let p := (c z ^ 2)⁻¹ * u.fst
    let γ := spatialDivergence v z - materialDerivative v c z / c z
    ⟪u,fderiv ℝ (acousticMassTestField c φ) z (1,0)⟫ +
      ⟪u,S.physicalAdjointTest Q (acousticMassTestField c φ) z⟫ + ⟪f,acousticMassTestField c φ z⟫ =
      p * timePartial φ z - ⟪vectorFlux (c z) (v z) u.snd p,spatialGradient φ z⟫ +
        ((c z ^ 2)⁻¹ * f.fst + 2 * γ * p) * φ z := by
  intro p γ
  obtain ⟨t,x⟩ := z
  let η := fun w => (c w ^ 2)⁻¹ * φ w
  have hcX : DifferentiableAt ℝ (fun y : Space => c (t,y)) x :=
    hc.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hvX : DifferentiableAt ℝ (fun y : Space => v (t,y)) x :=
    hv.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hη : DifferentiableAt ℝ η (t,x) := ((hc.pow 2).inv (pow_ne_zero _ h₀)).mul hφ
  have hηX (i : Fin 3) :
      fderiv ℝ η (t,x) (0,axis i) = fderiv ℝ (fun y : Space => η (t,y)) x (axis i) := by
    have h := (hη.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    change fderiv ℝ (fun y : Space => η (t,y)) x = _ at h
    rw [h]
    rfl
  have hηD (i : Fin 3) :
      fderiv ℝ (fun w => (c w ^ 2)⁻¹ * φ w) (t,x) (0,axis i) =
        fderiv ℝ (fun y : Space => η (t,y)) x (axis i) := hηX i
  have hpair (w : AcousticFibre) (a : ℝ) : ⟪w,energyPairMap (a,0)⟫ = w.fst * a := by
    simp only [WithLp.prod_inner_apply,Real.inner_apply,energyPairMap,
      ContinuousLinearEquiv.coe_coe,WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.toLp_fst,WithLp.toLp_snd,WithLp.ofLp_fst,WithLp.ofLp_snd,inner_zero_right,add_zero] <;> rfl
  have hA : ⟪u,S.physicalAdjointTest Q (acousticMassTestField c φ) (t,x)⟫ =
      (⟪v (t,x),spatialGradient η (t,x)⟫ + 2 * spatialDivergence v (t,x) * η (t,x)) * u.fst -
        ⟪c (t,x) • spatialGradient η (t,x) + (2 * η (t,x)) • spatialGradient c (t,x),u.snd⟫ := by
    rw [SymmetricSlabCoefficients.physicalAdjointTest,inner_add_right,inner_neg_right,inner_sum,
      adjoint_inner_right,hQ,spatialGradient_slice hη,spatialGradient_slice hc]
    simp only [hP,inner_add_right,acousticMassTestField_derivative hc hφ h₀,hηD]
    exact acousticScalarAdjoint_pair hcX (hη.comp x (hasFDerivAt_prodMk_right t x).differentiableAt) hvX u
  rw [hA,acousticMassTestField_derivative hc hφ h₀,hpair]
  change _ + _ + ⟪f,energyPairMap (η (t,x),0)⟫ = _
  rw [hpair]
  have h := acousticScalarAdjoint_massRescaling (v := v) hc hφ h₀ u
  change u.fst * timePartial η (t,x) +
      (⟪v (t,x),spatialGradient η (t,x)⟫ + 2 * spatialDivergence v (t,x) * η (t,x)) * u.fst -
      ⟪c (t,x) • spatialGradient η (t,x) + (2 * η (t,x)) • spatialGradient c (t,x),u.snd⟫ =
    p * timePartial φ (t,x) - ⟪vectorFlux (c (t,x)) (v (t,x)) u.snd p,spatialGradient φ (t,x)⟫ +
      2 * γ * p * φ (t,x) at h
  change u.fst*timePartial η (t,x)+_+f.fst*η (t,x) = _
  have hF : f.fst*η (t,x) = (c (t,x)^2)⁻¹*f.fst*φ (t,x) := by
    dsimp only [η]
    ring
  rw [hF]
  linarith only [h]

/-- The actual spatial velocity Jacobian is jointly continuous under C¹ background regularity. -/
theorem velocityJacobian_continuousOn_of_contDiffOne {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 1 v O) : ContinuousOn (velocityJacobian v) O := by
  have h : ContinuousOn (fun z => (fderiv ℝ v z).comp (inr ℝ ℝ Space)) O :=
    (hv.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const
  apply h.congr
  rintro ⟨t,x⟩ hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

set_option maxHeartbeats 9300000 in
/-- The canonical mass equation in the original variables, as used in the
local energy estimate. All tests are compact inside the physical slab. -/
theorem acoustic_massBalance_of_symmetric_of_contDiffOne {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Ioo 0 T ×ˢ (univ : Set Space)))
    (hc₀ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), c z ≠ 0)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (hP : ∀ t i, S.principal t i = fun x => acousticPrincipal (axis i) (c (t,x)) (v (t,x)))
    {Q : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hQ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space),
      Q z = acousticLower (spatialDivergence v z) (spatialGradient c z) (velocityJacobian v z))
    (hQmem : ∀ t, MemLp (fun x => Q (t,x)) ∞ (volume : Measure Space))
    (hQL : ∀ t, S.lower t = spatialCoefficientL2 (hQmem t))
    {x : EnergySpace} {f u : TimeL2 T EnergySpace} (hu : S.IsWeakEvolution ⊤ x f u) :
    let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
    let U := e.symm u
    let F := e.symm f
    let p := fun z => (c z ^ 2)⁻¹ * (U z).fst
    let γ := fun z => spatialDivergence v z - materialDerivative v c z / c z
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (U z).snd (p z))
      (fun z => (c z ^ 2)⁻¹ * (F z).fst + 2 * γ z * p z) := by
  intro e U F p γ φ hφ hK hI
  let θ := acousticMassTestField c φ
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hθS : tsupport θ ⊆ tsupport φ := acousticMassTestField_support c φ
  have hθ : ContDiff ℝ 1 θ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ O
    · have hs : ContDiffAt ℝ 1 (fun w => (c w ^ 2)⁻¹ * φ w) z :=
        (((hc.contDiffAt (hO.mem_nhds hz)).pow 2).inv (pow_ne_zero _ (hc₀ z hz))).mul (hφ.contDiffAt.of_le (by simp))
      exact (energyPairMap.comp (inl ℝ ℝ Space)).contDiff.contDiffAt.comp z hs
    · have hn : z ∉ tsupport θ := fun h => hz ⟨hI (hθS h),trivial⟩
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hθK : HasCompactSupport θ := hK.of_isClosed_subset (isClosed_tsupport _) hθS
  have hθZ (t : ℝ) (ht : t ∉ Ioo 0 T) (a : Space) : θ (t,a) = 0 := by
    apply Function.notMem_support.mp
    exact fun h => ht (hI (hθS (subset_tsupport _ h)))
  have hGrad : ContinuousOn (spatialGradient c) O := by
    unfold spatialGradient
    exact (ContinuousLinearMap.continuous _).comp_continuousOn
      (hc.continuousOn_fderiv_of_isOpen hO le_rfl)
  have hJac := velocityJacobian_continuousOn_of_contDiffOne hO hv
  have hDiv : ContinuousOn (spatialDivergence v) O := by
    change ContinuousOn (fun z => ∑ i : Fin 3, velocityJacobian v z (axis i) i) O
    exact continuousOn_finsetSum _ (fun i _ =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn
        (hJac.clm_apply continuousOn_const))
  have hQc : ContinuousOn Q O := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (acousticLower_continuous hDiv.domRestrict hGrad.domRestrict hJac.domRestrict).congr ?_
    intro z
    exact (hQ z z.property).symm
  have contP (i : Fin 3) {a : SpaceTime → ℝ} {b : SpaceTime → Space}
      (ha : ContinuousOn a O) (hb : ContinuousOn b O) :
      ContinuousOn (fun z => acousticPrincipal (axis i) (a z) (b z)) O :=
    (((hb.inner (𝕜 := ℝ) continuousOn_const).neg).smul continuousOn_const).add (ha.smul continuousOn_const)
  have hPrincipal (i : Fin 3) :
      ContinuousOn (fun z : SpaceTime => S.principal z.1 i z.2) O := by
    refine (contP i hc.continuousOn hv.continuousOn).congr ?_
    intro z _
    change S.principal z.1 i z.2 = acousticPrincipal (axis i) (c z) (v z)
    rw [hP] <;> rfl
  have hDPrincipal (i : Fin 3) :
      ContinuousOn (fun z : SpaceTime => fderiv ℝ (S.principal z.1 i) z.2 (axis i)) O := by
    let a (z : SpaceTime) := ⟪spatialGradient c z,axis i⟫
    let b (z : SpaceTime) := velocityJacobian v z (axis i)
    have ha : ContinuousOn a O :=
      hGrad.inner (𝕜 := ℝ) continuousOn_const
    have hb : ContinuousOn b O :=
      hJac.clm_apply continuousOn_const
    refine (contP i ha hb).congr ?_
    intro z hz
    obtain ⟨t,a₀⟩ := z
    have hc' := (hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hv' := (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hcX := hc'.comp a₀ (hasFDerivAt_prodMk_right t a₀).differentiableAt
    have hvX := hv'.comp a₀ (hasFDerivAt_prodMk_right t a₀).differentiableAt
    change fderiv ℝ (S.principal t i) a₀ (axis i) = acousticPrincipal (axis i) (a (t,a₀)) (b (t,a₀))
    rw [hP]
    change fderiv ℝ (fun y => acousticPrincipal (axis i) ((c ∘ Prod.mk t) y)
      ((v ∘ Prod.mk t) y)) a₀ (axis i) = _
    rw [acousticPrincipal_fderiv (axis i) hcX hvX]
    dsimp only [a,b,velocityJacobian]
    rw [spatialGradient_slice hc',inner_gradient_left] <;> rfl
  let B₀ := S.physicalAdjointTest Q θ
  have hB₀On : ContinuousOn B₀ O := by
    have hDθ := hθ.continuous_fderiv (by simp)
    have hAdj : ContinuousOn (fun z => (Q z).adjoint) O :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hQc
    exact (continuousOn_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ =>
      ((hPrincipal i).clm_apply ((hDθ.clm_apply (continuous_const (y := ((0,axis i) : SpaceTime)))).continuousOn)).add
        ((hDPrincipal i).clm_apply hθ.continuous.continuousOn))).neg.add
      (hAdj.clm_apply hθ.continuous.continuousOn)
  have hB₀Supp : tsupport B₀ ⊆ tsupport θ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    have hzθ : θ z = 0 := Function.notMem_support.mp (fun h => hn (subset_tsupport _ h))
    exact hz (by simp [B₀,SymmetricSlabCoefficients.physicalAdjointTest,hzθ,
      fderiv_of_notMem_tsupport ℝ hn])
  have hB₀ : Continuous B₀ := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ O
    · exact (hB₀On z hz).continuousAt (hO.mem_nhds hz)
    · have hn : z ∉ tsupport B₀ := fun h => hz ⟨hI (hθS (hB₀Supp h)),trivial⟩
      exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hn).symm
  obtain ⟨hInt,hEq⟩ := SymmetricSlabCoefficients.IsWeakEvolution.test_physical_of_contDiffOne S hu hQmem hQL hθ hθK
    (hθZ T (fun h => lt_irrefl _ h.2)) (hθZ 0 (fun h => lt_irrefl _ h.1)) hB₀.aestronglyMeasurable
  let B := balanceTest p (fun z => vectorFlux (c z) (v z) (U z).snd (p z))
    (fun z => (c z ^ 2)⁻¹ * (F z).fst + 2 * γ z * p z) φ
  have hB (z : SpaceTime) : B z = ⟪U z,fderiv ℝ θ z (1,0)⟫ +
      ⟪U z,S.physicalAdjointTest Q θ z⟫ + ⟪F z,θ z⟫ := by
    by_cases hz : z ∈ O
    · symm
      exact acoustic_mass_test_point S
        ((hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
        ((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
        (hφ.differentiable (by simp) z) (hc₀ z hz) (hP z.1) (hQ z hz) (U z) (F z)
    · have hn : z ∉ tsupport φ := fun h => hz ⟨hI h,trivial⟩
      have hnθ : z ∉ tsupport θ := fun h => hn (hθS h)
      have hφZ : φ z = 0 := Function.notMem_support.mp (fun h => hn (subset_tsupport _ h))
      simp [B,balanceTest,hφZ,spatialGradient,timePartial,fderiv_of_notMem_tsupport ℝ hn,
        SymmetricSlabCoefficients.physicalAdjointTest,
        fderiv_of_notMem_tsupport ℝ hnθ,Function.notMem_support.mp (fun h => hnθ (subset_tsupport _ h))]
  have hZ (z : SpaceTime) (hz : z ∉ Prod.fst ⁻¹' Ioc 0 T) : B z = 0 := by
    have hh : z ∉ tsupport φ := fun h => hz ⟨(hI h).1,(hI h).2.le⟩
    have hφZ : φ z = 0 := Function.notMem_support.mp (fun h => hh (subset_tsupport _ h))
    simp [B,balanceTest,hφZ,spatialGradient,timePartial,fderiv_of_notMem_tsupport ℝ hh]
  have hIntB : Integrable B ((timeMeasure T).prod (volume : Measure Space)) :=
    hInt.congr (Eventually.of_forall fun z => (hB z).symm)
  have hEqB : (∫ z, B z ∂((timeMeasure T).prod (volume : Measure Space))) = 0 :=
    (integral_congr_ae (Eventually.of_forall hB)).trans hEq
  exact integral_zero_of_supported_slab hZ hIntB hEqB

theorem acoustic_massBalance_of_symmetric {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)))
    (hc₀ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), c z ≠ 0)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (hP : ∀ t i, S.principal t i = fun x => acousticPrincipal (axis i) (c (t,x)) (v (t,x)))
    {Q : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hQ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space),
      Q z = acousticLower (spatialDivergence v z) (spatialGradient c z) (velocityJacobian v z))
    (hQmem : ∀ t, MemLp (fun x => Q (t,x)) ∞ (volume : Measure Space))
    (hQL : ∀ t, S.lower t = spatialCoefficientL2 (hQmem t))
    {x : EnergySpace} {f u : TimeL2 T EnergySpace} (hu : S.IsWeakEvolution ⊤ x f u) :
    let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
    let U := e.symm u
    let F := e.symm f
    let p := fun z => (c z ^ 2)⁻¹ * (U z).fst
    let γ := fun z => spatialDivergence v z - materialDerivative v c z / c z
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (U z).snd (p z))
      (fun z => (c z ^ 2)⁻¹ * (F z).fst + 2 * γ z * p z) :=
  acoustic_massBalance_of_symmetric_of_contDiffOne hT (hc.of_le (by simp)) (hv.of_le (by simp))
    hc₀ S hP hQ hQmem hQL hu

end ChaplyginBlowup.Acoustic
