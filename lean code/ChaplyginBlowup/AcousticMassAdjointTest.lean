import ChaplyginBlowup.NormalisedMaterialEquation

/-! The physical weak material identity after multiplying the test by
the actual mass density. The half-residual term is the same term
that occurs in the normalised Lagrangian time graph. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem materialDerivative_eq_coordinate_sum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : SpaceTime → Space) (f : SpaceTime → E) (y : SpaceTime) :
    materialDerivative v f y =
      directional (1,0) f y+∑ j : Fin 3, v y j • directional (0,axis j) f y := by
  let A := fderiv ℝ f y
  let B := A.comp (ContinuousLinearMap.inr ℝ ℝ Space)
  have hV : (∑ j : Fin 3, v y j • axis j) = v y := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v y)
  have hB : B (v y) = ∑ j : Fin 3, v y j • directional (0,axis j) f y := by
    calc
      B (v y) = B (∑ j : Fin 3, v y j • axis j) := congrArg B hV.symm
      _ = _ := by
        simp only [map_sum,map_smul,B,A,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,directional]
  have hAdd : ((1,v y) : SpaceTime) = (1,0)+(0,v y) := by simp
  change A (1,v y) = A (1,0)+_
  rw [hAdd,map_add]
  exact congrArg (fun b => A (1,0)+b) hB

set_option maxHeartbeats 8500000 in
theorem volume_materialAdjoint_of_scalar_tests {T : ℝ}
    {v r D : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hr : MemLp r 2 (slabVolume T)) (hD : MemLp D 2 (slabVolume T))
    (hScalar : ∀ i : Fin 3, ∀ φ : 𝓓(slabInterior T,ℝ),
      (∫ y, r y i*(materialDerivative v (φ : SpaceTime → ℝ) y+
        spatialDivergence v y*φ y) ∂slabVolume T)+
      (∫ y, D y i*φ y ∂slabVolume T) = 0)
    (ψ : 𝓓(slabInterior T,Space)) :
    (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y+
      spatialDivergence v y • ψ y⟫ ∂slabVolume T)+
      (∫ y, ⟪D y,ψ y⟫ ∂slabVolume T) = 0 := by
  let O := slabInterior T
  let μ := slabVolume T
  let f (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y+
    spatialDivergence v y • ψ y
  have hψ : MemLp (ψ : SpaceTime → Space) 2 μ :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure Measure.restrict_le_self
  have hDiv := spatialDivergence_contDiffOn O.isOpen hv
  have hTwice : ContDiffOn ℝ ∞ (fun y => 2*spatialDivergence v y) O :=
    contDiffOn_const.mul hDiv
  obtain ⟨hfd,hfK⟩ := halfResidualDerivative_test hv hTwice ψ
  have hF (y : SpaceTime) : (2 * spatialDivergence v y) / 2 = spatialDivergence v y := by ring
  have hf : MemLp f 2 μ := by
    simp only [hF] at hfd hfK
    exact (hfd.continuous.memLp_of_hasCompactSupport hfK).mono_measure Measure.restrict_le_self
  let P (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj (F : SpaceTime → Space) (hF : MemLp F 2 μ) (i : Fin 3) :
      MemLp (fun y => F y i) 2 μ := (P i).lipschitz.comp_memLp (P i).map_zero hF
  have hPair (u g : SpaceTime → Space) (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
      (∫ y, ⟪u y,g y⟫ ∂μ) = ∑ i : Fin 3, ∫ y, u y i*g y i ∂μ := by
    simp only [PiLp.inner_apply,Real.inner_apply]
    exact integral_finsetSum Finset.univ (fun i _ => (hproj u hu i).integrable_mul (hproj g hg i))
  have hEach (i : Fin 3) :
      (∫ y, r y i*f y i ∂μ)+(∫ y, D y i*ψ y i ∂μ) = 0 := by
    let g (y : SpaceTime) := P i (ψ y)
    have hSup : tsupport g ⊆ tsupport (ψ : SpaceTime → Space) := by
      apply closure_mono
      intro x hx
      change ψ x ≠ 0
      intro hz
      exact hx (show g x = 0 by simp only [g,hz,map_zero])
    let φ : 𝓓(slabInterior T,ℝ) := ⟨g,(P i).contDiff.comp ψ.contDiff,
      ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport g) hSup,hSup.trans ψ.tsupport_subset⟩
    have hco (y : SpaceTime) :
        materialDerivative v (φ : SpaceTime → ℝ) y = materialDerivative v (ψ : SpaceTime → Space) y i := by
      have hd := (P i).hasFDerivAt.comp y (ψ.contDiff.differentiable (by simp) y).hasFDerivAt
      change fderiv ℝ ((P i) ∘ (ψ : SpaceTime → Space)) y (1,v y) = _
      rw [hd.fderiv]
      rfl
    have hVal (y : SpaceTime) : φ y = ψ y i := rfl
    simpa only [μ,f,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hco,hVal] using hScalar i φ
  change (∫ y, ⟪r y,f y⟫ ∂μ)+(∫ y, ⟪D y,ψ y⟫ ∂μ) = 0
  rw [hPair r f hr hf,hPair D (ψ : SpaceTime → Space) hD hψ,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun i _ => hEach i)

private theorem integral_slabMass_inner {T : ℝ} {ρ : SpaceTime → ℝ}
    (hρ : AEMeasurable ρ (slabVolume T))
    (hPos : ∀ᵐ y ∂slabVolume T, 0 ≤ ρ y) (f g : SpaceTime → Space) :
    (∫ y, ⟪f y,g y⟫ ∂slabMassMeasure T ρ) =
      ∫ y, ⟪f y,ρ y • g y⟫ ∂slabVolume T := by
  rw [slabMassMeasure,integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hρ)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hPos] with y hy
  rw [Function.comp_apply,ENNReal.toReal_ofReal hy,real_inner_smul_right,smul_eq_mul]

set_option maxHeartbeats 6100000 in
theorem weak_materialEquation_slabMass_of_volumeAdjoint {T : ℝ}
    {v r D : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (slabInterior T))
    (hPos : ∀ y ∈ (slabInterior T : Set SpaceTime), 0 ≤ ρ y)
    (hMass : EqOn (materialDerivative v ρ)
      (fun y => (γ y-spatialDivergence v y)*ρ y) (slabInterior T))
    (hWeak : ∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (φ : SpaceTime → Space) y+
          spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪D y,φ y⟫ ∂slabVolume T) = 0)
    (ψ : 𝓓(slabInterior T,Space)) :
    (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y+γ y • ψ y⟫
        ∂slabMassMeasure T ρ)+
      (∫ y, ⟪D y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 := by
  let O := slabInterior T
  let f (y : SpaceTime) := ρ y • ψ y
  have hS : tsupport f ⊆ tsupport (ψ : SpaceTime → Space) :=
    tsupport_smul_subset_right ρ (ψ : SpaceTime → Space)
  have hC : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (O : Set SpaceTime)
    · exact (hρ.smul ψ.contDiff.contDiffOn).contDiffAt (O.isOpen.mem_nhds hy)
    · have hn : y ∉ tsupport (ψ : SpaceTime → Space) := fun h => hy (ψ.tsupport_subset h)
      apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ψ : SpaceTime → Space)).isOpen_compl.mem_nhds hn] with z hz
      by_contra hf
      exact hz (hS (subset_tsupport _ hf))
  let φ : 𝓓(slabInterior T,Space) := ⟨f,hC,
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport f) hS,hS.trans ψ.tsupport_subset⟩
  have hEq (y : SpaceTime) (hy : y ∈ (O : Set SpaceTime)) :
      materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y =
        ρ y • (materialDerivative v (ψ : SpaceTime → Space) y+γ y • ψ y) := by
    have hρd := (hρ.contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hψd := ψ.contDiff.differentiable (by simp) y
    have hd : materialDerivative v f y =
        ρ y • materialDerivative v (ψ : SpaceTime → Space) y+materialDerivative v ρ y • ψ y := by
      change fderiv ℝ (fun z : SpaceTime => ρ z • ψ z) y (1,v y) = _
      rw [fderiv_fun_smul hρd hψd,add_apply,smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rfl
    change materialDerivative v f y+spatialDivergence v y • (ρ y • ψ y) = _
    have hCoeff : (γ y-spatialDivergence v y)*ρ y+spatialDivergence v y*ρ y = ρ y*γ y := by ring
    rw [hd,hMass hy,add_assoc,smul_smul,← add_smul,hCoeff,smul_add,smul_smul]
  have hMem : ∀ᵐ y ∂slabVolume T, y ∈ (O : Set SpaceTime) :=
    ae_restrict_mem O.isOpen.measurableSet
  have hR : AEMeasurable ρ (slabVolume T) :=
    hρ.continuousOn.aemeasurable O.isOpen.measurableSet
  have hP : ∀ᵐ y ∂slabVolume T, 0 ≤ ρ y := hMem.mono hPos
  rw [integral_slabMass_inner hR hP,integral_slabMass_inner hR hP]
  have hw := hWeak φ
  rw [show (φ : SpaceTime → Space) = f from rfl] at hw
  refine (congrArg₂ (· + ·) ?_ rfl).trans hw
  apply integral_congr_ae
  filter_upwards [hMem] with y hy
  exact congrArg (fun x : Space => ⟪r y,x⟫) (hEq y hy).symm

set_option maxHeartbeats 3700000 in
private theorem split_materialResidual_integrals (μ : Measure SpaceTime)
    (r D ψ g d : SpaceTime → Space) (a : SpaceTime → ℝ)
    (hr : MemLp r 2 μ) (hD : MemLp D 2 μ) (hψ : MemLp ψ 2 μ) (hd : MemLp d 2 μ)
    (ha : MemLp a ⊤ μ) (hg : ∀ y, g y = d y+a y • ψ y)
    (h : (∫ y, ⟪r y,g y⟫ ∂μ)+(∫ y, ⟪D y,ψ y⟫ ∂μ) = 0) :
    (∫ y, ⟪r y,d y⟫ ∂μ)+(∫ y, ⟪D y+a y • r y,ψ y⟫ ∂μ) = 0 := by
  let A (y : SpaceTime) : ℝ := ⟪r y,d y⟫
  let B (y : SpaceTime) : ℝ := ⟪a y • r y,ψ y⟫
  let C (y : SpaceTime) : ℝ := ⟪D y,ψ y⟫
  have hA : Integrable A μ := integrable_inner_of_memLp hr hd
  have hB : Integrable B μ := integrable_inner_of_memLp (hr.smul ha) hψ
  have hC : Integrable C μ := integrable_inner_of_memLp hD hψ
  have hL : (∫ y, ⟪r y,g y⟫ ∂μ) = (∫ y, A y ∂μ)+(∫ y, B y ∂μ) := by
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_add hA hB)
    rw [hg y,inner_add_right]
    simp only [A,B,real_inner_smul_left,real_inner_smul_right]
  have hR : (∫ y, ⟪D y+a y • r y,ψ y⟫ ∂μ) = (∫ y, C y ∂μ)+(∫ y, B y ∂μ) := by
    simp only [inner_add_left]
    exact integral_add hC hB
  rw [hL] at h
  rw [hR]
  change (∫ y, A y ∂μ)+((∫ y, C y ∂μ)+(∫ y, B y ∂μ)) = 0
  rw [add_comm (∫ y, C y ∂μ),← add_assoc]
  exact h

set_option maxHeartbeats 6300000 in
theorem weak_materialEquation_halfResidual_of_volumeAdjoint {T C : ℝ}
    {v r D : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hγ : ContDiffOn ℝ ∞ γ (slabInterior T))
    (hγb : MemLp γ ⊤ (slabMassMeasure T ρ))
    (hρ : ContDiffOn ℝ ∞ ρ (slabInterior T))
    (hPos : ∀ y ∈ (slabInterior T : Set SpaceTime), 0 ≤ ρ y)
    (hC : ∀ y ∈ (slabInterior T : Set SpaceTime), ρ y ≤ C)
    (hMass : EqOn (materialDerivative v ρ)
      (fun y => (γ y-spatialDivergence v y)*ρ y) (slabInterior T))
    (hr : MemLp r 2 (slabMassMeasure T ρ)) (hD : MemLp D 2 (slabMassMeasure T ρ))
    (hWeak : ∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (φ : SpaceTime → Space) y+
          spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪D y,φ y⟫ ∂slabVolume T) = 0)
    (ψ : 𝓓(slabInterior T,Space)) :
    (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y+(γ y/2) • ψ y⟫
        ∂slabMassMeasure T ρ)+
      (∫ y, ⟪D y+(γ y/2) • r y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 := by
  let μ := slabMassMeasure T ρ
  let a (y : SpaceTime) := γ y/2
  let dψ (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y+a y • ψ y
  have hA : MemLp a ⊤ μ := by
    simpa only [a,div_eq_mul_inv,mul_comm] using hγb.const_mul ((2:ℝ)⁻¹)
  let φ : SpaceTime → Space := ψ
  let g (y : SpaceTime) := materialDerivative v φ y+γ y • φ y
  have hΨ : MemLp φ 2 μ :=
    memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport
  have hReg := halfResidualDerivative_test hv hγ ψ
  rcases hReg with ⟨hCψ,hKψ⟩
  have hDψ : MemLp dψ 2 μ := memLp_slabMass_of_compactSupport hC hCψ.continuous hKψ
  have hSum (y : SpaceTime) : g y = dψ y+a y • φ y := by
    dsimp only [g,dψ,a,φ]
    rw [add_assoc,← add_smul,show γ y/2+γ y/2=γ y by ring]
  have hE := weak_materialEquation_slabMass_of_volumeAdjoint hρ hPos hMass hWeak ψ
  exact split_materialResidual_integrals μ r D φ g dψ a hr hD hΨ hDψ hA hSum hE

end ChaplyginBlowup.Acoustic
