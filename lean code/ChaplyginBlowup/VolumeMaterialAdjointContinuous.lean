import ChaplyginBlowup.NormalisedMaterialGraphC1

/-! Reassemble a physical material-adjoint identity from its three scalar
components. Continuity of the actual velocity and divergence is enough
for the compact test integrals. -/

noncomputable section

open Set Finset MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Distributions

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8500000 in
theorem volume_materialAdjoint_of_scalar_tests_continuous {T : ℝ}
    {v r D : SpaceTime → Space} (hv : ContinuousOn v (slabInterior T))
    (hDiv : ContinuousOn (spatialDivergence v) (slabInterior T))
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
  have hTwice : ContinuousOn (fun y => 2*spatialDivergence v y) O := continuousOn_const.mul hDiv
  obtain ⟨hfd,hfs⟩ := materialTest_contDiffOne_support hv hTwice (ψ.contDiff.of_le (by simp)) ψ.tsupport_subset
  have hF (y : SpaceTime) : (2 * spatialDivergence v y) / 2 = spatialDivergence v y := by ring
  have hf : MemLp f 2 μ := by
    simp only [hF] at hfd hfs
    exact (hfd.memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hfs)).mono_measure Measure.restrict_le_self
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

end ChaplyginBlowup.Acoustic
