import ChaplyginBlowup.AcousticPotentialVectorPairing
import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.NewtonianPoisson

/-! Recover each scalar weak balance of the original physical momentum
equation while retaining the actual pressure and forcing. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
/-- A Cartesian momentum component of the original weak pair. The pressure
flux is the same (c^3p=cσ) appearing in the symmetric correction. -/
theorem IsWeakLinearMomentum.coordinate_weakBalance {T : ℝ}
    {c p : SpaceTime → ℝ} {v w F : SpaceTime → Space}
    (h : IsWeakLinearMomentum T c v F w p)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hw : MemLp w 2 (slabVolume T)) (hF : MemLp F 2 (slabVolume T))
    (hp : MemLp (fun z => c z^3*p z) 2 (slabVolume T)) (i : Fin 3) :
    WeakBalanceOn (Ioo 0 T) (fun z => w z i)
      (fun z => (c z^3*p z) • axis i-w z i • v z)
      (fun z => F z i-(velocityJacobian v z (w z)) i+spatialDivergence v z*w z i) := by
  intro ψ hψ hK hS
  let μ := slabVolume T
  let V (z : SpaceTime) := (c z^3*p z) • axis i-w z i • v z
  let b (z : SpaceTime) := F z i-(velocityJacobian v z (w z)) i+spatialDivergence v z*w z i
  let φ₀ (z : SpaceTime) := ψ z • axis i
  have hφ₀ : ContDiff ℝ ∞ φ₀ := hψ.smul contDiff_const
  have hφSupp : tsupport φ₀ ⊆ tsupport ψ := tsupport_smul_subset_left ψ (fun _ => axis i)
  have hSlab : tsupport ψ ⊆ (slabInterior T : Set SpaceTime) :=
    fun z hz => ⟨hS hz,mem_univ z.2⟩
  let φ : 𝓓(slabInterior T,Space) := ⟨φ₀,hφ₀,hK.isCompact.of_isClosed_subset
    (isClosed_tsupport _) hφSupp,hφSupp.trans hSlab⟩
  let L (z : SpaceTime) := ⟪w z,transportTest v φ z⟫_ℝ
  let R (z : SpaceTime) := ⟪velocityJacobian v z (w z)-F z,φ z⟫_ℝ+
    c z^3*p z*spatialDivergence (φ : SpaceTime → Space) z
  have hId : balanceTest (fun z => w z i) V b ψ = L-R := by
    funext z
    have hd := hψ.differentiable (by simp) z
    have hD : fderiv ℝ φ₀ z = (fderiv ℝ ψ z).smulRight (axis i) := by
      rw [fderiv_fun_smul hd (differentiableAt_const _)]
      simp
    have hTr : transportTest v φ z =
        (fderiv ℝ ψ z (1,v z)+spatialDivergence v z*ψ z) • axis i := by
      change (fderiv ℝ φ₀ z) (1,v z)+spatialDivergence v z • (ψ z • axis i) = _
      rw [hD,smulRight_apply,smul_smul,add_smul]
    have hDiv : spatialDivergence (φ : SpaceTime → Space) z = fderiv ℝ ψ z (0,axis i) := by
      change spatialDivergence (fun y => ψ y • (fun _ : SpaceTime => axis i) y) z = _
      rw [spatialDivergence_test_product hd (differentiableAt_const _)]
      simp [spatialDivergence,divergence]
    have hMat : fderiv ℝ ψ z (1,v z) =
        timePartial ψ z+⟪spatialGradient ψ z,v z⟫_ℝ := by
      rw [spatialGradient_inner hd]
      change _ = fderiv ℝ ψ z (1,0)+fderiv ℝ ψ z (0,v z)
      rw [← map_add]
      congr 1
      simp
    change w z i*timePartial ψ z-⟪V z,spatialGradient ψ z⟫_ℝ+b z*ψ z = _
    have hφz : φ z = ψ z • axis i := rfl
    simp only [Pi.sub_apply,L,R,b,V,hTr,hDiv,hMat,hφz,inner_sub_left,real_inner_smul_left,
      real_inner_smul_right,Newtonian.inner_axis]
    rw [← spatialGradient_inner hd,real_inner_comm (v z) (spatialGradient ψ z),
      real_inner_comm (axis i) (spatialGradient ψ z)]
    ring
  obtain ⟨hφ,hDiv,hTr⟩ := momentumTest_memLp_of_contDiffTwo hv hV hM φ
  have hL : Integrable L μ := integrable_inner_of_memLp hw hTr
  have hR : Integrable R μ :=
    (integrable_inner_of_memLp ((momentum_clm_memLp hM hw).sub hF) hφ).add (hp.integrable_mul hDiv)
  have hW := h φ
  change (∫ z, L z ∂μ) = ∫ z, R z ∂μ at hW
  have hInt : Integrable (L-R) μ := hL.sub hR
  have hZero : (∫ z, (L-R) z ∂μ) = 0 := by
    rw [integral_sub' hL hR,hW,sub_self]
  have hSupp : Function.support (balanceTest (fun z => w z i) V b ψ) ⊆ slabInterior T := by
    intro z hz
    by_contra hOutside
    have hn : z ∉ tsupport ψ := fun hs => hOutside (hSlab hs)
    have hψz := image_eq_zero_of_notMem_tsupport hn
    have hD := fderiv_of_notMem_tsupport ℝ hn
    exact (Function.mem_support.mp hz) (by simp [balanceTest,timePartial,spatialGradient,hψz,hD])
  rw [← hId] at hInt hZero
  refine ⟨(integrableOn_iff_integrable_of_support_subset hSupp).mp hInt,?_⟩
  let A := balanceTest (fun z => w z i) V b ψ
  have hm : MeasurableSet (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen.measurableSet
  have hSupport : (slabInterior T : Set SpaceTime).indicator A = A := by
    funext z
    by_cases hz : z ∈ (slabInterior T : Set SpaceTime)
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      exact (Function.notMem_support.mp (fun h => hz (hSupp h))).symm
  change (∫ z, A z) = 0
  simpa only [hSupport] using (integral_indicator (f := A) hm).trans hZero

end ChaplyginBlowup.Acoustic
