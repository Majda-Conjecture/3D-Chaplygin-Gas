import ChaplyginBlowup.NormalisedMaterialGraphC1
import ChaplyginBlowup.NormalisedInteriorTestGraph

/-! A compact physical test gives the true label-space time graph
using the actual particle and mass derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 12500000 in
theorem exists_normalisedPhysicalTestGraph_of_closedRates {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContinuousOn X (slabInterior T)) (hv : ContinuousOn v (slabInterior T))
    (hγ : ContinuousOn γ (slabInterior T))
    (hWcont : ContinuousOn (lagrangianMass X ρ) (slabInterior T))
    (hODE : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => X (s,a))
      (v (flowLift X (t,a))) (Icc 0 T) (t:ℝ))
    (hRate : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) (Icc 0 T) (t:ℝ))
    (hw : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ (slabInterior T : Set SpaceTime), ρ y ≤ C)
    (ψ : 𝓓(slabInterior T,Space)) :
    let ψd (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y+(γ y/2) • ψ y
    MemLp (ψ : SpaceTime → Space) 2 (slabMassMeasure T ρ) ∧
    MemLp ψd 2 (slabMassMeasure T ρ) ∧
    ∃ p : H10 (E := SpatialL2) T,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (p : Graph T SpatialL2).fst t x = pullNormalised X ρ ψ (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (p : Graph T SpatialL2).snd t x = pullNormalised X ρ ψd (t,x)) := by
  intro ψd
  have hSm : MeasurableSet (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen.measurableSet
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) := hWcont.aemeasurable hSm
  have hWp : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y := (ae_restrict_mem hSm).mono hw
  obtain ⟨hψdc,hψSup⟩ := materialTest_contDiffOne_support hv hγ (ψ.contDiff.of_le (by simp)) ψ.tsupport_subset
  have hψ := memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport
  have hψd := memLp_slabMass_of_compactSupport hC hψdc
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hψSup)
  have hLp {f : SpaceTime → Space} (hf : MemLp f 2 (slabMassMeasure T ρ)) :
      MemLp (pullNormalised X ρ f) 2 ((timeMeasure T).prod (volume : Measure Space)) :=
    (slabVolume_eq_prod T) ▸ (sqrtMassVelocity_energy hpres hWm hWp hf).1
  let K := Prod.fst '' tsupport (ψ : SpaceTime → Space)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_fst
  have hKt : K ⊆ Ioo 0 T := by
    rintro _ ⟨z,hz,rfl⟩
    exact (ψ.tsupport_subset hz).1
  have hVan (z : SpaceTime) (hz : z.1 ∉ K) : ψ z = 0 ∧ ψd z = 0 := by
    have hZ : z ∉ tsupport (ψ : SpaceTime → Space) := fun h => hz ⟨z,h,rfl⟩
    have hV : ψ z = 0 := Function.notMem_support.mp (fun h => hZ (subset_tsupport _ h))
    have hD : fderiv ℝ (ψ : SpaceTime → Space) z = 0 := by
      by_contra h
      exact hZ (support_fderiv_subset ℝ (f := (ψ : SpaceTime → Space)) h)
    exact ⟨hV,by simp only [ψd,materialDerivative,hV,hD,ContinuousLinearMap.zero_apply,smul_zero,add_zero]⟩
  have hCont {f : SpaceTime → Space} (hf : Continuous f) (hZ : ∀ z, z.1 ∉ K → f z = 0)
      (x : Space) : ContinuousOn (fun t => pullNormalised X ρ f (t,x)) (Icc 0 T) := by
    have hIn : ContinuousOn (pullNormalised X ρ f) (slabInterior T) :=
      (Real.continuous_sqrt.comp_continuousOn hWcont).smul
        (hf.comp_continuousOn (continuous_fst.continuousOn.prodMk hX))
    have ht : ContinuousOn (fun t => pullNormalised X ρ f (t,x)) (Ioo 0 T) :=
      hIn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht,mem_univ x⟩)
    intro t _
    by_cases hti : t ∈ Ioo 0 T
    · exact ((ht t hti).continuousAt (isOpen_Ioo.mem_nhds hti)).continuousWithinAt
    · have hn : t ∉ K := fun h => hti (hKt h)
      have he : (fun s => pullNormalised X ρ f (s,x)) =ᶠ[𝓝 t] fun _ => (0:Space) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with s hs
        rw [pullNormalised,hZ (flowLift X (s,x)) hs,smul_zero]
      exact ((continuousAt_congr he).mpr continuousAt_const).continuousWithinAt
  have hRates (x : Space) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => pullNormalised X ρ ψ (s,x)) (pullNormalised X ρ ψd (t,x)) t := by
    let y := (t,x)
    let z := flowLift X y
    let s := Real.sqrt (lagrangianMass X ρ y)
    have hs : 0 < s := Real.sqrt_pos.mpr (hw y ⟨ht,mem_univ x⟩)
    have hW := (hRate ⟨t,Ioo_subset_Icc_self ht⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have he : γ z*lagrangianMass X ρ y/(2*s) = γ z/2*s := by
      apply (div_eq_iff (by positivity : 2*s ≠ 0)).mpr
      change γ z*lagrangianMass X ρ y = (γ z/2*s)*(2*s)
      rw [← Real.sq_sqrt (hw y ⟨ht,mem_univ x⟩).le]
      change γ z*s^2 = _
      ring
    have hS : HasDerivAt (fun r => Real.sqrt (lagrangianMass X ρ (r,x))) (γ z/2*s) t := by
      rw [← he]
      exact hW.sqrt (hw y ⟨ht,mem_univ x⟩).ne'
    have hP := (hODE ⟨t,Ioo_subset_Icc_self ht⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hψ := (ψ.contDiff.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk hP)
    have h := hS.smul hψ
    change HasDerivAt (fun r => pullNormalised X ρ ψ (r,x))
      (s • materialDerivative v (ψ : SpaceTime → Space) z+(γ z/2*s) • ψ z) t at h
    convert h using 1 <;> try rfl
    simp only [ψd,pullNormalised,z,y,smul_add,smul_smul]
    rw [mul_comm]
  have hGraph := exists_l2Slice_H1_of_pointwise_time_derivative hT (hLp hψ) (hLp hψd)
    (hCont ψ.contDiff.continuous (fun z hz => (hVan z hz).1))
    (hCont hψdc (fun z hz => (hVan z hz).2))
    hRates
  rcases hGraph with ⟨p,hp₀,hp₁⟩
  have hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (p : Graph T SpatialL2).fst t x = pullNormalised X ρ ψ (t,x) := by
    filter_upwards [hp₀,l2Slice_ae (hLp hψ)] with t ht ha
    exact ht ▸ ha
  have hZero : ∀ᵐ t ∂timeMeasure T, t ∉ K → (p : Graph T SpatialL2).fst t = 0 := by
    filter_upwards [hRep] with t ht hKt'
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [ht] with x hx
    rw [hx,pullNormalised,(hVan (flowLift X (t,x)) hKt').1] <;> simp
  have h₀ : (0:ℝ) ∉ K := fun h => lt_irrefl _ (hKt h).1
  have h₁ : T ∉ K := fun h => lt_irrefl _ (hKt h).2
  have hCompact := H1_mem_H10_of_trace_zero hT p
    (timeTrace_zero_off_closed hT p hK.isClosed hZero (leftEndpoint hT.le) h₀)
    (timeTrace_zero_off_closed hT p hK.isClosed hZero (rightEndpoint hT.le) h₁)
  refine ⟨hψ,hψd,⟨(p : Graph T SpatialL2),hCompact⟩,hRep,?_⟩
  filter_upwards [hp₁,l2Slice_ae (hLp hψd)] with t ht ha
  exact ht ▸ ha

end ChaplyginBlowup.Acoustic
