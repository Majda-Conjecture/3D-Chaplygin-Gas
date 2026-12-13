import ChaplyginBlowup.NormalisedInteriorTestGraph
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.LagrangianNormalisedTest
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.TimeSobolevWeak

/-! Recover the actual Bochner time derivative from the Eulerian material
equation by testing with tensor products pulled back by the inverse flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5500000 in
private theorem exists_normalisedTensorTest {T : ℝ}
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y U)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) U)
    (hOs : (slabInterior T : Set SpaceTime) ⊆ O) (hUs : (slabInterior T : Set SpaceTime) ⊆ U)
    (hXY : ∀ z ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (χ : 𝓓(timeInterior T,ℝ)) (φ : SpatialTest Space) :
    ∃ ψ : 𝓓(slabInterior T,Space), ∀ z ∈ (slabInterior T : Set SpaceTime),
      pullNormalised X ρ ψ z = χ z.1 • φ z.2 ∧
      pullNormalised X ρ (fun y => materialDerivative v (ψ : SpaceTime → Space) y +
        (γ y/2) • ψ y) z = deriv (χ : ℝ → ℝ) z.1 • φ z.2 := by
  let S := (slabInterior T : Set SpaceTime)
  let M (z : SpaceTime) := (Real.sqrt (lagrangianMass X ρ z))⁻¹
  let F (y : SpaceTime) := (M (flowLift Y y)*χ y.1) • φ (Y y)
  let L : Set SpaceTime := tsupport (χ : ℝ → ℝ) ×ˢ tsupport (φ : Space → Space)
  let K := flowLift X '' L
  have hL : L ⊆ S := fun z hz => ⟨χ.tsupport_subset hz.1,mem_univ _⟩
  have hK : IsCompact K :=
    (χ.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact).image_of_continuousOn
      ((continuous_fst.continuousOn.prodMk hX.continuousOn).mono (hL.trans hOs))
  have hKS : K ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hL hz).1,mem_univ _⟩
  have hSupp : Function.support F ⊆ K := by
    intro y hy
    have hχ : χ y.1 ≠ 0 := fun h => hy (by simp [F,h])
    have hφ : φ (Y y) ≠ 0 := fun h => hy (by simp [F,h])
    have hYS : y ∈ S := ⟨χ.tsupport_subset (subset_tsupport _ hχ),mem_univ _⟩
    refine ⟨flowLift Y y,?_,hYX y hYS⟩
    exact ⟨subset_tsupport _ hχ,subset_tsupport _ hφ⟩
  have hts : tsupport F ⊆ K := closure_minimal hSupp hK.isClosed
  have hFOn : ContDiffOn ℝ ∞ F S := by
    have hM : ContDiffOn ℝ ∞ M O := inverseSqrtMass_contDiffOn hO hX hρ hmap hw
    have hFY : ContDiffOn ℝ ∞ (flowLift Y) S :=
      contDiff_fst.contDiffOn.prodMk (hY.mono hUs)
    have hFYmap : MapsTo (flowLift Y) S O := fun y hy => hOs ⟨hy.1,mem_univ _⟩
    exact ((hM.comp hFY hFYmap).mul (χ.contDiff.comp contDiff_fst).contDiffOn).smul
      (φ.contDiff.comp_contDiffOn (hY.mono hUs))
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ S
    · exact hFOn.contDiffAt ((slabInterior T).isOpen.mem_nhds hy)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun he => hy (hKS (hts he))))
  let ψ : 𝓓(slabInterior T,Space) :=
    ⟨F,hF,HasCompactSupport.of_support_subset_isCompact hK hSupp,hts.trans hKS⟩
  have hPull : EqOn ((ψ : SpaceTime → Space) ∘ flowLift X)
      (fun z => (M z*χ z.1) • φ z.2) S := by
    intro z hz
    change (M (flowLift Y (flowLift X z))*χ z.1) • φ (flowLift Y (flowLift X z)).2 = _
    rw [hXY z hz]
  refine ⟨ψ,?_⟩
  rintro ⟨t,a⟩ hz
  have hm : Real.sqrt (lagrangianMass X ρ (t,a))*M (t,a) = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 (hw _ (hOs hz))).ne'
  have hD := inverseSqrtMass_tensorTest_derivative (slabInterior T).isOpen hU (hX.mono hOs) hv hρ
    ψ.contDiff.contDiffOn (hmap.mono_left hOs) (hflow.mono hOs) hMass hPull hz
    (hw _ (hOs hz)) (χ.contDiff.differentiable (by simp) t)
  refine ⟨?_,?_⟩
  · change Real.sqrt (lagrangianMass X ρ (t,a)) • ψ (flowLift X (t,a)) = χ t • φ a
    rw [show ψ (flowLift X (t,a)) = _ from hPull hz,smul_smul,← mul_assoc,hm,one_mul]
  · change Real.sqrt (lagrangianMass X ρ (t,a)) •
      (materialDerivative v (ψ : SpaceTime → Space) (flowLift X (t,a))+
        (γ (flowLift X (t,a))/2) • ψ (flowLift X (t,a))) = _
    rw [hD,smul_smul,← mul_assoc,hm,one_mul]

set_option maxHeartbeats 5900000 in
theorem normalisedGraph_of_weak_materialEquation {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y U) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hγ : ContDiffOn ℝ ∞ γ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) U)
    (hOs : (slabInterior T : Set SpaceTime) ⊆ O)
    (hUs : (slabInterior T : Set SpaceTime) ⊆ U)
    (hXY : ∀ z ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ (slabInterior T : Set SpaceTime), ρ y ≤ C)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) (hF : MemLp F 2 (slabMassMeasure T ρ))
    (u d : TimeL2 T SpatialL2)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), u t a = pullNormalised X ρ r (t,a))
    (hd : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), d t a = pullNormalised X ρ F (t,a))
    (hEq : ∀ ψ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y+(γ y/2) • ψ y⟫
        ∂slabMassMeasure T ρ)+(∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ) = 0) :
    WithLp.toLp 2 (u,d) ∈ H1 (E := SpatialL2) T := by
  apply mem_H1_of_weak_time_test hT u d
  intro χ
  let τ := timeMeasure T
  let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
  let e := deriv (χ : ℝ → ℝ)
  let Z := (∫ t, e t • u t ∂τ)+(∫ t, χ t • d t ∂τ)
  change Z = 0
  have he : Continuous e :=
    (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  have hIntU : Integrable (fun t => e t • u t) τ :=
    ((Lp.memLp u).integrable (by norm_num)).smul_of_top_right
      (he.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv)
  have hIntD : Integrable (fun t => χ t • d t) τ :=
    ((Lp.memLp d).integrable (by norm_num)).smul_of_top_right
      (χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport)
  apply ext_inner_right ℝ
  intro y
  refine (denseRange_spatialTestL2 (K := Space)).induction_on y
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro φ
  obtain ⟨ψ,hψ⟩ :=
    exists_normalisedTensorTest hO hU hX hY hv hρ hmap hflow hMass hOs hUs hXY hYX hw χ φ
  obtain ⟨hψm,hψdm,P,hP,hPd⟩ :=
    exists_normalisedPhysicalTestGraph_of_interior hT hO hU hX hv hρ hγ hmap hflow hMass hOs hUs hw hpres hC ψ
  let p := (P : Graph T SpatialL2).fst
  let dp := (P : Graph T SpatialL2).snd
  let y := spatialTestL2 φ
  have htI : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      ae_mono Measure.restrict_le_self (Measure.ae_ne volume T)] with t ht hne
    exact ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩
  have hPr : ∀ᵐ t ∂τ, p t = χ t • y := by
    filter_upwards [htI,hP] with t ht hp
    apply Lp.ext
    filter_upwards [hp,spatialTestL2_ae φ,Lp.coeFn_smul (χ t) y] with a ha hb hc
    change (χ t • y : SpatialL2) a = χ t • y a at hc
    rw [ha,hc,show y a = φ a from hb,(hψ (t,a) ⟨ht,mem_univ _⟩).1]
  have hDPr : ∀ᵐ t ∂τ, dp t = e t • y := by
    filter_upwards [htI,hPd] with t ht hp
    apply Lp.ext
    filter_upwards [hp,spatialTestL2_ae φ,Lp.coeFn_smul (e t) y] with a ha hb hc
    change (e t • y : SpatialL2) a = e t • y a at hc
    rw [ha,hc,show y a = φ a from hb,(hψ (t,a) ⟨ht,mem_univ _⟩).2]
  have hSm : MeasurableSet (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen.measurableSet
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hWp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => hw z (hOs hz)
  have hI := normalised_slices_inner_eq hpres hWm hWp hr hψdm hu hPd
  have hJ := normalised_slices_inner_eq hpres hWm hWp hF hψm hd hP
  have h := hEq ψ
  rw [← hI,← hJ] at h
  let A := (innerSL ℝ (E := SpatialL2)).flip y
  rw [inner_zero_left]
  change A Z = 0
  rw [show Z = (∫ t, e t • u t ∂τ)+(∫ t, χ t • d t ∂τ) from rfl,
    map_add,← A.integral_comp_comm hIntU,← A.integral_comp_comm hIntD]
  rw [L2.inner_def (𝕜 := ℝ) u dp,L2.inner_def (𝕜 := ℝ) d p] at h
  refine (congrArg₂ (· + ·) ?_ ?_).trans h
  · apply integral_congr_ae
    filter_upwards [hDPr] with t ht
    rw [ht]
    change ⟪e t • u t,y⟫_ℝ = ⟪u t,e t • y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]
  · apply integral_congr_ae
    filter_upwards [hPr] with t ht
    rw [ht]
    change ⟪χ t • d t,y⟫_ℝ = ⟪d t,χ t • y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]

end ChaplyginBlowup.Acoustic
