import ChaplyginBlowup.AcousticFiniteDriveOnBackground
import ChaplyginBlowup.AcousticDriveClosedSlabBackground

/-! Time clamping preserves the coefficient bounds from the physical
interval. The solution is read back on the original background with its
original acoustic state, source and continuous energy trace. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem exists_acousticMassDrive_on_physical_slab {d D ν : ℝ}
    (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space),
        let τ := timeMeasure T
        let μ := τ.prod (volume : Measure Space)
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
        let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
        let P := massEstimateConstant
        ∀ (hc : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (c t)) (hv : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 1 c' (Icc 0 T ×ˢ (univ : Set Space)) →
        ContDiffOn ℝ 1 v' (Icc 0 T ×ˢ (univ : Set Space)) →
        (∀ᵐ t ∂τ, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        ∀ {c₀ : ℝ}, 0 < c₀ → (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {C₀ V Kc Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) → (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ V) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
        MemLp γ ⊤ μ → MemLp (velocitySkew v') ⊤ μ →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        ∀ B : ℝ → ℝ, AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ᵐ z ∂μ, 0 < ‖z.2‖ → ‖velocitySkew v' z‖ ≤ B ‖z.2‖ ∧ |γ z| ≤ B ‖z.2‖) →
        let L₁ := eLpNorm B 1 (volume.restrict (Ioi 0))
        L₁ ≤ ENNReal.ofReal δ → ENNReal.ofReal C*((4+2*ENNReal.ofReal P)*L₁) ≤ (2:ℝ≥0∞)⁻¹ →
        ∃ S : SlabEnergy T →L[ℝ] Trace T EnergySpace,
          ‖S‖ ≤ (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1) ∧
          (∀ g : SlabEnergy T, ∃ Z : AcousticDriveSolution T hT c' v'
            (fun z => c' z^2*(g z).fst) (fun z => (g z).snd), Z.energyTrace = S g) ∧
          (∀ J : SpaceTime → Space, MemLp J 2 μ → ∀ Z : AcousticDriveSolution T hT c' v' 0 J,
            localEnergy τ Z.state.size ≤ (ENNReal.ofReal (2*C)*ENNReal.ofReal P)*sourceNorm τ J) ∧
          ∀ (g : SlabEnergy T) (J : SpaceTime → Space), MemLp J 2 μ →
            ∀ Z : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(g z).fst) (fun z => (g z).snd+J z),
            (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤
              ENNReal.ofReal (2*C)*((1+ENNReal.ofReal P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖g‖ₑ+
                ENNReal.ofReal P*sourceNorm τ J) := by
  obtain ⟨δ,C,hδ,hC,hRun⟩ := exists_acousticMassDrive_on_finite_background hd hD hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT c v τ μ c' v' ρ γ P hc hv hCc hVc hSpatial c₀ hc₀ hMin C₀ V Kc Kv
    hC₀ hV hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hSmall hγ hΩ
    hRange hOdd B hMono hB hDt hDx hSkew L₁ hEnv hFeedback
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O : Set SpaceTime := Prod.fst ⁻¹' Ioo (0:ℝ) T
  let q (t : ℝ) : ℝ := projIcc 0 T hT.le t
  let Cext (t : ℝ) := c (q t)
  let Vext (t : ℝ) := v (q t)
  let cc : SpaceTime → ℝ := Function.uncurry Cext
  let vv : SpaceTime → Space := Function.uncurry Vext
  let γext (z : SpaceTime) := spatialDivergence vv z-materialDerivative vv cc z/cc z
  have hq (t : ℝ) : q t ∈ I := (projIcc 0 T hT.le t).property
  have hqEq (t : ℝ) (ht : t ∈ I) : q t = t := by
    change (projIcc 0 T hT.le t : ℝ) = t
    rw [projIcc_of_mem hT.le ht]
  have hcs (t : ℝ) (ht : t ∈ I) : Cext t = c t := congrArg c (hqEq t ht)
  have hvs (t : ℝ) (ht : t ∈ I) : Vext t = v t := congrArg v (hqEq t ht)
  have hClosedC : EqOn cc c' S := fun z hz => congrFun (hcs z.1 hz.1) z.2
  have hClosedV : EqOn vv v' S := fun z hz => congrFun (hvs z.1 hz.1) z.2
  have hOS : O ⊆ S := fun z hz => ⟨Ioo_subset_Icc_self hz,mem_univ _⟩
  have hCO := hClosedC.mono hOS
  have hVO := hClosedV.mono hOS
  have hOpen : IsOpen O := isOpen_Ioo.preimage continuous_fst
  have hcNear {z : SpaceTime} (hz : z ∈ O) : cc =ᶠ[𝓝 z] c' :=
    Filter.mem_of_superset (hOpen.mem_nhds hz) hCO
  have hvNear {z : SpaceTime} (hz : z ∈ O) : vv =ᶠ[𝓝 z] v' :=
    Filter.mem_of_superset (hOpen.mem_nhds hz) hVO
  have hGa : EqOn γext γ O := by
    intro z hz
    change spatialDivergence vv z - fderiv ℝ cc z (1,vv z) / cc z = _
    rw [spatialDivergence_congr hOpen hVO hz,(hcNear hz).fderiv_eq (𝕜 := ℝ),hVO hz,hCO hz]
    rfl
  have hOm : EqOn (velocitySkew vv) (velocitySkew v') O := by
    intro z hz
    have he : (fun x : Space => vv (z.1,x)) = fun x => v' (z.1,x) := hvs z.1 (hOS hz).1
    simp only [velocitySkew,velocityJacobian,he]
  have hInt : ∀ᵐ z ∂μ, z ∈ O := Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)
  have hGc : MemLp γext ⊤ μ := hγ.ae_eq (hInt.mono fun z hz => (hGa hz).symm)
  have hOc : MemLp (velocitySkew vv) ⊤ μ := hΩ.ae_eq (hInt.mono fun z hz => (hOm hz).symm)
  have hClip : Continuous (fun z : SpaceTime => (q z.1,z.2)) :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
  have hInto (z : SpaceTime) : (q z.1,z.2) ∈ S := ⟨hq _,mem_univ _⟩
  have hCC : Continuous cc := hCc.continuousOn.comp_continuous hClip hInto
  have hVC : Continuous vv := hVc.continuousOn.comp_continuous hClip hInto
  have hSc : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (Cext t) ∧ ContDiff ℝ ∞ (Vext t) := by
    filter_upwards [ae_timeInterior T,hSpatial] with t ht hs
    rw [hcs t (Ioo_subset_Icc_self ht),hvs t (Ioo_subset_Icc_self ht)]
    exact hs
  have hDt' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      |timePartial cc (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vv (t,x) (1,0)‖ ≤ B ‖x‖ := by
    have hz : (t,x) ∈ O := ht
    simpa only [timePartial,(hcNear hz).fderiv_eq (𝕜 := ℝ),(hvNear hz).fderiv_eq (𝕜 := ℝ)] using hDt t ht x
  have hSkew' : ∀ᵐ z ∂μ, 0 < ‖z.2‖ → ‖velocitySkew vv z‖ ≤ B ‖z.2‖ ∧ |γext z| ≤ B ‖z.2‖ := by
    filter_upwards [hInt,hSkew] with z hz he
    rwa [hOm hz,hGa hz]
  obtain ⟨A,hA,hSolve,hPure,hMixed⟩ :=
    hRun hT Cext Vext (fun t => hc _ (hq t)) (fun t => hv _ (hq t))
      (hCc.congr hClosedC) (hVc.congr hClosedV) hSc hCC.measurable hVC.measurable hc₀
      (fun t => hMin _ (hq t)) (fun t => hC₀ _ (hq t)) (fun t => hV _ (hq t))
      (fun t => hKc _ (hq t)) (fun t => hKv _ (hq t))
      (fun t ht s hs => by rw [hcs t ht,hcs s hs]; exact hLc t ht s hs)
      (fun t ht s hs => by rw [hvs t ht,hvs s hs]; exact hLv t ht s hs)
      (fun t ht s hs => by rw [hcs t ht,hcs s hs]; exact hLdc t ht s hs)
      (fun t ht s hs => by rw [hvs t ht,hvs s hs]; exact hLdv t ht s hs)
      (fun t => hSmall _ (hq t)) hGc hOc
      (fun t ht => by rw [hcs t ht,hvs t ht]; exact hRange t ht)
      (fun t ht => by rw [hvs t (Ioo_subset_Icc_self ht)]; exact hOdd t ht)
      B hMono hB hDt'
      (fun t ht => by rw [hcs t (Ioo_subset_Icc_self ht),hvs t (Ioo_subset_Icc_self ht)]; exact hDx t ht)
      hSkew' hEnv hFeedback
  have hcOpen (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : cc (t,x) = c' (t,x) := hCO ht
  have hvOpen (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : vv (t,x) = v' (t,x) := hVO ht
  have hForce (g : SlabEnergy T) : (fun z : SpaceTime => cc z^2*(g z).fst) =ᵐ[μ]
      fun z => c' z^2*(g z).fst :=
    hInt.mono fun z hz => congrArg (fun s : ℝ => s^2*(g z).fst) (hCO hz)
  refine ⟨A,hA,?_,?_,?_⟩
  · intro g
    obtain ⟨Z,hZ⟩ := hSolve g
    exact ⟨(Z.congr_background_on_openSlab hcOpen hvOpen).congr_rhs (hForce g) Filter.EventuallyEq.rfl,hZ⟩
  · intro J hJ Z
    exact hPure J hJ (Z.congr_background_on_openSlab (fun t ht x => (hcOpen t ht x).symm)
      (fun t ht x => (hvOpen t ht x).symm))
  · intro g J hJ Z
    let Z' := Z.congr_background_on_openSlab (fun t ht x => (hcOpen t ht x).symm)
      (fun t ht x => (hvOpen t ht x).symm)
    exact hMixed g J hJ (Z'.congr_rhs (hForce g).symm Filter.EventuallyEq.rfl)

end ChaplyginBlowup.Acoustic
