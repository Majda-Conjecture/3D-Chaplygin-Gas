import ChaplyginBlowup.AcousticDriveLinearTraceReflection
import ChaplyginBlowup.AcousticZeroDriveFromCombinedEnergy
import ChaplyginBlowup.ClosedSlabParity
import ChaplyginBlowup.AcousticOriginalResidualIdentity
import ChaplyginBlowup.AcousticFiniteDriveFromClosedCoefficients
import ChaplyginBlowup.JacobiFiniteMaterialCoefficientFormulas
import ChaplyginBlowup.AcousticSkewCoefficientPath
import ChaplyginBlowup.CoupledEnergyInverse
import ChaplyginBlowup.CoupledInverseThreshold
import ChaplyginBlowup.JacobiOrdinaryFamily

/-! The density-form inverse on the actual finite-regularity physical slab. The smallness
threshold is common to the acoustic problem, the density projection and
the coupling to the actual ordinary Jacobi solution family. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic TimeSobolev Helmholtz

set_option maxHeartbeats 29000000 in
theorem exists_coupledEnergyInverse_on_physical_slab_withDensity_and_reflection
    {d D ν Cinv κ₀ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) {κ : ℝ} (_hEffective : κ₀ ≤ κ) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let Ω := velocitySkew v'
        let A (z : SpaceTime) := velocityJacobian v' z+velocityJacobian v' z -
          (γ z/2) • (1:Space →L[ℝ] Space) - (γ z/2) • (1:Space →L[ℝ] Space)
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ z, 0 < c' z) →
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) → (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ V₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        let C₀' := ENNReal.ofReal (2*C)*(1+ENNReal.ofReal P)
        let A₀ := ENNReal.ofReal P*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
        let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
        let K₀ := 2*(1+w*C₀')
        let Jcap := ENNReal.ofReal (Cinv/κ)
        let R := (ENNReal.ofReal T)^(1/2:ℝ)
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g)
          (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
          ‖Q‖ ≤ 2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀) ∧
          (∀ q : V, ‖(J q).kinematics.Dξ‖ ≤ (ell/κ)*‖q‖ ∧
            ‖(J q).kinematics.ξ‖ ≤ ell*‖(J q).kinematics.Dξ‖) ∧
          (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[μ] fun z => (f z).snd) ∧
          (∀ (_hcEven : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, c t (-x) = c t x) (f : F),
            soundTraceReflection T (G f) = G (soundSlabReflection T f)) ∧
          ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
            let E := jointEnergyTrace hT.le (G f)
            IsWeakChaplyginPair T c' v' (fun z => (f z).fst) (fun z => (f z).snd)
              (fun z => (E z).fst) (fun z => (E z).snd) ∧
            ∃ Y : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(f z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ f) (J (Q f)).velocity),
              (Q f : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
              (E : SpaceTime → AcousticFibre) =ᵐ[σ]
                (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
              let Df := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
              ‖Q f‖ₑ ≤ K₀*Df ∧
              ∃ ξ dξ : TimeL2 T SpatialL2,
                Nonempty (PhysicalJacobiKinematics X v' ρ ξ dξ (J (Q f)).velocity) ∧
                ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*Df ∧
                (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
                  (C₀'*(1+A₀*Jcap*(1+ENNReal.ofReal Cinv)*K₀))*R*Df := by
  obtain ⟨δ,C,hδ,hC,hAcoustic⟩ := exists_acousticMassDrive_on_physical_slab hd hD hν hSubsonic
  let P := massEstimateConstant
  let H := (2:ℝ≥0∞)^((2:ℝ)⁻¹)
  let w := (ENNReal.ofReal (d⁻¹))^(1/2:ℝ)*H
  let Csound := ENNReal.ofReal (2*C)*ENNReal.ofReal P
  let C₁ := Csound*(H*(ENNReal.ofReal ((D⁻¹)⁻¹))^((2:ℝ)⁻¹))
  let Kcoup := w*C₁*ENNReal.ofReal (Cinv/κ₀)*(1+ENNReal.ofReal Cinv)
  have hKcoup : Kcoup ≠ ⊤ := by dsimp only [Kcoup,C₁,Csound,w,H]; finiteness
  obtain ⟨ε,hε,hThreshold⟩ :=
    exists_radial_inverse_threshold_with_density hδ hC.le massEstimateConstant_pos.le hc₀ hKcoup
  refine ⟨ε,C,hε,hC,?_⟩
  intro T hT κ hEffective c v X Y O U a b c' v' ρ γ Ω A τ σ μ F V P' I hCs' hVs' hSpatial hCm hVm hPos hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax
    K M Kd B hBm hMono hB hDt hDx hDensity hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀ C₀' A₀ w' K₀ Jcap R
  have hκ : 0 < κ := hκ₀.trans_le hEffective
  have hR : eLpNorm B 1 r ≤ n := le_add_of_nonneg_right (by positivity)
  obtain ⟨hn₁,hL₁,_,hAbs,hCoupling⟩ := hThreshold n (eLpNorm B 1 r) hR hn
  have hInvCost : ENNReal.ofReal (Cinv/κ) ≤ ENNReal.ofReal (Cinv/κ₀) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hInv.le hκ₀ hEffective)
  have hCouplingEffective : (w*C₁*ENNReal.ofReal (Cinv/κ)*(1+ENNReal.ofReal Cinv))*n^2 ≤ (2:ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hInvCost) le_rfl) le_rfl).trans hCoupling
  have hHalf (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun x => ρ (t,x)) x| ≤ 1/2 :=
    (hDensity t).mono fun _ h => h.trans annularDensityThreshold_le_half
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  let W := Ioo 0 T ×ˢ (univ : Set Space)
  have hWI : W ⊆ I := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hWU : W ⊆ U := hWI.trans hIU
  have hCs := hCs'.mono hWU
  have hVs := hVs'.mono hWU
  have hWm : MeasurableSet W := measurableSet_Ioo.prod MeasurableSet.univ
  have hWo : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hWae : ∀ᵐ z ∂σ, z ∈ W := by
    rw [← hσ]
    exact ae_restrict_mem hWm
  have hWvol : ∀ᵐ z ∂slabVolume T, z ∈ W := hσ.symm ▸ hWae
  have hρs' : ContDiffOn ℝ 2 ρ U := hCs'.inv fun z _ => (hPos z).ne'
  have hρs : ContDiffOn ℝ 2 ρ W := hρs'.mono hWU
  have hΓb : ∀ᵐ z ∂σ, |γ z| ≤ Kγ := hWae.mono fun z hz => by
    have ht := Ioo_subset_Icc_self hz.1
    have h := hγmax z.1 ht (Y z)
    change |γ (z.1,X (z.1,Y z))| ≤ Kγ at h
    rw [(hInvXY z.1 ht z.2).1] at h
    exact h
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hM : 0 ≤ M := add_nonneg hK hKγ
  have hBdd : ∀ᵐ z ∂σ,
      ‖velocityJacobian v' z‖ ≤ M ∧ ‖A z‖ ≤ M ∧ ‖Ω z‖ ≤ K := by
    filter_upwards [hΓb,hWae] with z hz hw
    have hD : ‖velocityJacobian v' z‖ ≤ (Kv:ℝ) := hKv z.1 (hWI hw).1 z.2
    have h₂ : 2*‖velocityJacobian v' z‖ ≤ K := mul_le_mul_of_nonneg_left hD zero_le_two
    refine ⟨?_,(coupledVelocityCoefficient_norm_le v' γ z).trans (add_le_add h₂ hz),
      (velocitySkew_norm v' z).trans h₂⟩
    change ‖velocityJacobian v' z‖ ≤ 2*(Kv:ℝ)+Kγ
    linarith only [hD,hKγ,show 0 ≤ (Kv:ℝ) by positivity]
  have hΓc : ContDiffOn ℝ 1 γ W :=
    relativeMassResidual_contDiffOn_one_of_two hWo hρs hVs (fun z _ => (inv_pos.mpr (hPos z)).ne')
  have hΓeq : γ =ᵐ[σ] (fun z => spatialDivergence v' z-materialDerivative v' c' z/c' z) := by
    filter_upwards [hWae] with z hz
    exact relativeMassResidual_inv_sound
      ((hCs.contDiffAt (hWo.mem_nhds hz)).differentiableAt (by norm_num)) (hPos z).ne'
  have hDvC := velocityJacobian_contDiffOn_one_of_two hWo hVs
  have hDvm : AEStronglyMeasurable (velocityJacobian v') σ := by
    rw [← hσ]
    exact hDvC.continuousOn.aestronglyMeasurable hWm
  have hAm : AEStronglyMeasurable A σ := by
    rw [← hσ]
    have hHalfGamma : ContDiffOn ℝ 1
        (fun z => (γ z/2) • (1 : Space →L[ℝ] Space)) W :=
      (hΓc.div_const 2).smul contDiffOn_const
    exact (((hDvC.add hDvC).sub hHalfGamma).sub hHalfGamma).continuousOn.aestronglyMeasurable hWm
  have hΩm : AEStronglyMeasurable Ω σ := by
    rw [← hσ]
    exact (velocitySkew_contDiffOn_one_of_contDiffTwo hWo hVs).continuousOn.aestronglyMeasurable hWm
  have hΓm : AEStronglyMeasurable γ σ := by
    rw [← hσ]
    exact hΓc.continuousOn.aestronglyMeasurable hWm
  have hA : MemLp A ⊤ σ := memLp_top_of_bound hAm M (hBdd.mono fun _ h => h.2.1)
  have hΩ : MemLp Ω ⊤ σ := memLp_top_of_bound hΩm K (hBdd.mono fun _ h => h.2.2)
  have hΓ : MemLp γ ⊤ σ := memLp_top_of_bound hΓm Kγ
    (hΓb.mono fun _ h => (Real.norm_eq_abs _).trans_le h)
  have hΓ' : MemLp (fun z => spatialDivergence v' z-materialDerivative v' c' z/c' z) ⊤ σ :=
    hΓ.ae_eq hΓeq
  have hDv : MemLp (velocityJacobian v') ⊤ (slabVolume T) := by
    rw [hσ]
    exact memLp_top_of_bound hDvm M (hBdd.mono fun _ h => h.1)
  have hV : MemLp v' ⊤ (slabVolume T) :=
    memLp_top_of_bound hVm.aestronglyMeasurable V₀ (hWvol.mono fun z hz => hV₀ z.1 (hWI hz).1 z.2)
  have hC₃ : MemLp (fun z => c' z^3) ⊤ (slabVolume T) := by
    apply memLp_top_of_bound (hCm.pow_const 3).aestronglyMeasurable ((C₀:ℝ)^3)
    filter_upwards [hWvol] with z hw
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ z.1 (hWI hw).1 z.2) 3
  have hSoundEnv : ∀ᵐ z ∂σ, 0 < ‖z.2‖ →
      ‖Ω z‖ ≤ B ‖z.2‖ ∧ |spatialDivergence v' z-materialDerivative v' c' z/c' z| ≤ B ‖z.2‖ := by
    filter_upwards [hΓeq,hEnv] with z hz h hr
    rw [← hz]
    refine ⟨(velocitySkew_norm v' z).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (h hr)),?_⟩
    exact (le_add_of_nonneg_left (mul_nonneg zero_le_two (norm_nonneg _))).trans (h hr)
  have hIae : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hc₁ : ContDiffOn ℝ 1 c' I := (hCs'.of_le (by norm_num)).mono hIU
  have hv₁ : ContDiffOn ℝ 1 v' I := (hVs'.of_le (by norm_num)).mono hIU
  obtain ⟨S,hSN,hSolve,hPure,hMixed⟩ := hAcoustic hT c v (fun t ht => (hSpatial t ht).1.of_le (by simp))
    (fun t ht => (hSpatial t ht).2.of_le (by simp)) hc₁ hv₁ (hIae.mono hSpatial)
    hc₀ hMin hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv (fun t _ => hDensity t) hΓ' hΩ hRange hOdd B hMono (fun r _ => hB r)
    hDt hDx hSoundEnv hL₁ hAbs
  have hDpos : 0 < D := hd.trans_le hD
  have ha : 0 < a := inv_pos.mpr hDpos
  have hb : 0 < b := inv_pos.mpr hd
  have hρB (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : a ≤ ρ (t,x) ∧ ρ (t,x) ≤ b := by
    obtain ⟨hLo,hHi,_⟩ := hRange t ht x
    exact ⟨inv_anti₀ (hd.trans_le hLo) hHi,inv_anti₀ hd hLo⟩
  have hDvB : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v' z‖ ≤ M := by
    rw [hσ]
    exact hBdd.mono fun _ h => h.1
  have hEnv' : ∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ →
      ‖A z‖ ≤ B ‖z.2‖ ∧ ‖velocityJacobian v' z‖ ≤ B ‖z.2‖ := by
    rw [hσ]
    exact hEnv.mono fun z hz hp => ⟨(coupledVelocityCoefficient_norm_le v' γ z).trans (hz hp), by
      have h := hz hp
      linarith only [h,norm_nonneg (velocityJacobian v' z),abs_nonneg (γ z)]⟩
  obtain ⟨hEll,hEllT⟩ := jacobi_time_constant_le hT.le hInv hγint
  have hKv₀ : 0 ≤ (Kv:ℝ) := by positivity
  have hKd : 0 ≤ Kd := add_nonneg hKv₀ (div_nonneg hKγ zero_le_two)
  have hDerivative : ∀ᵐ z ∂slabVolume T,
      ‖velocityJacobian v' z-(γ z/2) • (1:Space →L[ℝ] Space)‖ ≤ Kd := by
    rw [hσ]
    filter_upwards [hΓb,hWae] with z hz hw
    have hId : ‖(1:Space →L[ℝ] Space)‖ ≤ 1 := norm_id_le
    have hγz : ‖(γ z/2) • (1:Space →L[ℝ] Space)‖ ≤ Kγ/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (mul_le_mul (div_le_div_of_nonneg_right hz zero_le_two) hId (norm_nonneg _)
        (div_nonneg hKγ zero_le_two)).trans_eq (mul_one _)
    exact (norm_sub_le _ _).trans (add_le_add (hKv z.1 (hWI hw).1 z.2) hγz)
  have hZeroM : AEStronglyMeasurable (0 : SpaceTime → ℝ) (slabVolume T) := aestronglyMeasurable_const
  have hZeroB : ∀ᵐ z ∂slabVolume T, |(0 : SpaceTime → ℝ) z| ≤ 0 :=
    Eventually.of_forall fun z => by simp
  have hZeroC : ∀ᵐ z ∂slabVolume T, ‖(0 : SpaceTime → ℝ) z • velocityJacobian v' z‖ ≤ 0 :=
    Eventually.of_forall fun z => by simp only [norm_smul,Pi.zero_apply,norm_zero,zero_mul,le_refl]
  have hρsp (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x : Space => ρ (t,x)) :=
    (hSpatial t (Ioo_subset_Icc_self ht)).1.inv (fun x => (hPos (t,x)).ne')
  obtain ⟨J,hJkin,hJkinActual,_,hJtrace,_,hJsub,hJR⟩ :=
    exists_ordinaryJacobiFamily_of_contDiffTwo_with_reflection hT hO hU hX hXm hYm
      hVs' hρs' hCm.inv (fun y _ => inv_pos.mpr (hPos y)) hMap hFlow hX₀ hIO hIU hInvXY
      hXs hYs hρsp hY flow mass ha hb (fun z hz => hρB z.1 hz.1 z.2)
    hBγ hγpath hKγ hγmax hKv₀ (fun z hz => hKv z.1 hz.1 (X z)) hKd hDerivative hKcurv
    (le_refl (0:ℝ)) (le_refl (0:ℝ)) hk hκ hZeroM hCurv hZeroB hZeroC hQuad
    (by simpa only [zero_mul,sub_zero] using hMargin)
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  have hTrace (g : V) : ∃ U : Trace T SpatialL2, ‖U‖ ≤ J₀*‖g‖ ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le U t x = (J g).velocity (t,x) := by
    simpa only [J₀,Rγ,add_zero] using hJtrace g
  have hP' : 0 ≤ P' := massEstimateConstant_pos.le
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hΓslab : MemLp γ ⊤ (slabVolume T) := by rw [hσ]; exact hΓ
  obtain ⟨F₀,Q,G,hG,hQ,hF₀,hGR,hRead⟩ :=
    exists_coupledEnergyInverse_of_radial_cost_of_contDiffTwo_with_reflection hT ha hb.le hInv.le hκ hEll hEllT hM hK hJ₀
    hS₀ hCm (fun t ht x => hρB t (Ioo_subset_Icc_self ht) x)
    hHalf hCs hVs hC₃ hV hDv hΓslab
    (fun r _ => hB r) hMono hBm.aestronglyMeasurable hA hΩ
    (hBdd.mono fun _ h => h.2.1) (hBdd.mono fun _ h => h.2.2) hDvB hEnv'
    (hSoundEnv.mono fun _ h hp => (h hp).1) J hJsub hJkin hTrace S hSN hSolve Csound
    (ENNReal.ofReal (2*C)) (ENNReal.ofReal P) hPure hMixed hn₁ hCouplingEffective
  refine ⟨J,F₀,Q,G,hG,hQ,hJkinActual,hF₀,?_,hRead⟩
  intro hcEven f
  have hReflect : MapsTo soundSpaceReflect W W := fun z hz => ⟨hz.1,mem_univ _⟩
  have hcD (z : SpaceTime) (hz : z ∈ W) : DifferentiableAt ℝ c' z :=
    (hCs.contDiffAt (hWo.mem_nhds hz)).differentiableAt (by norm_num)
  have hvD (z : SpaceTime) (hz : z ∈ W) : DifferentiableAt ℝ v' z :=
    (hVs.contDiffAt (hWo.mem_nhds hz)).differentiableAt (by norm_num)
  have hCoefficients (z : SpaceTime) (hz : z ∈ W) :=
    soundBackgroundReflection_materialCoefficients (O := W) (v := v') (c := c') (z := z)
      hWo hReflect hvD hcD
      (fun y hy => hOdd y.1 hy.1 y.2) (fun y hy => hcEven y.1 hy.1 y.2) hz
  have hAR : ∀ᵐ z ∂σ, A (z.1,-z.2) = A z := hWae.mono fun z hz => by
    have hγE : γ (soundSpaceReflect z) = γ z := by
      dsimp only [γ,ρ]
      rw [relativeMassResidual_inv_sound_of_ne_zero (v := v') (c := c') (hPos (soundSpaceReflect z)).ne',
        relativeMassResidual_inv_sound_of_ne_zero (v := v') (c := c') (hPos z).ne']
      exact (hCoefficients z hz).2.2
    change A (soundSpaceReflect z) = A z
    dsimp only [A]
    rw [(hCoefficients z hz).1,hγE]
  have hΩR : ∀ᵐ z ∂σ, Ω (z.1,-z.2) = Ω z := hWae.mono fun z hz => by
    change velocitySkew v' (soundSpaceReflect z) = velocitySkew v' z
    simp only [velocitySkew,(hCoefficients z hz).1]
  have hEvenρ : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ρ (t,-x) = ρ (t,x) :=
    fun t ht x => congrArg Inv.inv (hcEven t ht x)
  have hMassR := soundMassSlabReflection_measurePreserving (T := T) hCm.inv hEvenρ
  have hXO := closedParticleFlow_odd_of_joint_background hT hO hIO hIU hX hVs'.continuousOn
    (fun t ht => (hSpatial t ht).2.differentiable (by simp)) hKv hOdd hFlow hX₀ hInvXY
  have hJS := hJR hOdd hEvenρ (fun _ _ _ => rfl)
    (fun t ht x => (hXO t (Ioo_subset_Icc_self ht) x).1)
  have hScomm := acousticDriveLinearTrace_commutes_originReflection hT c' v' hcEven hOdd hcD hvD
    (fun t => inv_pos.mpr (hPos (t,0)))
    (fun t => ((hCm.comp (measurable_const.prodMk measurable_id)).inv).aemeasurable)
    hHalf (fun Z => Z.energyTrace_eq_zero_of_kineticEnergy
      (zero_drive_energy_of_combined_estimate (C := 2*C) (P := massEstimateConstant) hMixed Z))
    S hSolve
  exact (hGR hMassR hAR hΩR hJS hScomm f).2

set_option maxHeartbeats 29000000 in
theorem exists_coupledEnergyInverse_on_physical_slab_withDensity
    {d D ν Cinv κ₀ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) {κ : ℝ} (_hEffective : κ₀ ≤ κ) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let Ω := velocitySkew v'
        let A (z : SpaceTime) := velocityJacobian v' z+velocityJacobian v' z -
          (γ z/2) • (1:Space →L[ℝ] Space) - (γ z/2) • (1:Space →L[ℝ] Space)
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ z, 0 < c' z) →
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) → (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ V₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        let C₀' := ENNReal.ofReal (2*C)*(1+ENNReal.ofReal P)
        let A₀ := ENNReal.ofReal P*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
        let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
        let K₀ := 2*(1+w*C₀')
        let Jcap := ENNReal.ofReal (Cinv/κ)
        let R := (ENNReal.ofReal T)^(1/2:ℝ)
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g)
          (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
          ‖Q‖ ≤ 2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀) ∧
          (∀ q : V, ‖(J q).kinematics.Dξ‖ ≤ (ell/κ)*‖q‖ ∧
            ‖(J q).kinematics.ξ‖ ≤ ell*‖(J q).kinematics.Dξ‖) ∧
          (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[μ] fun z => (f z).snd) ∧
          ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
            let E := jointEnergyTrace hT.le (G f)
            IsWeakChaplyginPair T c' v' (fun z => (f z).fst) (fun z => (f z).snd)
              (fun z => (E z).fst) (fun z => (E z).snd) ∧
            ∃ Y : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(f z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ f) (J (Q f)).velocity),
              (Q f : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
              (E : SpaceTime → AcousticFibre) =ᵐ[σ]
                (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
              let Df := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
              ‖Q f‖ₑ ≤ K₀*Df ∧
              ∃ ξ dξ : TimeL2 T SpatialL2,
                Nonempty (PhysicalJacobiKinematics X v' ρ ξ dξ (J (Q f)).velocity) ∧
                ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*Df ∧
                (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
                  (C₀'*(1+A₀*Jcap*(1+ENNReal.ofReal Cinv)*K₀))*R*Df := by
  obtain ⟨ε,C,hε,hC,hSolve⟩ := exists_coupledEnergyInverse_on_physical_slab_withDensity_and_reflection hd hD hν hSubsonic hInv hκ₀ hc₀
  refine ⟨ε,C,hε,hC,?_⟩
  intro T hT κ hEffective c v X Y O U a b c' v' ρ γ Ω A τ σ μ F V P' I hCs' hVs' hSpatial hCm hVm hPos hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax
    K M Kd B hBm hMono hB hDt hDx hDensity hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀ C₀' A₀ w' K₀ Jcap R
  obtain ⟨J,F₀,Q,G,hG,hQ,hJkin,hF₀,_,hRead⟩ :=
    hSolve hT hEffective c v X Y O U hCs' hVs' hSpatial hCm hVm hPos hMin
      hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd
      hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
      hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax
      B hBm hMono hB hDt hDx hDensity hEnv hn hγint hMargin
  exact ⟨J,F₀,Q,G,hG,hQ,hJkin,hF₀,hRead⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 12000000 in
theorem exists_coupledEnergyInverse_on_finiteSoundSlab_withDensity
    {d D ν Cinv κ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let Ω := velocitySkew v'
        let A (z : SpaceTime) := velocityJacobian v' z+velocityJacobian v' z -
          (γ z/2) • (1:Space →L[ℝ] Space) - (γ z/2) • (1:Space →L[ℝ] Space)
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        let C₀' := ENNReal.ofReal (2*C)*(1+ENNReal.ofReal P)
        let A₀ := ENNReal.ofReal P*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
        let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
        let K₀ := 2*(1+w*C₀')
        let Jcap := ENNReal.ofReal (Cinv/κ)
        let R := (ENNReal.ofReal T)^(1/2:ℝ)
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g)
          (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
          ‖Q‖ ≤ 2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀) ∧
          (∀ q : V, ‖(J q).kinematics.Dξ‖ ≤ (ell/κ)*‖q‖ ∧
            ‖(J q).kinematics.ξ‖ ≤ ell*‖(J q).kinematics.Dξ‖) ∧
          (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[μ] fun z => (f z).snd) ∧
          ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
            let E := jointEnergyTrace hT.le (G f)
            IsWeakChaplyginPair T c' v' (fun z => (f z).fst) (fun z => (f z).snd)
              (fun z => (E z).fst) (fun z => (E z).snd) ∧
            ∃ Y : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(f z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ f) (J (Q f)).velocity),
              (Q f : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
              (E : SpaceTime → AcousticFibre) =ᵐ[σ]
                (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
              let Df := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
              ‖Q f‖ₑ ≤ K₀*Df ∧
              ∃ ξ dξ : TimeL2 T SpatialL2,
                Nonempty (PhysicalJacobiKinematics X v' ρ ξ dξ (J (Q f)).velocity) ∧
                ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*Df ∧
                (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
                  (C₀'*(1+A₀*Jcap*(1+ENNReal.ofReal Cinv)*K₀))*R*Df := by
  obtain ⟨ε,C,hε,hC,h⟩ := exists_coupledEnergyInverse_on_physical_slab_withDensity hd hD hν hSubsonic hInv hκ hc₀
  refine ⟨ε,C,hε,hC,?_⟩
  intro T hT c v X Y O U a b c' v' ρ γ Ω A τ σ μ F V P I _ _ hCs hVs hSpatial hCm hVm hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv
  exact h hT (le_refl κ) c v X Y O U hCs hVs hSpatial hCm hVm (fun z => hc₀.trans_le (hMin z.1 z.2))
    (fun t _ x => hMin t x) (fun t _ x => hC₀ t x) (fun t _ x => hV₀ t x)
    (fun t _ x => hKc t x) (fun t _ x => hKv t x)

set_option maxRecDepth 4900 in
set_option maxHeartbeats 16000000 in
theorem exists_coupledEnergyInverse_on_finiteSoundSlab
    {d D ν Cinv κ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let Ω := velocitySkew v'
        let A (z : SpaceTime) := velocityJacobian v' z+velocityJacobian v' z -
          (γ z/2) • (1:Space →L[ℝ] Space) - (γ z/2) • (1:Space →L[ℝ] Space)
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        let C₀' := ENNReal.ofReal (2*C)*(1+ENNReal.ofReal P)
        let A₀ := ENNReal.ofReal P*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
        let w := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
        let K₀ := 2*(1+w*C₀')
        let Jcap := ENNReal.ofReal (Cinv/κ)
        let R := (ENNReal.ofReal T)^(1/2:ℝ)
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g)
          (F₀ Q : F →L[ℝ] V) (G : F →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I₀ ∧
          ‖Q‖ ≤ 2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀) ∧
          (∀ q : V, ‖(J q).kinematics.Dξ‖ ≤ (ell/κ)*‖q‖ ∧
            ‖(J q).kinematics.ξ‖ ≤ ell*‖(J q).kinematics.Dξ‖) ∧
          (∀ f : F, (F₀ f : SpaceTime → Space) =ᵐ[μ] fun z => (f z).snd) ∧
          ∀ f : F, acousticScalarL2 (G f (leftEndpoint hT.le)) = 0 ∧
            let E := jointEnergyTrace hT.le (G f)
            IsWeakChaplyginPair T c' v' (fun z => (f z).fst) (fun z => (f z).snd)
              (fun z => (E z).fst) (fun z => (E z).snd) ∧
            ∃ Y : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(f z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ f) (J (Q f)).velocity),
              (Q f : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ f z-Ω z (Y.state.q z)) ∧
              (E : SpaceTime → AcousticFibre) =ᵐ[σ]
                (fun z => energyPairMap (Y.state.p z,(J (Q f)).velocity z+Y.state.q z)) ∧
              let Df := max 1 (ENNReal.ofReal (Real.sqrt b))*‖f‖ₑ
              ‖Q f‖ₑ ≤ K₀*Df ∧
              ∃ ξ dξ : TimeL2 T SpatialL2,
                Nonempty (PhysicalJacobiKinematics X v' ρ ξ dξ (J (Q f)).velocity) ∧
                ‖dξ‖ₑ ≤ (Jcap*K₀)*R^2*Df ∧
                (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
                  (C₀'*(1+A₀*Jcap*(1+ENNReal.ofReal Cinv)*K₀))*R*Df := by
  obtain ⟨εEnergy,C,hεEnergy,hC,hInverse⟩ :=
    exists_coupledEnergyInverse_on_finiteSoundSlab_withDensity hd hD hν hSubsonic hInv hκ hc₀
  let ε := min εEnergy (c₀*annularDensityThreshold)
  have hε : 0 < ε := lt_min hεEnergy (mul_pos hc₀ annularDensityThreshold_pos)
  refine ⟨ε,C,hε,hC,?_⟩
  intro T hT c v X Y O U a b c' v' ρ γ Ω A τ σ μ F V P I hc hv hCs hVs hSpatial hCm hVm hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax
    K M Kd B hBm hMono hB hDt hDx hEnv r n Rγ hn hγint ell hMargin
  have hnEnergy : n ≤ ENNReal.ofReal εEnergy := hn.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hL₁ : eLpNorm B 1 r ≤ ENNReal.ofReal (c₀*annularDensityThreshold) :=
    (le_add_of_nonneg_right (by positivity)).trans (hn.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hDensity (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold :=
    Eventually.of_forall (annular_density_of_sound_radial_L1 hc₀ (hMin t) (hc t) hBm hB
      (fun x => (hDx t x).1) hL₁)
  exact hInverse hT c v X Y O U hc hv hCs hVs hSpatial hCm hVm hMin hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv
    hRange hOdd hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax B hBm hMono hB hDt (fun t _ => hDx t) hDensity
    hEnv hnEnergy hγint hMargin

end ChaplyginBlowup.Acoustic
