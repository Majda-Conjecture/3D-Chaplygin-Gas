import ChaplyginBlowup.GradientDivergenceTest
import ChaplyginBlowup.MomentumTestTransport
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.AcousticPotentialLocal
import ChaplyginBlowup.UnweightedJacobiMomentum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Differentiate the actual acoustic potential equation by testing it
against divergence. Its vector weak equation uses no derivative of the
unknown acoustic state. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem divergence_support_of_test {O : TopologicalSpace.Opens SpaceTime}
    (φ : 𝓓(O, Space)) :
    tsupport (spatialDivergence φ) ⊆ tsupport (φ : SpaceTime → Space) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have h0 := fderiv_of_notMem_tsupport ℝ h
  have hdiv := divergence_spatial_eq (φ.contDiff.differentiable (by simp) z)
  exact hz (by simpa only [spatialDivergence,h0,zero_apply,PiLp.zero_apply,Finset.sum_const_zero] using hdiv)

private theorem gradientTransportTest_contDiffOne_of_contDiffTwo {O : TopologicalSpace.Opens SpaceTime}
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) (φ : 𝓓(O, Space)) :
    ContDiff ℝ 1 (gradientTransportTest v φ) ∧ HasCompactSupport (gradientTransportTest v φ) := by
  let W := gradientTransportTest v φ
  have hW : Function.support W ⊆ tsupport (φ : SpaceTime → Space) := by
    intro z hz
    by_contra hNot
    have hφ := Function.notMem_support.mp (fun h => hNot (subset_tsupport _ h))
    have hd := fderiv_of_notMem_tsupport ℝ hNot
    have hp := Function.notMem_support.mp (fun h =>
      hNot (divergence_support_of_test φ (subset_tsupport _ h)))
    exact hz (by simp only [W,gradientTransportTest,transportTest,materialDerivative,hφ,hd,hp,
      zero_apply,smul_zero,add_zero,map_zero,sub_zero,zero_smul])
  have hv₁ : ContDiffOn ℝ 1 v O := hv.of_le (by norm_num)
  have hφ₁ : ContDiffOn ℝ 1 φ O := φ.contDiff.contDiffOn.of_le (by simp)
  have hφ₂ : ContDiffOn ℝ 2 φ O := φ.contDiff.contDiffOn.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hWithin : ContDiffOn ℝ 1 W O := by
    apply ContDiffOn.sub
    · exact ((materialDerivative_contDiffOn_one_of_two O.isOpen hv₁ hφ₂).add
        ((spatialDivergence_contDiffOn_one_of_two O.isOpen hv).smul hφ₁)).sub
          ((velocityJacobian_contDiffOn_one_of_two O.isOpen hv).clm_apply hφ₁)
    · exact (spatialDivergence_contDiffOn_one_of_two O.isOpen hφ₂).smul hv₁
  refine ⟨contDiff_iff_contDiffAt.2 ?_,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hW (isClosed_tsupport _))⟩
  intro z
  by_cases hz : z ∈ (O : Set SpaceTime)
  · exact hWithin.contDiffAt (O.isOpen.mem_nhds hz)
  · have hNot : z ∉ tsupport W := fun hx =>
      hz (φ.tsupport_subset (closure_minimal hW (isClosed_tsupport _) hx))
    exact (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hNot)

set_option maxHeartbeats 14000000 in
theorem acousticPotential_test_vector_of_contDiffTwo {T : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (U : Variables ℝ) (β : SpaceTime → ℝ)
    (hU : U.Sobolev (timeMeasure T))
    (hPot : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+β z))
    (hQ : MemLp U.q 2 (slabVolume T))
    (hΨ : LocallyIntegrable U.potential (slabVolume T))
    (hB : LocallyIntegrable (fun z => c z^3*U.p z+β z) (slabVolume T))
    (hVQ : LocallyIntegrable (fun z => ⟪v z,U.q z⟫) (slabVolume T))
    (φ : 𝓓(slabInterior T, Space)) :
    (∫ z, ⟪U.q z,transportTest v φ z-velocityJacobian v z (φ z)⟫ ∂slabVolume T) =
      ∫ z, (c z^3*U.p z+β z)*spatialDivergence φ z ∂slabVolume T := by
  let O := slabInterior T
  let μ := slabVolume T
  let ψ := spatialDivergence (φ : SpaceTime → Space)
  let W := gradientTransportTest v φ
  let A (z : SpaceTime) := c z^3*U.p z+β z
  let B (z : SpaceTime) := ⟪v z,U.q z⟫
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiffOn_univ.mp
    exact spatialDivergence_contDiffOn isOpen_univ φ.contDiff.contDiffOn
  have hψS : tsupport ψ ⊆ Prod.fst ⁻¹' Ioo 0 T := fun z hz =>
    (φ.tsupport_subset (divergence_support_of_test φ hz)).1
  have hψK : HasCompactSupport ψ :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ψ) (divergence_support_of_test φ)
  obtain ⟨hW,hWK⟩ := gradientTransportTest_contDiffOne_of_contDiffTwo hv φ
  have hW₂ : MemLp W 2 μ := (hW.continuous.memLp_of_hasCompactSupport hWK).mono_measure Measure.restrict_le_self
  have hPair : Integrable (fun z => ⟪U.q z,W z⟫) μ := integrable_inner_of_memLp hQ hW₂
  have hTime : Integrable (fun z => U.potential z*timePartial ψ z) μ := by
    simpa only [smul_eq_mul] using hΨ.integrable_smul_right_of_hasCompactSupport
      (smooth_timePartial hψ).continuous (hψK.fderiv_apply ℝ (1,0))
  have hAI : Integrable (fun z => A z*ψ z) μ := by
    simpa only [smul_eq_mul] using hB.integrable_smul_right_of_hasCompactSupport hψ.continuous hψK
  have hBI : Integrable (fun z => B z*ψ z) μ := by
    simpa only [smul_eq_mul] using hVQ.integrable_smul_right_of_hasCompactSupport hψ.continuous hψK
  have hDiv : (fun z => U.potential z*spatialDivergence W z) =ᵐ[μ]
      fun z => U.potential z*timePartial ψ z := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with z hz
    exact congrArg (fun q => U.potential z*q)
      (spatialDivergence_gradientTransportTest_of_contDiffTwo O.isOpen hv
        (φ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hz)
  have hψInt : Integrable (fun z => U.potential z*spatialDivergence W z) (slabVolume T) :=
    hTime.congr hDiv.symm
  rw [slabVolume_eq_prod] at hψInt
  have hPairProd : Integrable (fun z => ⟪U.q z,W z⟫) ((timeMeasure T).prod volume) :=
    slabVolume_eq_prod T ▸ hPair
  have hTest := hU.test_divergence_of_contDiffOne hW hWK hψInt hPairProd
  rw [← slabVolume_eq_prod,integral_congr_ae hDiv] at hTest
  have hBal : (∫ z, balanceTest U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+β z) ψ z) = 0 :=
    (hPot ψ hψ hψK hψS).2
  have hBalC : ∀ z ∉ (O : Set SpaceTime), balanceTest U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+β z) ψ z = 0 := by
    intro z hz
    have hNot : z ∉ tsupport ψ := fun ht => hz ⟨hψS ht,mem_univ _⟩
    have hval := Function.notMem_support.mp (fun h => hNot (subset_tsupport ψ h))
    simp only [balanceTest,hval,timePartial,fderiv_of_notMem_tsupport ℝ hNot,
      zero_apply,Pi.zero_apply,inner_zero_left,mul_zero,sub_self,add_zero]
  have hWeak : (∫ z, U.potential z*timePartial ψ z + (A z-B z)*ψ z ∂μ) = 0 := by
    rw [← hBal,← setIntegral_eq_integral_of_forall_compl_eq_zero hBalC]
    apply integral_congr_ae
    filter_upwards with z
    simp only [balanceTest,Pi.zero_apply,inner_zero_left,sub_zero,scalarFlux,A,B]
    ring
  have hABpoint : (fun z => (A z-B z)*ψ z) =
      (fun z => A z*ψ z)-(fun z => B z*ψ z) :=
    funext fun z => sub_mul _ _ _
  have hAB : Integrable (fun z => (A z-B z)*ψ z) μ := hABpoint.symm ▸ hAI.sub hBI
  change (∫ z, ⟪U.q z,transportTest v φ z-velocityJacobian v z (φ z)⟫ ∂μ) =
    ∫ z, A z*ψ z ∂μ
  have hAdd : (fun z => ⟪U.q z,transportTest v φ z-velocityJacobian v z (φ z)⟫) =
      fun z => ⟪U.q z,W z⟫ + B z*ψ z := by
    funext z
    simp only [W,gradientTransportTest,B,ψ,inner_sub_right,real_inner_smul_right]
    rw [real_inner_comm (U.q z) (v z)]
    ring
  rw [hAdd,integral_add hPair hBI]
  have hWeakSplit : (∫ z, U.potential z*timePartial ψ z ∂μ) +
      ((∫ z, A z*ψ z ∂μ)-(∫ z, B z*ψ z ∂μ)) = 0 := by
    calc
      _ = (∫ z, U.potential z*timePartial ψ z ∂μ) + (∫ z, (A z-B z)*ψ z ∂μ) := by
        rw [hABpoint]
        exact congrArg (fun a : ℝ => (∫ z, U.potential z*timePartial ψ z ∂μ)+a)
          (integral_sub hAI hBI).symm
      _ = 0 := (integral_add hTime hAB).symm.trans hWeak
  linarith only [hWeakSplit,hTest]

theorem acousticPotential_test_vector {T : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (U : Variables ℝ) (β : SpaceTime → ℝ)
    (hU : U.Sobolev (timeMeasure T))
    (hPot : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+β z))
    (hQ : MemLp U.q 2 (slabVolume T))
    (hΨ : LocallyIntegrable U.potential (slabVolume T))
    (hB : LocallyIntegrable (fun z => c z^3*U.p z+β z) (slabVolume T))
    (hVQ : LocallyIntegrable (fun z => ⟪v z,U.q z⟫) (slabVolume T))
    (φ : 𝓓(slabInterior T, Space)) :
    (∫ z, ⟪U.q z,transportTest v φ z-velocityJacobian v z (φ z)⟫ ∂slabVolume T) =
      ∫ z, (c z^3*U.p z+β z)*spatialDivergence φ z ∂slabVolume T :=
  acousticPotential_test_vector_of_contDiffTwo
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) U β hU hPot hQ hΨ hB hVQ φ

def IsWeakLinearMomentum (T : ℝ) (c : SpaceTime → ℝ) (v F w : SpaceTime → Space)
    (p : SpaceTime → ℝ) : Prop :=
  ∀ φ : 𝓓(slabInterior T, Space),
    (∫ z, ⟪w z,transportTest v φ z⟫ ∂slabVolume T) =
      ∫ z, ⟪velocityJacobian v z (w z)-F z,φ z⟫ +
        (c z)^3*p z*spatialDivergence φ z ∂slabVolume T

theorem momentum_clm_memLp {μ : Measure SpaceTime}
    {M : SpaceTime → Space →L[ℝ] Space} {u : SpaceTime → Space}
    (hM : MemLp M ⊤ μ) (hu : MemLp u 2 μ) :
    MemLp (fun z => M z (u z)) 2 μ :=
  MemLp.of_bilin (p := ⊤) (q := 2) (r := 2) (fun A y => A y) 1 hM hu
    ((show Continuous (fun e : (Space →L[ℝ] Space) × Space => e.1 e.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hM.1.prodMk hu.1))
    (Eventually.of_forall fun z => by
      rw [one_mul]
      exact (M z).le_opNNNorm (u z))

set_option maxHeartbeats 7300000 in
theorem momentumTest_memLp_of_contDiffTwo {T : ℝ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T)) (φ : 𝓓(slabInterior T, Space)) :
    MemLp φ 2 (slabVolume T) ∧
      MemLp (spatialDivergence (φ : SpaceTime → Space)) 2 (slabVolume T) ∧
      MemLp (transportTest v φ) 2 (slabVolume T) := by
  let μ := slabVolume T
  let M := velocityJacobian v
  let D := transportTest v φ
  let W := gradientTransportTest v φ
  let b := spatialDivergence (φ : SpaceTime → Space)
  have hφ : MemLp φ 2 μ :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).mono_measure Measure.restrict_le_self
  have hbs : ContDiff ℝ ∞ b :=
    contDiffOn_univ.mp (spatialDivergence_contDiffOn isOpen_univ φ.contDiff.contDiffOn)
  have hbK := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport b) (divergence_support_of_test φ)
  have hb : MemLp b 2 μ :=
    (hbs.continuous.memLp_of_hasCompactSupport hbK).mono_measure Measure.restrict_le_self
  obtain ⟨hWs,hWK⟩ := gradientTransportTest_contDiffOne_of_contDiffTwo hv φ
  have hW : MemLp W 2 μ :=
    (hWs.continuous.memLp_of_hasCompactSupport hWK).mono_measure Measure.restrict_le_self
  refine ⟨hφ,hb,?_⟩
  have hProd : MemLp (fun z => b z • v z) 2 μ :=
    MemLp.of_bilin (p := 2) (q := ⊤) (r := 2) (fun a y => a • y) 1 hb hV
      (hb.1.smul hV.1) (Eventually.of_forall fun z => by simp [nnnorm_smul])
  have he : D = fun z => W z+M z (φ z)+b z • v z := by
    funext z
    dsimp only [D,W,M,b,gradientTransportTest]
    abel
  change MemLp D 2 μ
  rw [he]
  exact (hW.add (momentum_clm_memLp hM hφ)).add hProd

theorem momentumTest_memLp {T : ℝ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T)) (φ : 𝓓(slabInterior T, Space)) :
    MemLp φ 2 (slabVolume T) ∧
      MemLp (spatialDivergence (φ : SpaceTime → Space)) 2 (slabVolume T) ∧
      MemLp (transportTest v φ) 2 (slabVolume T) :=
  momentumTest_memLp_of_contDiffTwo
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hV hM φ

set_option maxHeartbeats 17000000 in
private theorem weakLinearMomentum_of_jacobi_acoustic_of_unweightedTest {T : ℝ} {c : SpaceTime → ℝ}
    {v F u : SpaceTime → Space}
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (U H : Variables ℝ) (hU : U.Sobolev (timeMeasure T)) (hH : H.Sobolev (timeMeasure T))
    (hQ : MemLp U.q 2 (slabVolume T)) (hP : MemLp U.p 2 (slabVolume T))
    (hPiLp : MemLp H.q 2 (slabVolume T))
    (hF : MemLp F 2 (slabVolume T)) (hu : MemLp u 2 (slabVolume T))
    (hC : MemLp (fun z => (c z)^3) ⊤ (slabVolume T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hPot : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+H.potential z))
    (hJac :
      MemLp (fun z => velocityJacobian v z (u z)+H.q z-(F z-velocitySkew v z (U.q z)))
        2 (slabVolume T) →
      ∀ φ : 𝓓(slabInterior T, Space),
        (∫ z, ⟪u z,transportTest v φ z⟫ ∂slabVolume T) =
        ∫ z, ⟪velocityJacobian v z (u z)+H.q z-(F z-velocitySkew v z (U.q z)),φ z⟫
          ∂slabVolume T) :
    IsWeakLinearMomentum T c v F (fun z => u z+U.q z) U.p := by
  intro φ
  let μ := slabVolume T
  let : IsLocallyFiniteMeasure μ := by
    change IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ (univ : Set Space)))
    infer_instance
  let M := velocityJacobian v
  let D := transportTest v φ
  let W := gradientTransportTest v φ
  let b := spatialDivergence (φ : SpaceTime → Space)
  let P (z : SpaceTime) := (c z)^3*U.p z
  let R (z : SpaceTime) := M z (u z)+H.q z-(F z-velocitySkew v z (U.q z))
  let S (z : SpaceTime) := (M z).adjoint (U.q z)
  have hUΨ : LocallyIntegrable U.potential μ := by
    change LocallyIntegrable U.potential (slabVolume T)
    rw [slabVolume_eq_prod]
    exact hU.potential_locallyIntegrable (by rwa [← slabVolume_eq_prod])
  have hHΨ : LocallyIntegrable H.potential μ := by
    change LocallyIntegrable H.potential (slabVolume T)
    rw [slabVolume_eq_prod]
    exact hH.potential_locallyIntegrable (by rwa [← slabVolume_eq_prod])
  let L : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hAdj : MemLp (fun z => (M z).adjoint) ⊤ μ :=
    L.lipschitz.comp_memLp L.map_zero hM
  have hSkew : MemLp (velocitySkew v) ⊤ μ := hM.sub hAdj
  have hPL : MemLp P 2 μ := hP.mul' (p := ⊤) (r := 2) hC
  have hB : LocallyIntegrable (fun z => P z+H.potential z) μ :=
    (hPL.locallyIntegrable (by norm_num)).add hHΨ
  have hVQL : MemLp (fun z => ⟪v z,U.q z⟫) 2 μ :=
    MemLp.of_bilin (p := ⊤) (q := 2) (r := 2) (fun x y => ⟪x,y⟫) 1 hV hQ
      (hV.1.inner hQ.1) (Eventually.of_forall fun z => by
        rw [one_mul]
        exact nnnorm_inner_le_nnnorm (𝕜 := ℝ) _ _)
  have hVQ : LocallyIntegrable (fun z => ⟪v z,U.q z⟫) μ := hVQL.locallyIntegrable (by norm_num)
  obtain ⟨hφ,hb,hD⟩ := momentumTest_memLp_of_contDiffTwo hv hV hM φ
  have hbs : ContDiff ℝ ∞ b :=
    contDiffOn_univ.mp (spatialDivergence_contDiffOn isOpen_univ φ.contDiff.contDiffOn)
  have hbK := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport b) (divergence_support_of_test φ)
  have hRL : MemLp R 2 μ :=
    ((momentum_clm_memLp hM hu).add hPiLp).sub (hF.sub (momentum_clm_memLp hSkew hQ))
  have hSL : MemLp S 2 μ := momentum_clm_memLp hAdj hQ
  have hPotTest := acousticPotential_test_vector_of_contDiffTwo hv U H.potential hU hPot hQ hUΨ hB hVQ φ
  have hbInt : Integrable (fun z => H.potential z*b z) μ := by
    simpa only [smul_eq_mul] using hHΨ.integrable_smul_right_of_hasCompactSupport hbs.continuous hbK
  have hPiTest := integrable_inner_of_memLp hPiLp hφ
  have hPi := hH.test_divergence_of_contDiffOne (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    (by rwa [← slabVolume_eq_prod]) (by rwa [← slabVolume_eq_prod])
  rw [← slabVolume_eq_prod] at hPi
  have hPtest : Integrable (fun z => P z*b z) μ := hPL.integrable_mul hb
  have hS : Integrable (fun z => ⟪S z,φ z⟫) μ := integrable_inner_of_memLp hSL hφ
  have hR : Integrable (fun z => ⟪R z,φ z⟫) μ := integrable_inner_of_memLp hRL hφ
  have hMom : (∫ z, ⟪u z,D z⟫ ∂μ) = ∫ z, ⟪R z,φ z⟫ ∂μ :=
    hJac hRL φ
  have hAc : (∫ z, ⟪U.q z,D z⟫ ∂μ) =
      (∫ z, ⟪S z,φ z⟫ ∂μ) + ((∫ z, P z*b z ∂μ) - ∫ z, ⟪H.q z,φ z⟫ ∂μ) := by
    have he : (fun z => ⟪U.q z,D z-M z (φ z)⟫) =
        fun z => ⟪U.q z,D z⟫-⟪S z,φ z⟫ := by
      funext z
      rw [inner_sub_right]
      exact congrArg ((⟪U.q z,D z⟫:ℝ) - ·) ((M z).adjoint_inner_left (φ z) (U.q z)).symm
    change (∫ z, ⟪U.q z,D z-M z (φ z)⟫ ∂μ) = ∫ z, (P z+H.potential z)*b z ∂μ at hPotTest
    rw [he,integral_sub (integrable_inner_of_memLp hQ hD) hS,
      show (fun z => (P z+H.potential z)*b z) = (fun z => P z*b z+H.potential z*b z) from
        funext fun z => add_mul _ _ _,integral_add hPtest hbInt] at hPotTest
    linarith only [hPotTest,hPi]
  have hAll : (fun z => ⟪M z (u z+U.q z)-F z,φ z⟫+P z*b z) =
      fun z => (⟪R z,φ z⟫ + ⟪S z,φ z⟫ - ⟪H.q z,φ z⟫)+P z*b z := by
    funext z
    have he : M z (u z+U.q z)-F z = R z+S z-H.q z := by
      simp only [R,S,M,velocitySkew,map_add,sub_apply]
      abel
    rw [he,inner_sub_left,inner_add_left]
  change (∫ z, ⟪u z+U.q z,D z⟫ ∂μ) =
    ∫ z, ⟪M z (u z+U.q z)-F z,φ z⟫+P z*b z ∂μ
  have hLeft : (∫ z, ⟪u z+U.q z,D z⟫ ∂μ) =
      (∫ z, ⟪u z,D z⟫ ∂μ)+(∫ z, ⟪U.q z,D z⟫ ∂μ) := by
    simp only [inner_add_left]
    exact integral_add (integrable_inner_of_memLp hu hD) (integrable_inner_of_memLp hQ hD)
  rw [hLeft,hAll]
  let J (z : SpaceTime) := ⟪R z,φ z⟫+⟪S z,φ z⟫-⟪H.q z,φ z⟫
  change _ = ∫ z, J z + P z*b z ∂μ
  have hJ : Integrable J μ := (hR.add hS).sub hPiTest
  have hJsum : (∫ z, J z ∂μ) = (∫ z, ⟪R z,φ z⟫ ∂μ) +
      (∫ z, ⟪S z,φ z⟫ ∂μ) - ∫ z, ⟪H.q z,φ z⟫ ∂μ := by
    calc
      _ = (∫ z, ⟪R z,φ z⟫+⟪S z,φ z⟫ ∂μ) - ∫ z, ⟪H.q z,φ z⟫ ∂μ :=
        integral_sub (hR.add hS) hPiTest
      _ = _ := congrArg (fun r : ℝ => r - ∫ z, ⟪H.q z,φ z⟫ ∂μ) (integral_add hR hS)
  rw [integral_add hJ hPtest,hJsum]
  linarith only [hMom,hAc]

theorem weakLinearMomentum_of_jacobi_acoustic {T : ℝ} {c : SpaceTime → ℝ}
    {v F u : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (slabInterior T)) (hcm : Measurable c)
    (hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z)
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (U H : Variables ℝ) (hU : U.Sobolev (timeMeasure T)) (hH : H.Sobolev (timeMeasure T))
    (hQ : MemLp U.q 2 (slabVolume T)) (hP : MemLp U.p 2 (slabVolume T))
    (hPiLp : MemLp H.q 2 (slabVolume T))
    (hF : MemLp F 2 (slabVolume T)) (hu : MemLp u 2 (slabVolume T))
    (hC : MemLp (fun z => (c z)^3) ⊤ (slabVolume T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hPot : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+H.potential z))
    (hJac : IsOrdinaryJacobiMomentum (T := T) v (fun z => (c z)⁻¹) 0
      (fun z => F z-velocitySkew v z (U.q z)) u H.q) :
    IsWeakLinearMomentum T c v F (fun z => u z+U.q z) U.p :=
  weakLinearMomentum_of_jacobi_acoustic_of_unweightedTest
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    U H hU hH hQ hP hPiLp hF hu hC hV hM hPot
    (fun _ φ => hJac.unweighted_of_inverse_sound hc hcm hPositive φ)

/-- Combine the original Jacobi momentum and irrotational acoustic
equations on a background with two joint derivatives. -/
theorem weakLinearMomentum_of_jacobi_acoustic_of_contDiffTwo {T : ℝ} {c : SpaceTime → ℝ}
    {v F u : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c (slabInterior T)) (hcm : Measurable c)
    (hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (U H : Variables ℝ) (hU : U.Sobolev (timeMeasure T)) (hH : H.Sobolev (timeMeasure T))
    (hQ : MemLp U.q 2 (slabVolume T)) (hP : MemLp U.p 2 (slabVolume T))
    (hPiLp : MemLp H.q 2 (slabVolume T))
    (hF : MemLp F 2 (slabVolume T)) (hu : MemLp u 2 (slabVolume T))
    (hC : MemLp (fun z => (c z)^3) ⊤ (slabVolume T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hPot : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+H.potential z))
    (hJac : IsOrdinaryJacobiMomentum (T := T) v (fun z => (c z)⁻¹) 0
      (fun z => F z-velocitySkew v z (U.q z)) u H.q)
    {Kρ : ℝ}
    (hMass : slabMassMeasure T (fun z => (c z)⁻¹) ≤ ENNReal.ofReal Kρ • slabVolume T)
    (hγ : MemLp (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤
      (slabMassMeasure T (fun z => (c z)⁻¹))) :
    IsWeakLinearMomentum T c v F (fun z => u z+U.q z) U.p := by
  apply weakLinearMomentum_of_jacobi_acoustic_of_unweightedTest hv U H hU hH hQ hP hPiLp hF hu hC hV hM hPot
  intro hR φ
  exact hJac.unweighted_of_inverse_sound_contDiffOne
    (hc.of_le (by norm_num)) hcm hPositive hMass
    ((hV.smul_measure ENNReal.ofReal_ne_top).mono_measure hMass) hγ
    ((hu.smul_measure ENNReal.ofReal_ne_top).mono_measure hMass)
    ((hR.smul_measure ENNReal.ofReal_ne_top).mono_measure hMass) φ

end ChaplyginBlowup.Acoustic
