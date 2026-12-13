import ChaplyginBlowup.AcousticSchwartzTensorTesting
import ChaplyginBlowup.SpatialWeakGradientCurl
import ChaplyginBlowup.AcousticTemperedBessel

/-! A weak balance on the physical slab yields the same identity for the
integrated spatial tempered distributions. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace TemperedDistribution
open scoped ContDiff ENNReal NNReal Distributions SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

local notation "Dist" => 𝓢'(Space,ℂ)

def complexifySpatialL2 : ScalarL2 →L[ℝ] Sobolev.SpatialL2 :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure Space)

private theorem complexifySpatialL2_test (u : ScalarL2) (φ : 𝓢(Space,ℂ))
    (L : ℂ →L[ℝ] ℝ) :
    L ((complexifySpatialL2 u : Dist) φ) = ⟪u,(φ.postcompCLM L).toLp 2 volume⟫ := by
  let w := complexifySpatialL2 u
  have hI : Integrable (fun x : Space => φ x • w x) volume :=
    (φ.memLp 2 volume).integrable_mul (Lp.memLp w)
  rw [Lp.toTemperedDistribution_apply,← L.integral_comp_comm hI,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u,(φ.postcompCLM L).coeFn_toLp 2 volume] with x hx hy
  change w x = Complex.ofRealCLM (u x) at hx
  change L (φ x • w x) = ⟪u x,((φ.postcompCLM L).toLp 2 volume) x⟫
  rw [hx,hy,SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply,Real.inner_apply]
  have h : φ x • (u x : ℂ) = u x • φ x := by
    rw [← Complex.coe_smul]
    exact mul_comm _ _
  rw [h,map_smul,smul_eq_mul]

private theorem schwartz_lineDeriv_postcomp (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(Space,ℂ)) (e : Space) :
    (∂_{e} φ).postcompCLM L = ∂_{e} (φ.postcompCLM L) := by
  ext x
  rw [SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hFunction : (φ.postcompCLM L : Space → ℝ) = L ∘ (φ : Space → ℂ) :=
    funext (SchwartzMap.postcompCLM_apply L φ)
  have h : HasFDerivAt (φ.postcompCLM L : Space → ℝ) (L.comp (fderiv ℝ φ x)) x := by
    rw [hFunction]
    exact L.hasFDerivAt.comp x (φ.hasFDerivAt x)
  rw [h.fderiv,comp_apply]

set_option maxHeartbeats 9900000 in
theorem WeakBalanceOn.integrated_tempered_test {T : ℝ}
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] A t)
    (hB : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] B t)
    (χ : 𝓓(timeInterior T, ℝ)) :
    let τ := timeMeasure T
    let F := (∫ t, deriv (χ : ℝ → ℝ) t • U t ∂τ)+(∫ t, χ t • B t ∂τ)
    let W := ∫ t, χ t • A t ∂τ
    (complexifySpatialL2 F : Dist) +
      ∑ i : Fin 3, ∂_{axis i} (complexifySpatialL2 (spatialComponent i W) : Dist) = 0 := by
  intro τ F W
  have hReal (ψ : 𝓢(Space,ℝ)) : ⟪F,ψ.toLp 2 volume⟫ -
      ∑ i : Fin 3, ⟪spatialComponent i W,(∂_{axis i} ψ).toLp 2 volume⟫ = 0 := by
    have hGrad : ⟪W,schwartzGradientL2 ψ⟫ =
        ∑ i : Fin 3, ⟪spatialComponent i W,(∂_{axis i} ψ).toLp 2 volume⟫ := by
      simp only [schwartzGradientL2,inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (spatialAxisInsert i _) W,spatialAxisInsert_inner,real_inner_comm]
    have he := h.integrated_schwartz_test U B A hU hV hB χ ψ
    change ⟪F,ψ.toLp 2 volume⟫-⟪W,schwartzGradientL2 ψ⟫ = 0 at he
    rwa [hGrad] at he
  ext1 ψ
  have hPair (L : ℂ →L[ℝ] ℝ) :
      L (((complexifySpatialL2 F : Dist) +
        ∑ i : Fin 3, ∂_{axis i} (complexifySpatialL2 (spatialComponent i W) : Dist)) ψ) = 0 := by
    have hNeg (i : Fin 3) :
        L ((complexifySpatialL2 (spatialComponent i W) : Dist) (-∂_{axis i} ψ)) =
          -⟪spatialComponent i W,(∂_{axis i} (ψ.postcompCLM L)).toLp 2 volume⟫ := by
      rw [map_neg,map_neg,complexifySpatialL2_test,schwartz_lineDeriv_postcomp]
    simp only [add_apply,sum_apply,TemperedDistribution.lineDerivOp_apply_apply,map_add,map_sum,
      hNeg,complexifySpatialL2_test]
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg]
    exact hReal (ψ.postcompCLM L)
  exact Complex.ext (hPair Complex.reCLM) (hPair Complex.imCLM)


set_option maxHeartbeats 8500000 in
theorem gradientSpace_tempered_curl
    {q : HilbertSpatialL2 Space} (hq : q ∈ gradientSpace (volume : Measure Space)) (i j : Fin 3) :
    ∂_{axis i} (complexifySpatialL2 (spatialComponent j q) : Dist) =
      ∂_{axis j} (complexifySpatialL2 (spatialComponent i q) : Dist) := by
  let p := Helmholtz.potentialOf (⟨q,hq⟩ : gradientSpace (volume : Measure Space))
  have hp : (p,q) ∈ homogeneousSpace (volume : Measure Space) := Helmholtz.potentialOf_mem ⟨q,hq⟩
  have hvol : (volume : Measure Space) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume := by simp
  have hGrad (k : Fin 3) (φ : ScalarTest) :
      (∫ x, p x*coordinateTest φ k x) = -⟪spatialComponent k q,spatialTestL2 φ⟫ := by
    rw [spatialComponent_inner_test]
    exact weak_gradient hvol hp φ (axis k)
  have hCompact (φ : ScalarTest) :
      ⟪spatialComponent j q,spatialTestL2 (coordinateTest φ i)⟫ =
        ⟪spatialComponent i q,spatialTestL2 (coordinateTest φ j)⟫ := by
    have hSwap : coordinateTest (coordinateTest φ i) j = coordinateTest (coordinateTest φ j) i := by
      have hfin (r : ℕ) : ContDiff ℝ r (φ : Space → ℝ) := φ.contDiff.of_le (mod_cast le_top)
      exact DFunLike.ext _ _ (VectorPotential.partialDerivative_comm φ (hfin 2) i j)
    have h₁ := hGrad j (coordinateTest φ i)
    have h₂ := hGrad i (coordinateTest φ j)
    rw [hSwap] at h₁
    linarith only [h₁,h₂]
  have hSchwartz (φ : 𝓢(Space,ℝ)) :
      ⟪spatialComponent j q,(∂_{axis i} φ).toLp 2 volume⟫ =
        ⟪spatialComponent i q,(∂_{axis j} φ).toLp 2 volume⟫ := by
    have hApprox := exists_compact_spatialTests_tendsto_schwartz φ
    rcases hApprox with ⟨ψ,_,hψ⟩
    have hL := ((innerSL ℝ (spatialComponent j q)).continuous.tendsto
      ((∂_{axis i} φ).toLp 2 volume)).comp (hψ (axis i))
    have hR := ((innerSL ℝ (spatialComponent i q)).continuous.tendsto
      ((∂_{axis j} φ).toLp 2 volume)).comp (hψ (axis j))
    change Tendsto (fun n => ⟪spatialComponent j q,spatialTestL2
      (TestFunction.lineDerivCLM ℝ (axis i) (ψ n))⟫) atTop _ at hL
    change Tendsto (fun n => ⟪spatialComponent i q,spatialTestL2
      (TestFunction.lineDerivCLM ℝ (axis j) (ψ n))⟫) atTop _ at hR
    exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n => by
      change ⟪spatialComponent i q,spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis j) (ψ n))⟫ =
        ⟪spatialComponent j q,spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) (ψ n))⟫
      simpa only [spatialTest_lineDeriv_axis_eq] using (hCompact (ψ n)).symm))
  ext1 φ
  have h (L : ℂ →L[ℝ] ℝ) :
      L ((∂_{axis i} (complexifySpatialL2 (spatialComponent j q) : Dist)) φ) =
        L ((∂_{axis j} (complexifySpatialL2 (spatialComponent i q) : Dist)) φ) := by
    simp only [TemperedDistribution.lineDerivOp_apply_apply,map_neg,complexifySpatialL2_test,
      schwartz_lineDeriv_postcomp,hSchwartz]
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

set_option maxHeartbeats 5200000 in
theorem Variables.Sobolev.potential_tempered_curl {T : ℝ} {U : Variables ℝ}
    (h : U.Sobolev (timeMeasure T)) (q : Fin 3 → TimeL2 T ScalarL2)
    (hQ : ∀ j, ∀ᵐ t ∂timeMeasure T, (fun x => U.q (t,x) j) =ᵐ[volume] q j t) :
    ∀ᵐ t ∂timeMeasure T, ∀ i j,
      ∂_{axis i} (complexifySpatialL2 (q j t) : Dist) =
        ∂_{axis j} (complexifySpatialL2 (q i t) : Dist) := by
  filter_upwards [h.slices,ae_all_iff.mpr hQ] with t hS ht
  obtain ⟨g,hg,_⟩ := hS
  have hRep (k : Fin 3) : q k t = spatialComponent k g.val := by
    apply Lp.ext
    filter_upwards [ht k,hg,spatialComponent_ae k g.val] with x hx hG hC
    rw [← hx,hC,hG]
  intro i j
  rw [hRep i,hRep j]
  exact gradientSpace_tempered_curl g.property i j
end ChaplyginBlowup.Acoustic
