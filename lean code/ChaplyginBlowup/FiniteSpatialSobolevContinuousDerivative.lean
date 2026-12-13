import ChaplyginBlowup.FiniteSpatialSobolevContinuousTrace
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The bounded continuous Sobolev representatives retain the same first
spatial derivative on every slice. This identifies the classical spatial
curl with the weak curl of the acoustic solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology BoundedContinuousFunction

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem continuous_norm_le_of_ae {f : Space → E} (hf : Continuous f) {M : ℝ}
    (h : ∀ᵐ x ∂(volume : Measure Space), ‖f x‖ ≤ M) : ∀ x, ‖f x‖ ≤ M := by
  let S := {x : Space | ‖f x‖ ≤ M}
  have hClosed : IsClosed S := isClosed_le hf.norm continuous_const
  have hDense : Dense S := Measure.dense_of_ae h
  have hAll : S = univ := hClosed.closure_eq.symm.trans hDense.closure_eq
  intro x
  have hx : x ∈ S := by rw [hAll]; exact mem_univ x
  exact hx

set_option maxHeartbeats 5300000 in
private theorem sobolevWord_mollified_tendstoUniformly (u : List Space → HilbertSpatialL2 E)
    {m : ℕ} (hu : HasSpatialWeakDerivativesTo m u) (l : List Space) (hl : l.length+2 ≤ m)
    (B : Space →ᵇ E) (hB : (u l : Space → E) =ᵐ[volume] (B : Space → E)) :
    TendstoUniformly (fun n x => spatialMollifierJetField n l (u []) x) B atTop := by
  obtain ⟨C,hC,hBound⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  let W (n : ℕ) (w : List Space) := spatialMollifier n (u w)-u w
  have hWeak (n : ℕ) (w : List Space) (hw : w.length < m) (e : Space) :
      IsSpatialWeakDerivative e (W n w) (W n (e::w)) :=
    ((hu w e hw).spatialTranslationAverage _ _ _).sub (hu w e hw)
  let J (n : ℕ) := spatialMollifierJetField n l (u [])
  let err (n : ℕ) := C*∑ i : Fin 3, (‖W n l‖+2*‖W n (axis i::l)‖+‖W n (axis i::axis i::l)‖)
  have hNorm (w : List Space) : Tendsto (fun n => ‖W n w‖) atTop (𝓝 0) := by
    simpa only [W,sub_self,norm_zero] using ((spatialMollifier_tendsto (u w)).sub (tendsto_const_nhds (x := u w))).norm
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      (((hNorm l).add ((hNorm (axis i::l)).const_mul 2)).add (hNorm (axis i::axis i::l))))
    simpa only [err,mul_zero,add_zero,Finset.sum_const_zero] using h.const_mul C
  have hOne (n : ℕ) (x : Space) : ‖J n x-B x‖ ≤ err n := by
    have hMoll : (spatialMollifier n (u l) : Space → E) =ᵐ[volume] J n := by
      rw [← SymmetricSlabCoefficients.spatialMollifierJet_eq_of_weakDerivativesTo n m u hu l (by omega)]
      exact spatialMollifierJetField_ae n l _
    apply continuous_norm_le_of_ae ((spatialMollifierJetField_smooth n l _).continuous.sub B.continuous) _ x
    filter_upwards [(hBound (W n) m (hWeak n) l hl).1,Lp.coeFn_sub (spatialMollifier n (u l)) (u l),hMoll,hB]
      with y hy hSub hJ hBy
    change W n l y = spatialMollifier n (u l) y-u l y at hSub
    change ‖W n l y‖ ≤ err n at hy
    simpa only [Pi.sub_apply,hSub,hJ,hBy] using hy
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hErr).2 ε hε] with n hn x
  rw [dist_comm,dist_eq_norm]
  exact (hOne n x).trans_lt hn

set_option maxHeartbeats 8200000 in
/-- Each first derivative of the continuous representative is the
bounded continuous representative of the same weak derivative. -/
theorem hasFDerivAt_finiteSobolev_boundedSpatialWord {m : ℕ}
    (u : List Space → HilbertSpatialL2 E) (hu : HasSpatialWeakDerivativesTo m u)
    (B : List Space → Space →ᵇ E)
    (hB : ∀ w : List Space, w.length+2 ≤ m → (u w : Space → E) =ᵐ[volume] (B w : Space → E))
    (l : List Space) (hl : l.length+3 ≤ m) (x : Space) :
    HasFDerivAt (B l : Space → E)
      (∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (B (axis i::l) x)) x := by
  let D (y : Space) : Space →L[ℝ] E :=
    ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (B (axis i::l) y)
  let J (n : ℕ) := spatialMollifierJetField n l (u [])
  have hD (i : Fin 3) (y : Space) : D y (axis i) = B (axis i::l) y := by
    change (∑ j : Fin 3, (EuclideanSpace.proj j : Space →L[ℝ] ℝ).smulRight (B (axis j::l) y)) (axis i) = _
    rw [ContinuousLinearMap.sum_apply]
    simp [axis,EuclideanSpace.proj,PiLp.single_apply,Finset.sum_ite_eq']
  have hTail (i : Fin 3) : (axis i::l).length+2 ≤ m := by simp only [List.length_cons]; omega
  have hConv (w : List Space) (hw : w.length+2 ≤ m) :=
    sobolevWord_mollified_tendstoUniformly u hu w hw (B w) (hB w hw)
  have hJ : TendstoUniformly J (B l : Space → E) atTop := hConv l (by omega)
  have hLim : TendstoUniformly (fun n => fderiv ℝ (J n)) D atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hSmall := Filter.eventually_all.mpr (fun i : Fin 3 => (Metric.tendstoUniformly_iff.mp
      (hConv (axis i::l) (hTail i))) (ε/3) (by positivity))
    filter_upwards [hSmall] with n hn y
    rw [dist_eq_norm]
    refine (opNorm_le_sum_axis _).trans_lt ?_
    calc
      _ < ∑ _ : Fin 3, ε/3 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => by
        rw [sub_apply,hD,spatialMollifierJetField_fderiv]
        simpa only [dist_eq_norm] using hn i y)
      _ = ε := by simp [Finset.sum_const] <;> ring
  exact hasFDerivAt_of_tendstoUniformly hLim
    (fun n y => ((spatialMollifierJetField_smooth n l _).differentiable (by simp) y).hasFDerivAt)
    (fun y => hJ.tendsto_at y) x

/-- Two continuous classical spatial derivatives of the actual order-zero
representative, obtained from its own weak Sobolev jet. -/
theorem contDiff_two_finiteSobolev_boundedSpatialWord {m : ℕ} (hm : 4 ≤ m)
    (u : List Space → HilbertSpatialL2 E) (hu : HasSpatialWeakDerivativesTo m u)
    (B : List Space → Space →ᵇ E)
    (hB : ∀ w : List Space, w.length+2 ≤ m → (u w : Space → E) =ᵐ[volume] (B w : Space → E)) :
    ContDiff ℝ 2 (B [] : Space → E) := by
  let M (i : Fin 3) : E →L[ℝ] (Space →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ Space E (EuclideanSpace.proj i)
  have hDer (l : List Space) (hl : l.length+3 ≤ m) (x : Space) :=
    hasFDerivAt_finiteSobolev_boundedSpatialWord u hu B hB l hl x
  have hDeriv (l : List Space) (hl : l.length+3 ≤ m) :
      fderiv ℝ (B l : Space → E) = fun x => ∑ i : Fin 3, M i (B (axis i::l) x) :=
    funext fun x => (hDer l hl x).fderiv
  have hOne (i : Fin 3) : ContDiff ℝ 1 (B [axis i] : Space → E) := by
    have hLen : ([axis i] : List Space).length+3 ≤ m := by simpa using hm
    refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hDer [axis i] hLen x).differentiableAt,?_⟩
    rw [hDeriv [axis i] hLen]
    exact continuous_finsetSum _ fun j _ => (M j).continuous.comp (B [axis j,axis i]).continuous
  have hNil : ([] : List Space).length+3 ≤ m := by simp only [List.length_nil,zero_add]; omega
  change ContDiff ℝ ((1:ℕ∞ω)+1) (B [] : Space → E)
  refine contDiff_succ_iff_fderiv.mpr ⟨fun x => (hDer [] hNil x).differentiableAt,by simp,?_⟩
  rw [hDeriv [] hNil]
  exact ContDiff.sum (fun i _ => (M i).contDiff.comp (hOne i))

end ChaplyginBlowup
