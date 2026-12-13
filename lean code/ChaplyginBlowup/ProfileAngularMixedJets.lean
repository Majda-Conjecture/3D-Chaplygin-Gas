import ChaplyginBlowup.ProfileAngularParameterJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The phase averaging and normalized angular inverse preserve every
mixed derivative, with the same constants as on undifferentiated profiles.
The estimate follows Appendix D of Alpöge–Buckmaster–Coiculescu, with
the actual phase period kept in the primitive bound. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval

namespace ChaplyginBlowup.Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem averageOf_const {p : ℝ} (hp : p ≠ 0) (a : E) :
    averageOf p (fun _ => a) = a := by
  rw [averageOf,intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hp,one_smul]

theorem averageOf_add (p : ℝ) {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    averageOf p (fun θ => f θ+g θ) = averageOf p f+averageOf p g := by
  rw [averageOf,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact smul_add _ _ _

private theorem periodic_iteratedDeriv {f : ℝ → E} {p : ℝ} (hf : Function.Periodic f p) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) p := by
  have h := congrArg (iteratedDeriv k) (funext hf)
  simp only [iteratedDeriv_comp_add_const] at h
  exact congrFun h

private theorem averageOf_deriv {p : ℝ} {f : ℝ → E} (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f)) (hper : Function.Periodic f p) : averageOf p (deriv f) = 0 := by
  rw [averageOf,intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hf x) (hd.intervalIntegrable _ _)]
  rw [show f p = f 0 from by simpa only [zero_add] using hper 0,sub_self,smul_zero]

private theorem averageOf_iteratedDeriv_succ {p : ℝ} {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f p) (j : ℕ) : averageOf p (iteratedDeriv (j+1) f) = 0 := by
  rw [iteratedDeriv_succ]
  apply averageOf_deriv (hf.differentiable_iteratedDeriv j (mod_cast ENat.natCast_lt_top j)) _
    (periodic_iteratedDeriv hper j)
  rw [← iteratedDeriv_succ]
  exact hf.continuous_iteratedDeriv (j+1) (ENat.natCast_le_of_coe_top_le_withTop le_rfl (j+1))

private theorem normalizedPrimitive_deriv {p : ℝ} (hp : p ≠ 0)
    {f : ℝ → E} (hf : Differentiable ℝ f) (hd : Continuous (deriv f)) (θ : ℝ) :
    normalizedPrimitive p (deriv f) θ = f θ-averageOf p f := by
  have h (s : ℝ) : (∫ a in 0..s, deriv f a) = f s-f 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hf x) (hd.intervalIntegrable _ _)
  unfold normalizedPrimitive
  simp_rw [h]
  have hMean : averageOf p (fun s => f s-f 0) = averageOf p f-f 0 := by
    rw [averageOf,intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _) intervalIntegrable_const,
      smul_sub]
    exact congrArg (averageOf p f - ·) (averageOf_const hp (f 0))
  rw [hMean]
  abel

theorem iteratedDeriv_normalizedPrimitive {p : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f p) (hzero : averageOf p f = 0) (j : ℕ) :
    iteratedDeriv j (normalizedPrimitive p f) = normalizedPrimitive p (iteratedDeriv j f) := by
  cases j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j =>
    have hPrim : deriv (normalizedPrimitive p f) = f :=
      funext fun θ => (normalizedPrimitive_hasDerivAt p hf.continuous θ).deriv
    have hZero : averageOf p (iteratedDeriv j f) = 0 := by
      cases j with
      | zero => simpa only [iteratedDeriv_zero] using hzero
      | succ j => exact averageOf_iteratedDeriv_succ hf hper j
    rw [iteratedDeriv_succ',hPrim]
    funext θ
    have hJ : Differentiable ℝ (iteratedDeriv j f) :=
      hf.differentiable_iteratedDeriv j (mod_cast ENat.natCast_lt_top j)
    have hC : Continuous (deriv (iteratedDeriv j f)) := by
      rw [← iteratedDeriv_succ]
      exact hf.continuous_iteratedDeriv (j+1) (ENat.natCast_le_of_coe_top_le_withTop le_rfl (j+1))
    rw [iteratedDeriv_succ,normalizedPrimitive_deriv hp.ne' hJ hC,hZero,sub_zero]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

def mixedPhaseJet (F : X × ℝ → E) (m j : ℕ) (x : X) (θ : ℝ) : X [×m]→L[ℝ] E :=
  iteratedFDeriv ℝ m (fun y => iteratedDeriv j (fun s => F (y,s)) θ) x

omit [ProperSpace X] [CompleteSpace E] in
private theorem contDiff_iteratedPhaseDeriv {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ (fun w : X × ℝ => iteratedDeriv j (fun s => F (w.1,s)) w.2) := by
  have hStep (G : X × ℝ → E) (hG : ContDiff ℝ ∞ G) :
      ContDiff ℝ ∞ (fun w : X × ℝ => deriv (fun s => G (w.1,s)) w.2) := by
    have h (w : X × ℝ) :
        deriv (fun s => G (w.1,s)) w.2 = fderiv ℝ G w (0,1) := by
      have hd := ((hG.differentiable (by simp) w).hasFDerivAt.comp w.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).hasDerivAt
      exact hd.deriv
    rw [funext h]
    exact (hG.fderiv_right (by simp)).clm_apply contDiff_const
  induction j with
  | zero => simpa only [iteratedDeriv_zero,Prod.mk.eta] using hF
  | succ j ih => simpa only [iteratedDeriv_succ] using hStep _ ih

private theorem normalizedPrimitive_map {p : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F) {f : ℝ → E} (hf : Continuous f) (θ : ℝ) :
    normalizedPrimitive p (L ∘ f) θ = L (normalizedPrimitive p f θ) := by
  have h (s : ℝ) : (∫ a in 0..s, L (f a)) = L (∫ a in 0..s, f a) :=
    L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)
  have hInt : Continuous (fun r : ℝ => ∫ a in (0:ℝ)..r, f a) :=
    continuous_iff_continuousAt.mpr fun r => (hf.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
  unfold normalizedPrimitive averageOf
  simp only [Function.comp_def,h,map_sub,map_smul]
  rw [L.intervalIntegral_comp_comm (hInt.intervalIntegrable _ _)]

set_option maxHeartbeats 6500000 in
theorem mixedPhaseJet_primitive_eq {p : ℝ} (hp : 0 < p)
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ y, Function.Periodic (fun s => F (y,s)) p)
    (hzero : ∀ y, averageOf p (fun s => F (y,s)) = 0) (m j : ℕ) :
    let H (w : X × ℝ) := mixedPhaseJet F m j w.1 w.2
    Continuous H ∧ ∀ x, Function.Periodic (fun s => H (x,s)) p ∧
      averageOf p (fun s => H (x,s)) = 0 ∧ ∀ θ,
      mixedPhaseJet (fun w => normalizedPrimitive p (fun θ => F (w.1,θ)) w.2) m j x θ =
        normalizedPrimitive p (fun s => H (x,s)) θ := by
  intro H
  let D (w : X × ℝ) := iteratedDeriv j (fun s => F (w.1,s)) w.2
  have hD : ContDiff ℝ ∞ D := contDiff_iteratedPhaseDeriv hF j
  refine ⟨(contDiff_parameterJet hD m).continuous,fun x => ?_⟩
  let J (s : ℝ) := mixedPhaseJet F m j x s
  have hS (y : X) : ContDiff ℝ ∞ (fun s => F (y,s)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hJp : Function.Periodic J p := by
    intro s
    exact congrArg (fun W : X → E => iteratedFDeriv ℝ m W x)
      (funext fun y => periodic_iteratedDeriv (hper y) j s)
  have hDz : (fun y => averageOf p (fun s => D (y,s))) = 0 := by
    funext y
    cases j with
    | zero => exact hzero y
    | succ j => exact averageOf_iteratedDeriv_succ (hS y) (hper y) j
  have hJz : averageOf p J = 0 := by
    change averageOf p (fun s => iteratedFDeriv ℝ m (fun y => D (y,s)) x) = 0
    rw [← iteratedFDeriv_averageOf hp.le hD,hDz]
    simp
  refine ⟨hJp,hJz,fun θ => ?_⟩
  change mixedPhaseJet _ m j x θ = normalizedPrimitive p J θ
  unfold mixedPhaseJet
  simp_rw [iteratedDeriv_normalizedPrimitive hp (hS _) (hper _) (hzero _)]
  exact iteratedFDeriv_normalizedPrimitive hp.le hD m x θ

set_option maxHeartbeats 6500000 in
theorem norm_mixedPhaseJet_normalizedPrimitive_le {p : ℝ} (hp : 0 < p)
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ y, Function.Periodic (fun s => F (y,s)) p)
    (hzero : ∀ y, averageOf p (fun s => F (y,s)) = 0)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (m j : ℕ) (x : X) (θ : ℝ) (L : (X [×m]→L[ℝ] E) →L[ℝ] G) {B : ℝ}
    (hB : ∀ s, ‖L (mixedPhaseJet F m j x s)‖ ≤ B) :
    ‖L (mixedPhaseJet (fun w => normalizedPrimitive p (fun θ => F (w.1,θ)) w.2) m j x θ)‖ ≤
      2*p*B := by
  let J (s : ℝ) := mixedPhaseJet F m j x s
  obtain ⟨hH,hAt⟩ := mixedPhaseJet_primitive_eq hp hF hper hzero m j
  obtain ⟨hJp,hJz,hComm⟩ := hAt x
  have hTarget := hComm θ
  have hJc : Continuous J := hH.comp (continuous_const.prodMk continuous_id)
  change mixedPhaseJet _ m j x θ = normalizedPrimitive p J θ at hTarget
  have hLz : averageOf p (L ∘ J) = 0 := by
    change p⁻¹ • (∫ s in 0..p, L (J s)) = 0
    rw [L.intervalIntegral_comp_comm (hJc.intervalIntegrable 0 p),← map_smul]
    change L (averageOf p J) = 0
    rw [hJz,map_zero]
  rw [hTarget,← normalizedPrimitive_map L hJc]
  exact normalizedPrimitive_norm_le hp (L.continuous.comp hJc)
    (fun s => congrArg L (hJp s)) hLz hB θ

end ChaplyginBlowup.Angle
