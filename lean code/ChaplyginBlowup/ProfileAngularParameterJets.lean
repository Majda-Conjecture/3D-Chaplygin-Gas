import ChaplyginBlowup.ProfileAngularSmooth

/-! Parameter derivatives of the actual angular averages and primitives.
The high derivative is taken inside the parameter integral as in
Alpöge–Buckmaster–Coiculescu, Appendix D, using the existing OpenAI
compact-parameter differentiation theorem. -/

noncomputable section

open Set MeasureTheory EulerCompactParameterIntegral
open scoped ContDiff Interval

namespace ChaplyginBlowup.Angle

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [ProperSpace X] [CompleteSpace E] in
theorem contDiff_parameterJet {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : X × ℝ => iteratedFDeriv ℝ n (fun x => F (x,p.2)) p.1) := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  let ι := ContinuousLinearMap.inl ℝ X ℝ
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := E) (fun _ : Fin n => ι)
  have h (p : X × ℝ) :
      iteratedFDeriv ℝ n (fun x => F (x,p.2)) p.1 = C (iteratedFDeriv ℝ n F p) := by
    rcases p with ⟨x,s⟩
    have hSlice : (fun y => F (y,s)) = (fun z : X × ℝ => F (z+(0,s))) ∘ ι := by
      funext y
      simp [ι]
    have hs : ContDiff ℝ ∞ (fun z : X × ℝ => F (z+(0,s))) := hF.comp (contDiff_id.add contDiff_const)
    rw [hSlice,ι.iteratedFDeriv_comp_right hs x hn,iteratedFDeriv_comp_add_right]
    simp [C,ι]
  rw [funext h]
  have hAdd (m : ℕ) : (∞ : WithTop ℕ∞)+(m:WithTop ℕ∞) = ∞ := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,← add_assoc,ih,ENat.coe_top_add_one]
  exact C.contDiff.comp (hF.iteratedFDeriv_right (m := ∞) (i := n) (hAdd n).le)

set_option maxHeartbeats 8000000 in
private theorem iteratedFDeriv_parameterInterval_of_le {F : X × ℝ → E}
    (hF : ContDiff ℝ ∞ F) {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (fun y => ∫ s in a..b, F (y,s)) x =
      ∫ s in a..b, iteratedFDeriv ℝ n (fun y => F (y,s)) x := by
  let D (k : ℕ) (q : X × ℝ) := iteratedFDeriv ℝ k (fun y => F (y,q.2)) q.1
  have hD (k : ℕ) : ContDiff ℝ ∞ (D k) := contDiff_parameterJet hF k
  induction n generalizing x with
  | zero =>
    let C := continuousMultilinearCurryFin0 ℝ X E
    apply C.injective
    have hC := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume)
      (a := a) (b := b) (E := X [×0]→L[ℝ] E) (F := E) C.toLinearIsometry (fun s => D 0 (x,s))
    change (∫ s in a..b, C (D 0 (x,s))) = C (∫ s in a..b, D 0 (x,s)) at hC
    rw [show (∫ s in a..b, iteratedFDeriv ℝ 0 (fun y => F (y,s)) x) =
      ∫ s in a..b, D 0 (x,s) from rfl,← hC]
    simp [C,D,iteratedFDeriv_zero_apply]
  | succ k ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) E
    have hp (s : ℝ) : parameterDerivative (D k) (x,s) = C (D (k+1) (x,s)) := by
      have h := ((hD k).differentiable (by simp) (x,s)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
      have he : fderiv ℝ (fun y => D k (y,s)) x = parameterDerivative (D k) (x,s) := h.fderiv
      rw [← he]
      exact congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := fun y : X => F (y,s)) (n := k)) x
    have hI := (integral_hasFDerivAt a b hab (D k) (hD k) x).fderiv
    have hC := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume)
      (a := a) (b := b) (E := X [×(k+1)]→L[ℝ] E) (F := X →L[ℝ] X [×k]→L[ℝ] E)
      C.toLinearIsometry (fun s => D (k+1) (x,s))
    change (∫ s in a..b, C (D (k+1) (x,s))) = C (∫ s in a..b, D (k+1) (x,s)) at hC
    simp_rw [hp] at hI
    apply C.injective
    change C (iteratedFDeriv ℝ (k+1) (fun y => ∫ s in a..b, F (y,s)) x) =
      C (∫ s in a..b, D (k+1) (x,s))
    have hjet : fderiv ℝ (iteratedFDeriv ℝ k (fun y => ∫ s in a..b, F (y,s))) x =
        C (iteratedFDeriv ℝ (k+1) (fun y => ∫ s in a..b, F (y,s)) x) :=
      congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := fun y : X => ∫ s in a..b, F (y,s)) (n := k)) x
    have hprev : iteratedFDeriv ℝ k (fun y => ∫ s in a..b, F (y,s)) =
        (fun y => ∫ s in a..b, D k (y,s)) := funext ih
    rw [← hjet,hprev,hI,hC]

theorem iteratedFDeriv_parameterInterval {F : X × ℝ → E}
    (hF : ContDiff ℝ ∞ F) (a b : ℝ) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (fun y => ∫ s in a..b, F (y,s)) x =
      ∫ s in a..b, iteratedFDeriv ℝ n (fun y => F (y,s)) x := by
  rcases le_total a b with hab | hba
  · exact iteratedFDeriv_parameterInterval_of_le hF hab n x
  · have h₂ : (fun y => ∫ s in a..b, F (y,s)) = -(fun y => ∫ s in b..a, F (y,s)) :=
      funext fun y => intervalIntegral.integral_symm b a
    rw [h₂,iteratedFDeriv_neg_apply,
      iteratedFDeriv_parameterInterval_of_le hF hba,intervalIntegral.integral_symm b a]

theorem iteratedFDeriv_averageOf {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (fun y => averageOf P (fun θ => F (y,θ))) x =
      averageOf P (fun θ => iteratedFDeriv ℝ n (fun y => F (y,θ)) x) := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  unfold averageOf
  rw [iteratedFDeriv_const_smul_apply' ((integral_contDiff 0 P hP F hF).contDiffAt.of_le hn),
    iteratedFDeriv_parameterInterval hF]

theorem iteratedFDeriv_normalizedPrimitive {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X) (s : ℝ) :
    iteratedFDeriv ℝ n (fun y => normalizedPrimitive P (fun θ => F (y,θ)) s) x =
      normalizedPrimitive P (fun θ => iteratedFDeriv ℝ n (fun y => F (y,θ)) x) s := by
  let G (p : X × ℝ) := ∫ θ in (0:ℝ)..p.2, F (p.1,θ)
  have hG : ContDiff ℝ ∞ G := rawPrimitive_joint_contDiff hF
  have hs : ContDiff ℝ ∞ (fun y => G (y,s)) := hG.comp (contDiff_id.prodMk contDiff_const)
  have hn : (n : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  change iteratedFDeriv ℝ n ((fun y => G (y,s))-(fun y => averageOf P (fun θ => G (y,θ)))) x = _
  rw [iteratedFDeriv_sub_apply (hs.contDiffAt.of_le hn)
    ((averageOf_joint_contDiff hP hG).contDiffAt.of_le hn),iteratedFDeriv_averageOf hP hG]
  dsimp only [G,normalizedPrimitive]
  simp_rw [iteratedFDeriv_parameterInterval hF]

end ChaplyginBlowup.Angle
