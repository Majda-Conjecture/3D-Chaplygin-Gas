import ChaplyginBlowup.OuterRadialTrace
import ChaplyginBlowup.Endpoint

/-! The uniform closed-interval limit is identified with the physical
limit from the earlier slabs. The density endpoint is the true reciprocal
of the positive sound speed. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ZeroAtInfty Topology

namespace ChaplyginBlowup

/-- Pointwise values and a uniform size bound for the closed-time radial limit. -/
theorem radial_limit_of_curve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T M : ℝ}
    (U : ℕ → C(Icc (0:ℝ) T,C₀(Space,E))) (B : ℕ → ℝ → ℝ)
    (hB : ∀ n, MeasureTheory.IntegrableOn (B n) (Ioi 0))
    (hB₀ : ∀ n s, 0 ≤ B n s)
    {b : ℝ} (hSum : Summable (fun n => ∫ s in Ioi (0:ℝ), B n s))
    (hBudget : (∑' n, ∫ s in Ioi (0:ℝ), B n s) ≤ b)
    (hBase : ∀ t x, ‖U 0 t x‖ ≤ M)
    (hSmooth : ∀ n t, ContDiff ℝ 1 (fun x => U (n+1) t x - U n t x))
    (hGrad : ∀ n t x, ‖fderiv ℝ (fun y => U (n+1) t y - U n t y) x‖ ≤ B n ‖x‖) :
    ∃ Z : C(Icc (0:ℝ) T,C₀(Space,E)), ∀ t x,
      Tendsto (fun n => U n t x) atTop (𝓝 (Z t x)) ∧ ‖Z t x‖ ≤ M+b := by
  obtain ⟨Z,hZ,hDiff⟩ := exists_endpointCurve_of_radial_increments U B hB hB₀ hSum hSmooth hGrad
  refine ⟨Z,fun t x => ⟨?_,?_⟩⟩
  · have hEval : Continuous (fun f : C(Icc (0:ℝ) T,C₀(Space,E)) => f t x) :=
      (EndpointState.continuous_evaluation x).comp (continuous_eval_const t)
    exact (hEval.tendsto Z).comp hZ
  have hD : ‖Z t x - U 0 t x‖ ≤ b := calc
    _ = ‖((Z-U 0) t).toBCF x‖ := rfl
    _ ≤ ‖((Z-U 0) t).toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm _ x
    _ = ‖(Z-U 0) t‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
    _ ≤ ‖Z-U 0‖ := ContinuousMap.norm_coe_le_norm _ t
    _ ≤ b := hDiff.trans hBudget
  calc
    ‖Z t x‖ = ‖(Z t x-U 0 t x)+U 0 t x‖ := by rw [sub_add_cancel]
    _ ≤ ‖Z t x-U 0 t x‖ + ‖U 0 t x‖ := norm_add_le _ _
    _ ≤ M+b := by simpa only [add_comm b M] using add_le_add hD (hBase t x)

private theorem abs_sub_inv_le_of_pos {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a⁻¹-b⁻¹| ≤ (m*m)⁻¹ * |a-b| := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have heq : a⁻¹-b⁻¹ = (b-a)/(a*b) := by
    field_simp [ha'.ne',hb'.ne'] <;> ring
  rw [heq,abs_div,abs_of_pos (mul_pos ha' hb'),abs_sub_comm b a,div_eq_mul_inv]
  rw [mul_comm ((m*m)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (mul_pos ha' hb') (mul_pos hm hm)).2
    (mul_le_mul ha hb hm.le ha'.le)) (abs_nonneg _)

/-- Inversion preserves continuity in the uniform norm on any positive
closed sound-speed range. -/
theorem exists_densityCurve_of_soundCurve {T m : ℝ} (hm : 0 < m)
    (C : C(Icc (0:ℝ) T,C₀(Space,ℝ))) (hC : ∀ t x, m ≤ 1+C t x) :
    ∃ R : C(Icc (0:ℝ) T,C₀(Space,ℝ)), ∀ t x, R t x = (1+C t x)⁻¹-1 := by
  let W (t : Icc (0:ℝ) T) : C₀(Space,ℝ) :=
    { toFun := fun x => (1+C t x)⁻¹-1
      continuous_toFun := ((continuous_const.add (map_continuous (C t))).inv₀
        (fun x => (hm.trans_le (hC t x)).ne')).sub continuous_const
      zero_at_infty' := by
        have h : ContinuousAt (fun a : ℝ => (1+a)⁻¹-1) 0 :=
          (((continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num)).sub
            continuousAt_const)
        simpa only [add_zero,inv_one,sub_self,Function.comp_def] using h.tendsto.comp (zero_at_infty (C t)) }
  have hL (s t : Icc (0:ℝ) T) : dist (W s) (W t) ≤ (m*m)⁻¹ * dist (C s) (C t) := by
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro x
    change dist ((1+C s x)⁻¹-1) ((1+C t x)⁻¹-1) ≤ _
    have h := abs_sub_inv_le_of_pos hm (hC s x) (hC t x)
    rw [Real.dist_eq,sub_sub_sub_cancel_right]
    apply h.trans
    rw [show 1+C s x-(1+C t x) = C s x-C t x by ring,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist (f := (C s).toBCF) (g := (C t).toBCF) x)
      (by positivity)
  have hCont : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hPos : 0 < (m*m)⁻¹ := inv_pos.mpr (mul_pos hm hm)
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (C.continuous.continuousAt (x := t))
      (ε/((m*m)⁻¹)) (div_pos hε hPos)
    refine ⟨δ,hδ,fun s hs => (hL s t).trans_lt ?_⟩
    rw [mul_comm ((m*m)⁻¹)]
    exact (lt_div_iff₀ hPos).mp (h hs)
  exact ⟨⟨W,hCont⟩,fun _ _ => rfl⟩

/-- Join the uniform sound endpoint with the already constructed reference
flow. The norms use actual velocities and the sound perturbation. -/
theorem endpoint_of_soundCurve {w : Flow} {T : ℝ}
    (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (C : C(Icc (0:ℝ) T,C₀(Space,ℝ)))
    (hV : ∀ t x, ‖V t x‖ ≤ 1) (hC : ∀ t x, ‖C t x‖ ≤ 1/3)
    (hLeft : ∀ t : Icc (0:ℝ) T, (t : ℝ) < T → ∀ x,
      V t x = w.v t x ∧ 1+C t x = (w.ρ t x)⁻¹) :
    EndpointState w T := by
  have hRange (t : Icc (0:ℝ) T) (x : Space) : 2/3 ≤ 1+C t x ∧ 1+C t x ≤ 2 := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hC t x)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨R,hR⟩ := exists_densityCurve_of_soundCurve (by norm_num : (0:ℝ) < 2/3) C
    (fun t x => (hRange t x).1)
  refine ⟨V,R,fun t ht x => ⟨(hLeft t ht x).1,?_⟩,fun t x => ⟨hV t x,?_⟩⟩
  · rw [hR,(hLeft t ht x).2,inv_inv]
  · rw [hR,sub_add_cancel]
    obtain ⟨hLo,hHi⟩ := hRange t x
    have hPos : 0 < 1+C t x := (show (0:ℝ) < 2/3 by norm_num).trans_le hLo
    constructor
    · have h := (inv_le_inv₀ (by norm_num : (0:ℝ) < 2) hPos).2 hHi
      norm_num at h ⊢
      exact h
    · have h := (inv_le_inv₀ hPos (by norm_num : (0:ℝ) < 2/3)).2 hLo
      norm_num at h ⊢
      exact h

set_option maxHeartbeats 8000000 in
theorem endpoint_of_outer_radial_limits {w : Flow} {T M B : ℝ}
    (V : ℕ → C(Icc (0:ℝ) T,C₀(Space,Space))) (C : ℕ → C(Icc (0:ℝ) T,C₀(Space,ℝ)))
    (envelope : ℕ → ℝ → ℝ)
    (hB : ∀ n, MeasureTheory.IntegrableOn (envelope n) (Ioi 0))
    (hB₀ : ∀ n s, 0 ≤ envelope n s)
    (hSum : Summable (fun n => ∫ s in Ioi (0:ℝ), envelope n s))
    (hBudget : (∑' n, ∫ s in Ioi (0:ℝ), envelope n s) ≤ B)
    (hV₀ : ∀ t x, ‖V 0 t x‖ ≤ M) (hC₀ : ∀ t x, ‖C 0 t x‖ ≤ M)
    (hSmall : M+B ≤ 1/3)
    (hV₁ : ∀ n t, ContDiff ℝ 1 (fun x => V (n+1) t x - V n t x))
    (hC₁ : ∀ n t, ContDiff ℝ 1 (fun x => C (n+1) t x - C n t x))
    (hDV : ∀ n t x, ‖fderiv ℝ (fun y => V (n+1) t y - V n t y) x‖ ≤ envelope n ‖x‖)
    (hDC : ∀ n t x, ‖fderiv ℝ (fun y => C (n+1) t y - C n t y) x‖ ≤ envelope n ‖x‖)
    (hLimit : ∀ t : Icc (0:ℝ) T, (t : ℝ) < T → ∀ x,
      Tendsto (fun n => V n t x) atTop (𝓝 (w.v t x)) ∧
      Tendsto (fun n => C n t x) atTop (𝓝 ((w.ρ t x)⁻¹-1))) :
    EndpointState w T := by
  obtain ⟨Vlim,hV⟩ := radial_limit_of_curve V envelope hB hB₀ hSum hBudget hV₀ hV₁ hDV
  obtain ⟨Clim,hC⟩ := radial_limit_of_curve C envelope hB hB₀ hSum hBudget hC₀ hC₁ hDC
  apply endpoint_of_soundCurve Vlim Clim
  · intro t x
    exact (hV t x).2.trans (hSmall.trans (by norm_num))
  · exact fun t x => (hC t x).2.trans hSmall
  · intro t ht x
    obtain ⟨hV',hC'⟩ := hLimit t ht x
    refine ⟨tendsto_nhds_unique (hV t x).1 hV',?_⟩
    rw [tendsto_nhds_unique (hC t x).1 hC']
    ring

end ChaplyginBlowup
