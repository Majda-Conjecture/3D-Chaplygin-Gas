import ChaplyginBlowup.TimeSobolevWeak

/-! Product rule in the actual time Sobolev graph for a differentiable family of operators. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace F] {T : ℝ}

private theorem mem_H1_of_classical_path {f g : ℝ → F} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t) {u v : TimeL2 T F}
    (hu : (u : ℝ → F) =ᵐ[timeMeasure T] f) (hv : (v : ℝ → F) =ᵐ[timeMeasure T] g) :
    WithLp.toLp 2 (u, v) ∈ H1 (E := F) T := by
  apply mem_H1_of_weak_time_test hT u v
  intro φ
  rw [integral_congr_ae (hu.mono fun t ht => congrArg (deriv (φ : ℝ → ℝ) t • ·) ht),
    integral_congr_ae (hv.mono fun t ht => congrArg (φ t • ·) ht)]
  have hφD := (φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_deriv_one
  have hc₁ := hφD.continuousOn.smul hf
  have hc₂ := φ.contDiff.continuous.continuousOn.smul hg
  have h₁ : Integrable (fun t => deriv (φ : ℝ → ℝ) t • f t) (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hc₁.intervalIntegrable_of_Icc hT.le)
  have h₂ : Integrable (fun t => φ t • g t) (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hc₂.intervalIntegrable_of_Icc hT.le)
  rw [← integral_add h₁ h₂]
  change (∫ t in Ioc 0 T, deriv (φ : ℝ → ℝ) t • f t + φ t • g t) = 0
  rw [← intervalIntegral.integral_of_le hT.le]
  have hD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun s => φ s • f s)
      (deriv (φ : ℝ → ℝ) t • f t + φ t • g t) t := by
    rw [add_comm]
    exact ((φ.contDiff.differentiable (by simp)) t).hasDerivAt.smul (hd t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (φ.contDiff.continuous.continuousOn.smul hf) hD ((hc₁.add hc₂).intervalIntegrable_of_Icc hT.le)]
  obtain ⟨a, b, ha, _, hb, hs⟩ := testPath_interior_support hT φ
  simp [hs 0 (Or.inl ha.le), hs T (Or.inr hb.le)]

/-- For bounded operator multipliers, the product graph has derivative
component given by the two terms of the usual product rule. -/
def timeOperatorProductGraph (M N : TimeL2 T E →L[ℝ] TimeL2 T F) :
    Graph T E →L[ℝ] Graph T F :=
  let S := WithLp.fstL 2 ℝ (TimeL2 T E) (TimeL2 T E)
  let D := WithLp.sndL 2 ℝ (TimeL2 T E) (TimeL2 T E)
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (TimeL2 T F) (TimeL2 T F)
  P.symm.toContinuousLinearMap.comp ((M.comp S).prod (N.comp S + M.comp D))

omit [CompleteSpace F] in
@[simp] theorem timeOperatorProductGraph_fst (M N : TimeL2 T E →L[ℝ] TimeL2 T F)
    (w : Graph T E) : (timeOperatorProductGraph M N w).fst = M w.fst := rfl

omit [CompleteSpace F] in
@[simp] theorem timeOperatorProductGraph_snd (M N : TimeL2 T E →L[ℝ] TimeL2 T F)
    (w : Graph T E) : (timeOperatorProductGraph M N w).snd = N w.fst + M w.snd := rfl

set_option maxHeartbeats 850000 in
/-- Multiplying an (H¹) path by a continuously differentiable family of
bounded operators satisfies the product rule in the genuine (H¹) graph. -/
theorem timeOperatorProductGraph_mem_H1 (hT : 0 < T) (A B : ℝ → E →L[ℝ] F)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hAB : ∀ t ∈ Ioo 0 T, HasDerivAt A (B t) t)
    (M N : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hM : ∀ u : TimeL2 T E, (M u : ℝ → F) =ᵐ[timeMeasure T] fun t => A t (u t))
    (hN : ∀ u : TimeL2 T E, (N u : ℝ → F) =ᵐ[timeMeasure T] fun t => B t (u t))
    {w : Graph T E} (hw : w ∈ H1 (E := E) T) : timeOperatorProductGraph M N w ∈ H1 (E := F) T := by
  let L := timeOperatorProductGraph M N
  have hc : IsClosed (H1 (E := F) T : Set (Graph T F)) :=
    (smoothGraph (E := F) T).range.isClosed_topologicalClosure
  have hsub : ((smoothGraph (E := E) T).range : Set (Graph T E)) ⊆
      L ⁻¹' (H1 (E := F) T : Set (Graph T F)) := by
    rintro _ ⟨g, rfl⟩
    let a (t : ℝ) := A t ((g : ℝ → E) t)
    let b (t : ℝ) := B t ((g : ℝ → E) t) + A t (deriv (g : ℝ → E) t)
    let p := (smoothGraph T g).fst
    let q := (smoothGraph T g).snd
    change WithLp.toLp 2 (M p, N p + M q) ∈ H1 (E := F) T
    have hc₀ : ContinuousOn (g : ℝ → E) (Icc 0 T) := (smoothPaths_contDiff g).continuous.continuousOn
    have hc₁ : ContinuousOn (deriv (g : ℝ → E)) (Icc 0 T) :=
      (smoothPaths_contDiff_one g).continuous_deriv_one.continuousOn
    have ha : ContinuousOn a (Icc 0 T) := hA.clm_apply hc₀
    have hb : ContinuousOn b (Icc 0 T) := (hB.clm_apply hc₀).add (hA.clm_apply hc₁)
    have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt a (b t) t := by
      exact (hAB t ht).clm_apply (smoothPaths_differentiable g t).hasDerivAt
    have hMp : (M p : ℝ → F) =ᵐ[timeMeasure T] a := by
      filter_upwards [hM p, smoothGraph_fst_ae T g] with t hM' hp
      exact hM'.trans (congrArg (A t) hp)
    have hNp : (N p : ℝ → F) =ᵐ[timeMeasure T] fun t => B t ((g : ℝ → E) t) := by
      filter_upwards [hN p, smoothGraph_fst_ae T g] with t hN' hp
      exact hN'.trans (congrArg (B t) hp)
    have hMq : (M q : ℝ → F) =ᵐ[timeMeasure T] fun t => A t (deriv (g : ℝ → E) t) := by
      filter_upwards [hM q, smoothGraph_snd_ae T g] with t hM' hq
      exact hM'.trans (congrArg (A t) hq)
    have hSum : ((N p + M q : TimeL2 T F) : ℝ → F) =ᵐ[timeMeasure T] b := by
      filter_upwards [Lp.coeFn_add (N p) (M q), hNp, hMq] with t ht hpt hqt
      change (N p + M q) t = N p t + M q t at ht
      exact ht.trans (congrArg₂ (· + ·) hpt hqt)
    exact mem_H1_of_classical_path hT ha hb hd hMp hSum
  exact closure_minimal hsub (hc.preimage L.continuous) hw

end ChaplyginBlowup.TimeSobolev
