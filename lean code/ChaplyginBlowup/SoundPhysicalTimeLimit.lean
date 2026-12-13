import ChaplyginBlowup.SoundKernelSup
import ChaplyginBlowup.SoundPhysicalRHSUniform
import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.WithinUniformDerivativeLimit

/-! Pass the actual approximate evolution to each physical spatial jet.
The time derivative is valid on the closed time interval. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 13000000 in
theorem exists_soundPhysicalTimeJet_derivative {T : ℝ} (hT : 0 ≤ T)
    (U : ℕ → ℝ → List Space → L²)
    (hC : ∀ n l, ContinuousOn (fun t => U n t l) (Icc 0 T))
    (hU : ∀ n t l e, IsSpatialWeakDerivative e (U n t l) (U n t (e :: l)))
    (G : ℕ → ℝ → List (Fin 3) → L²)
    (hG : ∀ n t l, (G n t l : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPhysicalRHS l (fun j => soundBoundedMollifier n (U n t (j.map axis)) x))
    (hD : ∀ n t, t ∈ Icc 0 T → ∀ l, HasDerivWithinAt (fun s => U n s (l.map axis))
      (spatialMollifier n (G n t l)) (Icc 0 T) t) :
    let I := Icc (0:ℝ) T
    let F (n : ℕ) (l : List (Fin 3)) : C(I,Cᵇ) :=
      ⟨fun t => soundBoundedMollifier n (U n t (l.map axis)),
        (soundBoundedMollifier n).continuous.comp (continuousOn_iff_continuous_restrict.mp (hC n _))⟩
    ∀ (Z : List (Fin 3) → C(I,Cᵇ)),
      (∀ l, Tendsto (fun n => F n l) atTop (𝓝 (Z l))) →
      ∀ l, ∃ D : I → Cᵇ,
        (∀ t x, D t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (fun s => Z l (projIcc 0 T hT s)) (D t) I t := by
  intro I F Z hF l
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hSpace (j : List (Fin 3)) (s : I) (y : Space) :
      HasFDerivAt (Z j s : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i :: j) s y)) y :=
    hasFDerivAt_soundJet_of_uniform_limit F Z hF
      (fun n j' s' y' => hasFDerivAt_soundMollifiedTrajectory n (U n s') (hU n s') j' y') j s y
  have hF₀ (j : List (Fin 3)) :
      TendstoUniformly (fun n (z : I × Space) => F n j z.1 z.2)
        (fun z => Z j z.1 z.2) atTop :=
    soundJetCurve_tendstoUniformly (fun n => F n j) (Z j) (hF j)
  let Zrhs (z : I × Space) := soundPhysicalRHS l (fun j => Z j z.1 z.2)
  let Urhs (n : ℕ) (s : ℝ) := G n s l
  let d (n : ℕ) (s : ℝ) := soundBoundedMollifier n (spatialMollifier n (Urhs n s))
  have hRHS : TendstoUniformly
      (fun n (z : I × Space) => soundPhysicalRHS l (fun j => F n j z.1 z.2)) Zrhs atTop :=
    tendstoUniformly_soundPhysicalRHS _ _ hF₀
      (fun j => ⟨‖Z j‖,(show 0 ≤ dist (Z j) 0 from dist_nonneg),fun z =>
        ((Z j z.1).norm_coe_le_norm z.2).trans ((Z j).norm_coe_le_norm z.1)⟩) l
  obtain ⟨B,hB,hLip⟩ := exists_soundPhysicalRHS_uniformSpatialLipschitz Z hSpace l
  have hConv : TendstoUniformly (fun n (z : I × Space) => d n z.1 z.2) Zrhs atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hScale : Tendsto (fun n => 2*B*smoothingRadius n) atTop (𝓝 0) := by
      simpa only [mul_zero] using smoothingRadius_zero.const_mul (2*B)
    filter_upwards [Metric.tendstoUniformly_iff.mp hRHS (ε/2) (half_pos hε),
      (tendsto_order.mp hScale).2 (ε/2) (half_pos hε)] with n hn hSize z
    let f (y : Space) := soundPhysicalRHS l (fun j => F n j z.1 y)
    have hf : Continuous f := continuous_soundPhysicalRHS _ (fun j => (F n j z.1).continuous) l
    have hRep : (Urhs n z.1 : Space → AcousticFibre) =ᵐ[volume] f :=
      hG n z.1 l
    have hNear (y : Space) : ‖f y-Zrhs (z.1,y)‖ ≤ ε/2 := by
      rw [← dist_eq_norm (f y) (Zrhs (z.1,y)), dist_comm]
      exact (hn (z.1,y)).le
    have hErr := soundDoubleMollifier_error_le n (Urhs n z.1) hf hRep
      (half_pos hε).le hB hNear (hLip z.1) z.2
    rw [dist_comm,dist_eq_norm]
    exact hErr.trans_lt ((add_lt_add_of_le_of_lt le_rfl hSize).trans_eq (add_halves ε))
  have hY (s : I) : ∃ Y : Cᵇ, Tendsto (fun n => d n s) atTop (𝓝 Y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    have hε' : 0 < ε/4 := div_pos hε (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hConv (ε/4) hε')
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsmall : ‖d m s-d n s‖ ≤ ε/2 := by
      apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
      intro y
      change ‖d m s y-d n s y‖ ≤ ε/2
      rw [show d m s y-d n s y = (d m s y-Zrhs (s,y))+(Zrhs (s,y)-d n s y) by abel]
      have h1 : ‖d m s y-Zrhs (s,y)‖ ≤ ε/4 := by
        rw [← dist_eq_norm (d m s y) (Zrhs (s,y)), dist_comm]
        exact (hN m hm (s,y)).le
      have h2 : ‖Zrhs (s,y)-d n s y‖ ≤ ε/4 := by
        simpa only [dist_eq_norm] using (hN n hn (s,y)).le
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    exact hsmall.trans_lt (half_lt_self hε)
  choose D hDLimit using hY
  have hDRep (s : I) (y : Space) : D s y = Zrhs (s,y) :=
    tendsto_nhds_unique
      (((BoundedContinuousFunction.lipschitz_eval_const y).continuous.tendsto (D s)).comp (hDLimit s))
      (hConv.tendsto_at (s,y))
  refine ⟨D,hDRep,fun t => ?_⟩
  let f (n : ℕ) (s : ℝ) := soundBoundedMollifier n (U n s (l.map axis))
  let g (s : ℝ) := Z l (projIcc 0 T hT s)
  let b (s : ℝ) := D (projIcc 0 T hT s)
  have hPoint (s : ℝ) (hs : s ∈ I) : Tendsto (fun n => f n s) atTop (𝓝 (g s)) := by
    let s' : I := ⟨s,hs⟩
    have h : Tendsto (fun n => F n l s') atTop (𝓝 (Z l s')) :=
      ((ContinuousMap.evalCLM ℝ s').continuous.tendsto (Z l)).comp (hF l)
    change Tendsto (fun n => f n s) atTop (𝓝 (Z l (projIcc 0 T hT s)))
    rw [projIcc_of_mem hT hs]
    exact h
  have hDu (n : ℕ) (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (f n) (d n s) I s :=
    (soundBoundedMollifier n).hasFDerivAt.comp_hasDerivWithinAt s (hD n s hs l)
  have hOn : TendstoUniformlyOn d b atTop I := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hConv (ε/2) (half_pos hε)] with n hn s hs
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro y
    change ‖D (projIcc 0 T hT s) y-d n s y‖ ≤ ε/2
    rw [projIcc_of_mem hT hs,hDRep]
    simpa only [dist_eq_norm] using (hn ((⟨s,hs⟩ : I),y)).le
  let L := smulRightL ℝ ℝ Cᵇ (ContinuousLinearMap.id ℝ ℝ)
  have hDer := ChaplyginBlowup.hasFDerivWithinAt_of_uniform_derivative_limit (convex_Icc 0 T)
    (L.uniformContinuous.comp_tendstoUniformlyOn hOn)
    (fun n s hs => (hDu n s hs).hasFDerivWithinAt) hPoint t.property
  have hDer' : HasDerivWithinAt g (L (b t) 1) I (t : ℝ) := hDer.hasDerivWithinAt
  have hEval : L (b t) 1 = D t := by
    change (1:ℝ) • D (projIcc 0 T hT t) = D t
    rw [one_smul, projIcc_of_mem hT t.property]
  rw [hEval] at hDer'
  exact hDer'

end ChaplyginBlowup.Acoustic
