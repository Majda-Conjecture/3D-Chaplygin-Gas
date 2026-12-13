import ChaplyginBlowup.LagrangianMassReference
import ChaplyginBlowup.LagrangianMassOperatorBounds
import ChaplyginBlowup.TimeSpaceMassPoincare

/-! The two-endpoint estimate with the actual Lagrangian mass multiplier. -/

noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Interval NNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

section Scalar

variable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure α)

private theorem norm_scalarOperator_le (c : ℝ) : ‖c • (1 : E →L[ℝ] E)‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have h : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := norm_id_le
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans_eq (mul_one _)

private theorem slabScalarMultiplier_bounded {T : ℝ} (m : ℝ → α → ℝ) {C : ℝ}
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (m t) μ)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, |m t x| ≤ C) (t : ℝ) :
    MemLp (fun x => if t ∈ Icc 0 T then m t x • (1 : E →L[ℝ] E) else 0) ∞ μ := by
  by_cases ht : t ∈ Icc 0 T
  · simp only [if_pos ht]
    have hmeas : AEStronglyMeasurable (fun x => m t x • (1 : E →L[ℝ] E)) μ :=
      (hm t ht).smul aestronglyMeasurable_const
    apply memLp_top_of_bound hmeas C
    exact Eventually.of_forall fun x => (norm_scalarOperator_le (E := E) _).trans (hb t ht x)
  · simpa only [if_neg ht] using (memLp_top_const (μ := μ) (0 : E →L[ℝ] E))

set_option maxHeartbeats 600000 in
private theorem exists_massMultiplier_of_reference {T : ℝ} (hT : 0 < T)
    (m : ℝ → α → ℝ) (n : α → ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (m t) μ)
    (hn : AEStronglyMeasurable n μ)
    (hmpos : ∀ t ∈ Icc 0 T, ∀ x, 0 < m t x) (hnpos : ∀ x, 0 < n x)
    (hbounded : ∀ t ∈ Icc 0 T, ∀ x, m t x ≤ C)
    (hCompare : ∀ t ∈ Icc 0 T, ∀ x, n x ≤ m t x ∧ m t x ≤ r * n x)
    {L : ℝ≥0} (hLip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x,
      |m s x - m t x| ≤ L * dist s t) :
    ∃ M : TimeL2 T (Lp E 2 μ) →L[ℝ] TimeL2 T (Lp E 2 μ),
      (∀ u : TimeL2 T (Lp E 2 μ), ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ,
        (M u t) x = m t x • u t x) ∧
      ∀ g : Graph T (Lp E 2 μ), g ∈ H10 T →
        ‖M g.fst‖ ≤ ((T / Real.pi) * r) * ‖M g.snd‖ := by
  let A (t : ℝ) (x : α) : E →L[ℝ] E := if t ∈ Icc 0 T then m t x • 1 else 0
  have hApply (t : ℝ) (ht : t ∈ Icc 0 T) (x : α) : A t x = m t x • 1 := if_pos ht
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (x : α) : |m t x| ≤ C :=
    (abs_of_pos (hmpos t ht x)).trans_le (hbounded t ht x)
  have hA (t : ℝ) : MemLp (A t) ∞ μ := slabScalarMultiplier_bounded μ m hm hb t
  have hA_lip : LipschitzOnWith L (spatialCoefficient A hA) (Ioc 0 T) := by
    apply spatialCoefficient_lipschitzOnWith
    intro s hs t ht
    have hs' := Ioc_subset_Icc_self hs
    have ht' := Ioc_subset_Icc_self ht
    filter_upwards with a
    rw [hApply s hs' a, hApply t ht' a, ← sub_smul]
    exact (norm_scalarOperator_le _).trans (hLip s hs' t ht' a)
  have htime : MemLp (spatialCoefficient A hA) ∞ (timeMeasure T) :=
    spatialCoefficient_memLp_time A hA hA_lip.continuousOn hC (fun t ht =>
      Eventually.of_forall fun x => by
        have ht' := Ioc_subset_Icc_self ht
        rw [hApply t ht' x]
        exact (norm_scalarOperator_le _).trans (hb t ht' x))
  let B (x : α) : E →L[ℝ] E := n x • 1
  have hB : MemLp B ∞ μ := by
    have hBm : AEStronglyMeasurable B μ := hn.smul aestronglyMeasurable_const
    refine memLp_top_of_bound hBm C (Eventually.of_forall fun x => ?_)
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    exact (norm_scalarOperator_le _).trans <|
      (abs_of_pos (hnpos x)).trans_le ((hCompare 0 h0 x).1.trans (hbounded 0 h0 x))
  let M := spaceTimeCoefficient A hA htime
  refine ⟨M, ?_, ?_⟩
  · intro u
    filter_upwards [spaceTimeCoefficient_ae A hA htime u, ae_restrict_mem measurableSet_Ioc] with t ht hs
    change (M u) t = _ at ht
    rw [ht]
    unfold spatialCoefficient
    filter_upwards [operatorFieldOnL2_ae μ ((hA t).toLp (A t)) (u t), (hA t).coeFn_toLp]
      with x hx hrep
    rw [hx, hrep, hApply t (Ioc_subset_Icc_self hs) x]
    simp only [smul_apply, one_apply_eq_self]
  · intro g hg
    have hlo : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ v, ‖B x v‖ ≤ ‖A t x v‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := Ioc_subset_Icc_self ht
      refine Eventually.of_forall fun x v => ?_
      rw [hApply t ht' x]
      simp only [B, smul_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hnpos x), abs_of_pos (hmpos t ht' x)]
      exact mul_le_mul_of_nonneg_right (hCompare t ht' x).1 (norm_nonneg _)
    have hhi : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ v, ‖A t x v‖ ≤ r * ‖B x v‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := Ioc_subset_Icc_self ht
      refine Eventually.of_forall fun x v => ?_
      rw [hApply t ht' x]
      simp only [B, smul_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hnpos x), abs_of_pos (hmpos t ht' x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hCompare t ht' x).2 (norm_nonneg _)
    exact H10_spaceTimeCoefficient_poincare hT A B hA hB htime hr hlo hhi hg

end Scalar

set_option maxHeartbeats 900000 in
/-- The physical inverse-square-root mass defines the Bochner multiplier in
the two-endpoint Poincaré inequality with the exact factor from the draft. -/
theorem exists_lagrangianMass_poincare_multiplier {T : ℝ} (hT : 0 < T)
    {X : SpaceTime → Space} {ρ γ : SpaceTime → ℝ} {B : ℝ → ℝ}
    (hρ : ∀ a : Space, 0 < ρ (0, a))
    (hcont : ContinuousOn (lagrangianMass X ρ) (Icc 0 T ×ˢ (univ : Set Space)))
    (hformula : ∀ t ∈ Icc 0 T, ∀ a : Space, lagrangianMass X ρ (t, a) =
      ρ (0, a) * Real.exp (accumulatedMassResidual (fun s => γ (flowLift X (s, a))) t))
    (hγ : ∀ a : Space, IntervalIntegrable (fun t => γ (flowLift X (t, a))) volume 0 T)
    (hB : IntervalIntegrable B volume 0 T)
    (hmajor : ∀ t ∈ Icc 0 T, ∀ a : Space, |γ (flowLift X (t, a))| ≤ B t)
    {C : ℝ} (hC : 0 ≤ C)
    (hbounded : ∀ t ∈ Icc 0 T, ∀ a, (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ ≤ C)
    {L : ℝ≥0}
    (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ a,
      |(Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹ -
        (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹| ≤ L * dist s t) :
    let E := Lp Space 2 (volume : Measure Space)
    ∃ M : TimeL2 T E →L[ℝ] TimeL2 T E,
      (∀ u : TimeL2 T E, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (M u t) a = (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ • (u t a)) ∧
      ∀ g : Graph T E, g ∈ H10 T →
        ‖M g.fst‖ ≤ ((T / Real.pi) * Real.exp ((∫ s in 0..T, B s) / 2)) * ‖M g.snd‖ := by
  intro E
  let m (t : ℝ) (a : Space) := (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : 0 < lagrangianMass X ρ (t, a) := by
    rw [hformula t ht a]
    exact mul_pos (hρ a) (Real.exp_pos _)
  have hmpos (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : 0 < m t a :=
    inv_pos.mpr (Real.sqrt_pos.mpr (hpos t ht a))
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (m t) (volume : Measure Space) := by
    have hc : Continuous fun a : Space => lagrangianMass X ρ (t, a) :=
      continuousOn_univ.mp (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ha => ⟨ht, ha⟩))
    exact ((Real.continuous_sqrt.comp hc).inv₀
      (fun a => (Real.sqrt_pos.mpr (hpos t ht a)).ne')).aestronglyMeasurable
  obtain ⟨n, hn, hnpos, hcmp⟩ :=
    exists_measurable_reference_mass_multiplier hT.le hρ hcont hformula hγ hB hmajor
  exact exists_massMultiplier_of_reference (E := Space) volume hT m n hC (Real.exp_pos _).le
    hm hn.aestronglyMeasurable hmpos hnpos hbounded hcmp hlip

set_option maxHeartbeats 900000 in
/-- The comparison multiplier for an actual initialized smooth background
flow, with the residual computed from its continuity equation. -/
theorem exists_lagrangianMass_poincare_of_flow_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ z ∈ U, 0 < ρ z) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c : ℝ} (hc : 0 < c) (hρ₀ : ∀ a, c ≤ ρ (0, a))
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 T)
    (hBγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ B t)
    {K : ℝ} (hK : 0 ≤ K)
    (hKγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ K) :
    let E := Lp Space 2 (volume : Measure Space)
    ∃ M : TimeL2 T E →L[ℝ] TimeL2 T E,
      (∀ u : TimeL2 T E, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (M u t) a = (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ • (u t a)) ∧
      ∀ g : Graph T E, g ∈ H10 T →
        ‖M g.fst‖ ≤ ((T / Real.pi) * Real.exp ((∫ s in 0..T, B s) / 2)) * ‖M g.snd‖ := by
  intro E
  let γ := relativeMassResidual ρ v
  let C₀ := c * Real.exp (-(∫ s in 0..T, B s))
  let C := (Real.sqrt C₀)⁻¹
  have hC₀ : 0 < C₀ := mul_pos hc (Real.exp_pos _)
  have hC : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr hC₀)
  have hρne (z : SpaceTime) (hz : z ∈ U) := (hρpos z hz).ne'
  have hIn (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : (t, a) ∈ O := hSlab ⟨ht, mem_univ _⟩
  have hFormula (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      lagrangianMass X ρ (t, a) =
        ρ (0, a) * Real.exp (accumulatedMassResidual (fun s => γ (flowLift X (s, a))) t) :=
    lagrangianMass_eq_initial_mul_exp_of_contDiffTwo hO hU hX hv hρ hρne hmap hflow hinit (fun s hs => hIn s hs a) ht
  have hXl : ContinuousOn (flowLift X) O := continuous_fst.continuousOn.prodMk hX.continuousOn
  have hγC := ((relativeMassResidual_contDiffOn_one_of_two hU hρ hv hρne).continuousOn.comp hXl hmap)
  have hi (a : Space) : IntervalIntegrable (fun s => γ (flowLift X (s, a))) volume 0 T :=
    (hγC.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => hIn s hs a)).intervalIntegrable_of_Icc hT.le
  have hlo (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      C₀ ≤ lagrangianMass X ρ (t, a) := by
    let g (s : ℝ) := γ (flowLift X (s, a))
    have hosc := accumulatedMassResidual_oscillation hT.le (hi a) hB (fun s hs => hBγ s hs a) ht
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
    have hprim : |accumulatedMassResidual g t| ≤ ∫ s in 0..T, B s := by
      simpa only [accumulatedMassResidual, intervalIntegral.integral_same, zero_sub, abs_neg]
        using hosc
    have hExp : Real.exp (-(∫ s in 0..T, B s)) ≤ Real.exp (accumulatedMassResidual g t) :=
      Real.exp_le_exp.mpr (abs_le.mp hprim).1
    rw [hFormula t ht a]
    exact mul_le_mul (hρ₀ a) hExp (Real.exp_pos _).le (hc.le.trans (hρ₀ a))
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : 0 < lagrangianMass X ρ (t, a) :=
    hC₀.trans_le (hlo t ht a)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ ≤ C :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr (hw t ht a)) (Real.sqrt_pos.mpr hC₀)).mpr
      (Real.sqrt_le_sqrt (hlo t ht a))
  have hContinuity : EqOn (materialDerivative v ρ)
      (fun y => (γ y - spatialDivergence v y) * ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hρne y hy)
  let L : ℝ≥0 := ⟨K / 2 * C, mul_nonneg (div_nonneg hK (by norm_num)) hC.le⟩
  have hlip (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      |(Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹ -
        (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹| ≤ L * dist s t :=
    inverseSqrtMass_time_lipschitz_of_contDiffTwo hO hU hX (hv.of_le (by norm_num)) (hρ.of_le (by norm_num)) hmap hflow hContinuity
      (fun r hr => hIn r hr a) hK (fun r hr => hw r hr a)
      (fun r hr => hKγ r hr a) (fun r hr => hbound r hr a) hs ht
  exact exists_lagrangianMass_poincare_multiplier hT (fun a => hc.trans_le (hρ₀ a))
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap).mono hSlab)
    hFormula hi hB hBγ hC.le hbound hlip

theorem exists_lagrangianMass_poincare_of_flow {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ z ∈ U, 0 < ρ z) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c : ℝ} (hc : 0 < c) (hρ₀ : ∀ a, c ≤ ρ (0, a))
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 T)
    (hBγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ B t)
    {K : ℝ} (hK : 0 ≤ K)
    (hKγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ K) :
    let E := Lp Space 2 (volume : Measure Space)
    ∃ M : TimeL2 T E →L[ℝ] TimeL2 T E,
      (∀ u : TimeL2 T E, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (M u t) a = (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ • (u t a)) ∧
      ∀ g : Graph T E, g ∈ H10 T →
        ‖M g.fst‖ ≤ ((T / Real.pi) * Real.exp ((∫ s in 0..T, B s) / 2)) * ‖M g.snd‖ :=
  exists_lagrangianMass_poincare_of_flow_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hρpos hmap hflow hinit hSlab hc hρ₀ hB hBγ hK hKγ

end ChaplyginBlowup.Acoustic
