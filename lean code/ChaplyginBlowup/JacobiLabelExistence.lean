import ChaplyginBlowup.JacobiLabelForms
import ChaplyginBlowup.JacobiMassBound
import ChaplyginBlowup.LagrangianFlowConstraint

/-! Existence and estimates for the actual two-source Jacobi variational problem in labels. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Interval RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz

/-- In the mass-scaled displacement coordinates, the allowed tests have
two zero time traces and vanishing Piola divergence. -/
def isJacobiLabelTest {T : ℝ} (X : SpaceTime → Space) (z : Graph T SpatialL2) : Prop :=
  z ∈ H10 (E := SpatialL2) T ∧
    ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
      (∫ a, ⟪inverseFlowJacobian X (t, a) (z.fst t a), gradient φ a⟫) = 0

/-- The variational equation with the two physical sources in label coordinates. -/
def solvesJacobiLabel {T : ℝ} (X v : SpaceTime → Space) (ρ b : SpaceTime → ℝ)
    (G₀ G₁ : SpaceTime → Space) (z : Graph T SpatialL2) : Prop :=
  isJacobiLabelTest X z ∧
    ∀ w : Graph T SpatialL2, isJacobiLabelTest X w →
      jacobiLabelForm X v ρ b z w = jacobiLabelSources X ρ G₀ G₁ w

private theorem exists_normalisedJacobiSource {T : ℝ} (hT : 0 ≤ T)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {G : SpaceTime → Space} (hG : MemLp G 2 (slabMassMeasure T ρ)) :
    ∃ g : TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        g t a = Real.sqrt (lagrangianMass X ρ (t, a)) • G (flowLift X (t, a))) ∧
      ‖g‖ = Real.sqrt (∫ y, ‖G y‖ ^ 2 ∂slabMassMeasure T ρ) := by
  obtain ⟨g, hg, hNorm⟩ := sqrtMassVelocity_bochner_energy hT hpres hwm hwp hG
  have hRaw := (sqrtMassVelocity_energy hpres hwm hwp hG).1
  rw [slabVolume_eq_prod] at hRaw
  refine ⟨g, ?_, by rw [← hNorm, Real.sqrt_sq (norm_nonneg _)]⟩
  filter_upwards [hg, l2Slice_ae hRaw] with t ht hta
  exact ht ▸ hta

set_option maxHeartbeats 5500000 in
/-- The actual signed coefficients and the actual Piola constraint give a
unique mass-scaled displacement for the two physical sources. -/
theorem exists_jacobiLabelDisplacement_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hXm : Measurable X)
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hbij : ∀ t ∈ Ioo 0 T, Function.Bijective fun a => X (t, a))
    {c C Kγ Kv K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρ₀ : ∀ a, c ≤ ρ (0, a) ∧ ρ (0, a) ≤ C)
    {Bγ : ℝ → ℝ} (hBγ : IntervalIntegrable Bγ volume 0 T)
    (hγ_maj : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ Bγ t)
    (hKγ : 0 ≤ Kγ) (hγ_bound : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ Kγ)
    (hKv : 0 ≤ Kv)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hκ : 0 < κ)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hKbd : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hCb : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q, q⟫ ≤ k * ‖q‖ ^ 2)
    {G₀ G₁ : SpaceTime → Space} (hG₀ : MemLp G₀ 2 (slabMassMeasure T ρ))
    (hG₁ : MemLp G₁ 2 (slabMassMeasure T ρ)) :
    let a := (T / Real.pi) * Real.exp ((∫ s in 0..T, Bγ s) / 2)
    κ ≤ 1 - k * a ^ 2 - b₀ * a - c₀ * a ^ 2 →
    ∃ M : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2,
      (∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        M u t x = massScaleLabelPath X ρ u t x) ∧
      ∃ z : Graph T SpatialL2, solvesJacobiLabel X v ρ b G₀ G₁ z ∧
        ‖M z.fst‖ ≤ a * ‖M z.snd‖ ∧
        ‖M z.snd‖ ≤ (a * Real.sqrt (∫ y, ‖G₀ y‖ ^ 2 ∂slabMassMeasure T ρ) +
          Real.sqrt (∫ y, ‖G₁ y‖ ^ 2 ∂slabMassMeasure T ρ)) / κ ∧
        ∀ z' : Graph T SpatialL2, solvesJacobiLabel X v ρ b G₀ G₁ z' → z' = z := by
  intro a hMargin
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : S ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hDet (z : SpaceTime) (hz : z ∈ S) :
      0 ≤ (Piola.jacobian (fun b => X (z.1, b)) z.2).det :=
    (flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit (a := z.2)
      (fun t ht => hSlab ⟨ht, mem_univ _⟩) (Ioo_subset_Icc_self hz.1)).le
  have hPres := measurePreserving_flowLift_mass_of_differentiableAt hXm
    (fun z hz => (hX.contDiffAt (hO.mem_nhds (hOs hz))).differentiableAt (by norm_num)) hbij hDet hρm
    (fun y hy => (hρpos y (hUs hy)).le)
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      0 < lagrangianMass X ρ (t, a) ∧ lagrangianMass X ρ (t, a) ≤ C * Real.exp (∫ s in 0..T, Bγ s) :=
    lagrangianMass_pos_le_of_flow_of_contDiffTwo hT.le hO hU hX hv hρ hρpos hmap hflow hinit hSlab
      (fun x => (hρ₀ x).2) hBγ hγ_maj t ht a
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => (hw z.1 (Ioo_subset_Icc_self hz.1) z.2).1
  have hXq := quasiMeasurePreserving_flowLift_volume hPres hwm hwp
  obtain ⟨Q, hQ⟩ := exists_flowSolenoidalConstraint_of_contDiffTwo hKv hO hU hX hv hmap hflow hinit hSlab hA
  obtain ⟨M, hM, hP⟩ := exists_lagrangianMass_poincare_of_flow_of_contDiffTwo hT hO hU hX hv hρ hρpos hmap hflow
    hinit hSlab hc (fun a => (hρ₀ a).1) hBγ hγ_maj hKγ hγ_bound
  obtain ⟨K, B, D, hB, hD, hK, hRep⟩ := exists_jacobiSlabOperators_of_contDiffTwo hK₀ hb₀ hc₀ hU hUs hXq hv hρ
    (fun y hy => (hρpos y hy).ne') hbm hKbd hb hCb hQuadratic
  obtain ⟨g₀, hG₀repr, hG₀norm⟩ := exists_normalisedJacobiSource hT.le hPres hwm hwp hG₀
  obtain ⟨g₁, hG₁repr, hG₁norm⟩ := exists_normalisedJacobiSource hT.le hPres hwm hwp hG₁
  let V : Submodule ℝ (Graph T SpatialL2) := constrainedH10 Q
  have hV : V ≤ H10 T := inf_le_left
  have hTest (z : Graph T SpatialL2) : z ∈ V ↔ isJacobiLabelTest X z :=
    (mem_constrainedH10 Q z).trans (and_congr Iff.rfl (hQ z.fst))
  have hScale (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), M u t a = massScaleLabelPath X ρ u t a :=
    hM u
  have hCoefs (z w : V) : jacobiLabelForm X v ρ b (z : Graph T SpatialL2) (w : Graph T SpatialL2) =
      jacobiForm V M K B D z w :=
    jacobiLabelForm_eq V M K B D hScale hRep z w
  have hSource (w : V) : jacobiLabelSources X ρ G₀ G₁ (w : Graph T SpatialL2) =
      -⟪g₀, massValue V M w⟫ + ⟪g₁, massDerivative V M w⟫ := by
    simp only [jacobiLabelSources, massValue_apply, massDerivative_apply,
      labelPairing_eq_inner hG₀repr (hScale (w : Graph T SpatialL2).fst),
      labelPairing_eq_inner hG₁repr (hScale (w : Graph T SpatialL2).snd)]
  let m := Real.sqrt (C * Real.exp (∫ s in 0..T, Bγ s))
  have hm : 0 < m := Real.sqrt_pos.2 (mul_pos hC (Real.exp_pos _))
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (Real.exp_pos _).le
  have hMlo (u : TimeL2 T SpatialL2) : ‖u‖ ≤ m * ‖M u‖ :=
    lagrangianMassMultiplier_norm_lower hw M hM u
  have hPa (z : V) : ‖massValue V M z‖ ≤ a * ‖massDerivative V M z‖ := hP _ (hV z.property)
  have hMargin' : κ ≤ 1 - k * a ^ 2 - ‖B‖ * a - ‖D‖ * a ^ 2 :=
    hMargin.trans (by linarith [mul_le_mul_of_nonneg_right hB ha, mul_le_mul_of_nonneg_right hD (sq_nonneg a)])
  obtain ⟨z, hz, hp, hd, huniq⟩ := exists_jacobi_variational_two_sources hT V hV
    (isClosed_constrainedH10 Q) M K B D ha hk hκ hm hMlo hK hPa hMargin' g₀ g₁
  refine ⟨M, hM, (z : Graph T SpatialL2), ⟨(hTest _).mp z.property, ?_⟩, hp, ?_, ?_⟩
  · intro w hw
    let w₀ : V := ⟨w, (hTest _).mpr hw⟩
    exact (hCoefs z w₀).trans ((hz w₀).trans (hSource w₀).symm)
  · simpa only [massDerivative_apply, hG₀norm, hG₁norm] using hd
  · intro z' hz'
    let z₀ : V := ⟨z', (hTest _).mpr hz'.1⟩
    have hEq (w : V) : jacobiForm V M K B D z₀ w =
        -⟪g₀, massValue V M w⟫ + ⟪g₁, massDerivative V M w⟫ :=
      (hCoefs z₀ w).symm.trans ((hz'.2 w ((hTest _).mp w.property)).trans (hSource w))
    exact congrArg Subtype.val (huniq z₀ hEq)

theorem exists_jacobiLabelDisplacement {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hXm : Measurable X)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hbij : ∀ t ∈ Ioo 0 T, Function.Bijective fun a => X (t, a))
    {c C Kγ Kv K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρ₀ : ∀ a, c ≤ ρ (0, a) ∧ ρ (0, a) ≤ C)
    {Bγ : ℝ → ℝ} (hBγ : IntervalIntegrable Bγ volume 0 T)
    (hγ_maj : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ Bγ t)
    (hKγ : 0 ≤ Kγ) (hγ_bound : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ Kγ)
    (hKv : 0 ≤ Kv)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hκ : 0 < κ)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hKbd : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hCb : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q, q⟫ ≤ k * ‖q‖ ^ 2)
    {G₀ G₁ : SpaceTime → Space} (hG₀ : MemLp G₀ 2 (slabMassMeasure T ρ))
    (hG₁ : MemLp G₁ 2 (slabMassMeasure T ρ)) :
    let a := (T / Real.pi) * Real.exp ((∫ s in 0..T, Bγ s) / 2)
    κ ≤ 1 - k * a ^ 2 - b₀ * a - c₀ * a ^ 2 →
    ∃ M : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2,
      (∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        M u t x = massScaleLabelPath X ρ u t x) ∧
      ∃ z : Graph T SpatialL2, solvesJacobiLabel X v ρ b G₀ G₁ z ∧
        ‖M z.fst‖ ≤ a * ‖M z.snd‖ ∧
        ‖M z.snd‖ ≤ (a * Real.sqrt (∫ y, ‖G₀ y‖ ^ 2 ∂slabMassMeasure T ρ) +
          Real.sqrt (∫ y, ‖G₁ y‖ ^ 2 ∂slabMassMeasure T ρ)) / κ ∧
        ∀ z' : Graph T SpatialL2, solvesJacobiLabel X v ρ b G₀ G₁ z' → z' = z :=
  exists_jacobiLabelDisplacement_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hXm
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hρm
    hρpos hmap hflow hinit hSlab hUs hbij hc hC hρ₀ hBγ hγ_maj hKγ hγ_bound hKv hA hK₀ hb₀ hc₀ hk hκ
    hbm hKbd hb hCb hQuadratic hG₀ hG₁

end ChaplyginBlowup.Acoustic
