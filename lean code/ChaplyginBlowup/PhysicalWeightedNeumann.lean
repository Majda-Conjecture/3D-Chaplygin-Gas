import ChaplyginBlowup.WeightedNeumann
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.AcousticTimeTestGraph
import ChaplyginBlowup.AcousticWeakWeight
import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.ProductL2Slices

/-! The spatial conjugating weight creates a physical zero-order error
on the actual velocity and mass perturbation. Its trace-to-source norm
has the required square-root time factor. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def physicalWeightError (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  let g := conjugatingLogGradient a R z.2
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let A := (energyPairMap.comp (inl ℝ ℝ Space)).comp ((innerSL ℝ g).comp Q)
  let B := (energyPairMap.comp (inr ℝ ℝ Space)).comp (P.smulRight g)
  ⟪v z,g⟫ • (ContinuousLinearMap.id ℝ AcousticFibre)-(c z)⁻¹ • A-(c z)^3 • B

set_option maxHeartbeats 2400000 in
theorem physicalWeightError_aestronglyMeasurable (a : ℝ) {R : ℝ} (hR : 0 < R)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {μ : Measure SpaceTime}
    (hc : Measurable c) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (physicalWeightError a R c v) μ := by
  let g (z : SpaceTime) := conjugatingLogGradient a R z.2
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let A (z : SpaceTime) :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp ((innerSL ℝ (g z)).comp Q)
  let B (z : SpaceTime) := (energyPairMap.comp (inr ℝ ℝ Space)).comp (P.smulRight (g z))
  have hg : Continuous g := (conjugatingLogGradient_contDiff a hR).continuous.comp continuous_snd
  have hA : Continuous A :=
    continuous_const.clm_comp (((innerSL ℝ (E := Space)).continuous.comp hg).clm_comp continuous_const)
  have hB : Continuous B := by
    change Continuous (fun z => (energyPairMap.comp (inr ℝ ℝ Space)).comp
      (((toSpanSingletonLIE ℝ Space) (g z)).comp P))
    exact continuous_const.clm_comp
      (((toSpanSingletonLIE ℝ Space).continuous.comp hg).clm_comp continuous_const)
  change AEStronglyMeasurable (fun z => ⟪v z,g z⟫_ℝ • (ContinuousLinearMap.id ℝ AcousticFibre) -
    (c z)⁻¹ • A z-(c z)^3 • B z) μ
  have hInner : AEStronglyMeasurable (fun z => ⟪v z,g z⟫_ℝ) μ :=
    hv.inner (𝕜 := ℝ) hg.aestronglyMeasurable
  have h₁ : AEStronglyMeasurable
      (fun z => ⟪v z,g z⟫_ℝ • (ContinuousLinearMap.id ℝ AcousticFibre)) μ := by
    change AEStronglyMeasurable ((fun z => ⟪v z,g z⟫_ℝ) •
      (fun _ : SpaceTime => ContinuousLinearMap.id ℝ AcousticFibre)) μ
    exact hInner.smul aestronglyMeasurable_const
  have h₂ : AEStronglyMeasurable (fun z => (c z)⁻¹ • A z) μ :=
    hc.inv.aestronglyMeasurable.smul hA.aestronglyMeasurable
  have h₃ : AEStronglyMeasurable (fun z => (c z)^3 • B z) μ :=
    (hc.aestronglyMeasurable.pow 3).smul hB.aestronglyMeasurable
  exact (h₁.sub h₂).sub h₃

theorem physicalWeightError_apply (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) (U : AcousticFibre) :
    let g := conjugatingLogGradient a R z.2
    let b := ⟪v z,g⟫
    physicalWeightError a R c v z U =
      energyPairMap (b*U.fst-(c z)⁻¹*⟪g,U.snd⟫,b • U.snd-((c z)^3*U.fst) • g) := by
  intro g b
  have hU : U = energyPairMap (U.fst,U.snd) := by
    change U = WithLp.toLp 2 (WithLp.ofLp U)
    exact (WithLp.toLp_ofLp 2 U).symm
  change b • U-(c z)⁻¹ • energyPairMap (⟪g,U.snd⟫,0)-
    (c z)^3 • energyPairMap (0,U.fst • g) = _
  nth_rw 1 [hU]
  simp only [← map_smul,← map_sub,Prod.smul_mk,Prod.mk_sub_mk,smul_zero,sub_zero,smul_eq_mul,
    smul_smul,mul_zero]

private theorem pair_scalar_norm (p : ℝ) : ‖energyPairMap (p,0)‖ = ‖p‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖p‖^2+‖(0:Space)‖^2) = _
  simp [Real.sqrt_sq_eq_abs]

private theorem pair_vector_norm (v : Space) : ‖energyPairMap (0,v)‖ = ‖v‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖(0:ℝ)‖^2+‖v‖^2) = _
  simp

set_option maxHeartbeats 4900000 in
/-- Convert the scalar mass source to the argument whose product with
`c⁻²` enters the acoustic mass equation. -/
def massToSoundDrive (c : ℝ) : AcousticFibre →L[ℝ] AcousticFibre :=
  c^2 • ((energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space))+
    ((energyPairMap.comp (inr ℝ ℝ Space)).comp (WithLp.sndL 2 ℝ ℝ Space))

theorem massToSoundDrive_apply (c : ℝ) (f : AcousticFibre) :
    massToSoundDrive c f = energyPairMap (c^2*f.fst,f.snd) := by
  simp only [massToSoundDrive,smul_apply,add_apply,comp_apply,inl_apply,inr_apply,
    WithLp.fstL_apply,WithLp.sndL_apply,← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,
    smul_eq_mul,smul_zero,add_zero,zero_add]

theorem exists_massToSoundDrive_L2 {T : ℝ} (c : SpaceTime → ℝ) {C : ℝ}
    (hc : AEStronglyMeasurable c ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), |c z| ≤ C) :
    let F := JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space)
    ∃ L : F →L[ℝ] F, ‖L‖ ≤ C^2+1 ∧
      ∀ f : F, (L f : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod volume]
        fun z => energyPairMap (c z^2*(f z).fst,(f z).snd) := by
  intro F
  let A (z : SpaceTime) := massToSoundDrive (c z)
  have hA : AEStronglyMeasurable A ((timeMeasure T).prod volume) := by
    dsimp only [A,massToSoundDrive]
    exact ((hc.pow 2).smul aestronglyMeasurable_const).add aestronglyMeasurable_const
  have hN : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖A z‖ ≤ C^2+1 := by
    filter_upwards [hBd] with z hz
    apply opNorm_le_bound _ (by positivity)
    intro f
    have hf₁ : ‖f.fst‖ ≤ ‖f‖ := WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) f
    have hf₂ : ‖f.snd‖ ≤ ‖f‖ := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) f
    have hc₂ : c z^2 ≤ C^2 := by
      rw [← sq_abs (c z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    change ‖massToSoundDrive (c z) f‖ ≤ _
    rw [massToSoundDrive_apply]
    have h : energyPairMap (c z^2*f.fst,f.snd) =
        energyPairMap (c z^2*f.fst,0)+energyPairMap (0,f.snd) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk,add_zero,zero_add]
    rw [h]
    calc
      _ ≤ ‖energyPairMap (c z^2*f.fst,0)‖+‖energyPairMap (0,f.snd)‖ := norm_add_le _ _
      _ ≤ C^2*‖f‖+‖f‖ := by
        rw [pair_scalar_norm,pair_vector_norm,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
        exact add_le_add (mul_le_mul hc₂ hf₁ (norm_nonneg _) (sq_nonneg _)) hf₂
      _ = _ := by ring
  let hA' := memLp_top_of_bound hA (C^2+1) hN
  refine ⟨boundedL2Multiplier hA',boundedL2Multiplier_norm_le hA' (by positivity) hN,?_⟩
  intro f
  exact (boundedL2Multiplier_ae hA' f).mono fun z hz =>
    hz.trans (massToSoundDrive_apply (c z) (f z))

theorem massToSoundDrive_scalar_source {c g : ℝ} (hc : c ≠ 0) :
    (c^2)⁻¹*(c^2*g) = g := by
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc),one_mul]

theorem physicalWeightError_norm_le (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) :
    ‖physicalWeightError a R c v z‖ ≤ (‖v z‖+|c z|^3+|(c z)⁻¹|)*|a|/(2*R) := by
  let g := conjugatingLogGradient a R z.2
  have hg : ‖g‖ ≤ |a|/(2*R) := (conjugatingWeight_log_gradient_bounds a hR z.2).1
  apply opNorm_le_bound _ (by positivity)
  intro U
  let A := energyPairMap (⟪g,U.snd⟫,0)
  let B := energyPairMap (0,U.fst • g)
  have h₁ : ‖⟪v z,g⟫ • U‖ ≤ (‖v z‖*‖g‖)*‖U‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) _ _) (norm_nonneg _)
  have h₂ : ‖(c z)⁻¹ • A‖ ≤ (|(c z)⁻¹| * ‖g‖)*‖U‖ := by
    rw [norm_smul,Real.norm_eq_abs,show ‖A‖ = ‖⟪g,U.snd⟫‖ from pair_scalar_norm _,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) U) (norm_nonneg _))) (abs_nonneg _)
  have h₃ : ‖(c z)^3 • B‖ ≤ (|c z|^3*‖g‖)*‖U‖ := by
    rw [norm_smul,norm_pow,Real.norm_eq_abs,show ‖B‖ = ‖U.fst • g‖ from pair_vector_norm _,norm_smul,
      mul_comm ‖U.fst‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) U) (norm_nonneg _))
      (pow_nonneg (abs_nonneg _) 3)
  change ‖⟪v z,g⟫ • U-(c z)⁻¹ • A-(c z)^3 • B‖ ≤ _
  calc
    _ ≤ ‖⟪v z,g⟫ • U‖+‖(c z)⁻¹ • A‖+‖(c z)^3 • B‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add h₁ h₂) h₃).trans (show _ ≤ _ by
      calc
        _ = ((‖v z‖+|c z|^3+|(c z)⁻¹|)*‖g‖)*‖U‖ := by ring
        _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (norm_nonneg _))

set_option maxHeartbeats 6800000 in
theorem exists_physicalWeightError_traceMap_of_norm_bound {T a R K : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hK : 0 ≤ K) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖physicalWeightError a R c v z‖ ≤ K*|a|/(2*R)) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ∃ E : Trace T EnergySpace →L[ℝ] JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space),
      ‖E‖ ≤ (K*|a|/2)*Real.sqrt T/R ∧
      ∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E U (t,x) = physicalWeightError a R c v (t,x)
          ((traceExtension hT U t : EnergySpace) x) := by
  intro μ
  let A := physicalWeightError a R c v
  let C := K*|a|/(2*R)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : ∀ᵐ z ∂μ, ‖A z‖ ≤ C := hBd
  let hA' := memLp_top_of_bound hM C hA
  let L := boundedL2Multiplier hA'
  let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
  let E := L.comp (e.symm.toLinearIsometry.toContinuousLinearMap.comp (traceToLp hT))
  have hL : ‖L‖ ≤ C := boundedL2Multiplier_norm_le hA' hC hA
  have hTrace : ‖traceToLp (E := EnergySpace) hT‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hEn : ‖E‖ ≤ C*Real.sqrt T := by
    apply opNorm_le_bound _ (by positivity)
    intro U
    change ‖L (e.symm (traceToLp hT U))‖ ≤ _
    calc
      _ ≤ C*‖e.symm (traceToLp hT U)‖ := L.le_of_opNorm_le hL _
      _ = C*‖traceToLp hT U‖ := by rw [e.symm.norm_map]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ((traceToLp hT).le_of_opNorm_le hTrace U) hC).trans_eq
        (by ring)
  refine ⟨E,hEn.trans_eq (by dsimp [C]; ring),?_⟩
  intro U
  let f := e.symm (traceToLp hT U)
  have hf := productL2Slices_ae f
  rw [show productL2Slices f = traceToLp hT U from e.apply_symm_apply _] at hf
  have hL' := Measure.ae_ae_eq_curry_of_prod (boundedL2Multiplier_ae hA' f)
  filter_upwards [hL',hf,traceToLp_ae hT U] with t ht hfT he
  filter_upwards [ht,hfT] with x hLx hfx
  change traceToLp hT U t x = f (t,x) at hfx
  rw [he] at hfx
  exact hLx.trans (congrArg (A (t,x)) hfx.symm)

set_option maxHeartbeats 6800000 in
theorem exists_physicalWeightError_traceMap {T a R K : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hK : 0 ≤ K) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ K) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ∃ E : Trace T EnergySpace →L[ℝ] JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space),
      ‖E‖ ≤ (K*|a|/2)*Real.sqrt T/R ∧
      ∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E U (t,x) = physicalWeightError a R c v (t,x)
          ((traceExtension hT U t : EnergySpace) x) := by
  apply exists_physicalWeightError_traceMap_of_norm_bound hT hR hK c v hM
  filter_upwards [hBd] with z hz
  exact (physicalWeightError_norm_le a hR c v z).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (by positivity))

set_option maxHeartbeats 5600000 in
theorem exists_physicalWeightedInverse {T a R K I : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hK : 0 ≤ K) (hI : 0 ≤ I) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ K)
    (G : JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space) →L[ℝ] Trace T EnergySpace)
    (hG : ‖G‖ ≤ I) (hSmall : I*((K*|a|/2)*Real.sqrt T/R) ≤ 1/2) :
    let F := JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space)
    ∃ (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
      ‖L‖ ≤ 2*I ∧
      (∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E U (t,x) = physicalWeightError a R c v (t,x) ((traceExtension hT U t : EnergySpace) x)) ∧
      ∀ f, L f = G (f+E (L f)) ∧ ∀ U, U = G (f+E U) → U = L f := by
  intro F
  obtain ⟨E,hE,hRep⟩ := exists_physicalWeightError_traceMap hT hR hK c v hM hBd
  obtain ⟨L,hL,hEq⟩ := exists_weightedNeumannInverse G E hI hG hE hSmall
  exact ⟨E,L,hL,hRep,hEq⟩

theorem exists_radius_for_weighted_inverse_and_coercivity {T a I K V M Cinv κ : ℝ}
    (hT : 0 ≤ T) (hI : 0 ≤ I) (hK : 0 ≤ K) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hC : 0 ≤ Cinv) (hκ : 0 < κ) :
    ∃ R : ℝ, 1 ≤ R ∧ T ≤ R ∧ I*((K*|a|/2)*Real.sqrt T/R) ≤ 1/2 ∧
      Cinv*T*(V*|a|/(2*R))+Cinv^2*T^2*(M*(V*|a|/(2*R))) ≤ κ/2 := by
  let A := I*(K*|a|/2)*Real.sqrt T
  let B := (Cinv*T+Cinv^2*T^2*M)*(V*|a|/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let R := 1+T+2*A+2*B/κ
  have hB' : 0 ≤ 2*B/κ := div_nonneg (mul_nonneg (by norm_num) hB) hκ.le
  have hR₁ : 1 ≤ R := by dsimp [R]; linarith
  have hRT : T ≤ R := by dsimp [R]; linarith
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hRA : 2*A ≤ R := by dsimp [R]; linarith
  have hRB : 2*B/κ ≤ R := by dsimp [R]; linarith
  refine ⟨R,hR₁,hRT,?_,?_⟩
  · rw [← mul_div_assoc,show I*(K*|a|/2*Real.sqrt T) = A by dsimp [A]; ring]
    exact (div_le_iff₀ hR).2 (by linarith only [hRA])
  · have he : Cinv*T*(V*|a|/(2*R))+Cinv^2*T^2*(M*(V*|a|/(2*R))) = B/R := by
      dsimp only [B]
      field_simp [hR.ne']
    rw [he]
    have h := (div_le_iff₀ hκ).1 hRB
    exact (div_le_iff₀ hR).2 (by linarith only [h])

end ChaplyginBlowup.Acoustic
