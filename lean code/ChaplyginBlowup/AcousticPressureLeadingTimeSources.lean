import ChaplyginBlowup.AcousticOrderedPressureFiniteReadout
import ChaplyginBlowup.AcousticPredecessorPressureSource

/-! The vector components of the original external force and recovered
velocity feedback as actual time L² sources. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The vector derivative of the given weighted external force. -/
theorem exists_pressureForce_timeSource {T : ℝ}
    (X : List Space → TimeL2 T EnergySpace) {m : ℕ} (w : List (Fin 3)) (hw : w.length ≤ m) :
    ∃ F : TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), F t x = (X (w.map axis) t x).snd) ∧
      ‖F‖ ≤ ‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m := by
  let F := acousticVectorL2.compLpL 2 (timeMeasure T) (X (w.map axis))
  refine ⟨F,?_,?_⟩
  · filter_upwards [acousticVectorL2.coeFn_compLpL (X (w.map axis))] with t ht
    change F t = acousticVectorL2 (X (w.map axis) t) at ht
    rw [ht]
    exact acousticVectorL2_ae _
  · have hX := norm_coordinateWord_le_weightedInverseSourceSobolevNorm X hw w.get
    rw [List.ofFn_get] at hX
    exact ((acousticVectorL2.compLpL 2 (timeMeasure T)).le_of_opNorm_le
      acousticVectorL2.norm_compLpL_le _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))

set_option maxHeartbeats 15000000 in
/-- The actual top-order vector velocity feedback on the slab. Only the
zeroth velocity multiplier is used here, and the original two signed
terms are retained at the given spatial word. -/
theorem exists_pressureVelocity_timeSource {T a R Cv Cd Cγ : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {m : ℕ} {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s))
    (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hCγ : 0 ≤ Cγ)
    (hLow : ∀ (s : Icc (0:ℝ) T) x,
      ‖v (s,x)‖ ≤ Cv ∧ ‖velocityJacobian v (s,x)‖ ≤ Cd ∧ |γ (s,x)| ≤ Cγ)
    (w : List (Fin 3)) (hw : w.length ≤ m) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let K (s : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (s,x)
    (∀ s, ContDiff ℝ ∞ (K s)) → HasContinuousBoundedSpatialDerivativesTo 0 K →
    let l := w.map axis
    let Cv' := 2*Cd+Cγ+Cv*(|a|/(2*R))
    ∃ F : TimeL2 T SpatialL2,
      (∀ᵐ t ∂τ, let s := projIcc 0 T hT t
        ∀ᵐ x ∂(volume : Measure Space),
          F t x = -(((2:ℝ) • velocityJacobian v (t,x)-γ (t,x) • ContinuousLinearMap.id ℝ Space)
            (U l s x))+⟪v (t,x),conjugatingLogGradient a R x⟫ • U l s x) ∧
      ‖F‖ ≤ Cv'*(Real.sqrt T*‖spatialSobolevTraceSize U m‖) := by
  intro I τ K hK hK₀ l Cv'
  let p := projIcc 0 T hT
  let V := traceToLp hT (U l)
  let e := acousticVectorInsert.compLpL 2 τ
  let s := acousticVectorL2.compLpL 2 τ
  obtain ⟨M,hM,_⟩ := exists_finite_spatialMultiplierTrace K hK hK₀
  obtain ⟨A,hA⟩ := exists_timeOperator_action (G := EnergySpace) (H := EnergySpace) (T := T)
    (fun t => M [] (p t)) (((M []).continuous.comp continuous_projIcc).continuousOn)
  let Z := A (e V)
  let F := s Z
  have hEq : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      F t x = -(((2:ℝ) • velocityJacobian v (p t,x)-γ (p t,x) • ContinuousLinearMap.id ℝ Space)
        (U l (p t) x))+⟪v (p t,x),conjugatingLogGradient a R x⟫ • U l (p t) x := by
    filter_upwards [hA (e V),acousticVectorInsert.coeFn_compLpL V,
      acousticVectorL2.coeFn_compLpL Z,traceToLp_ae hT (U l)] with t hZ hv hf ht
    change Z t = M [] (p t) ((e V) t) at hZ
    change (e V) t = acousticVectorInsert (V t) at hv
    change F t = acousticVectorL2 (Z t) at hf
    change V t = U l (p t) at ht
    rw [hv,ht] at hZ
    let y := acousticVectorInsert (U l (p t))
    filter_upwards [acousticVectorL2_ae (Z t),hM [] (by simp) (p t) y,
      acousticVectorInsert_ae (U l (p t))] with x hx hM' hY
    change acousticVectorL2 (Z t) x = (Z t x).snd at hx
    change M [] (p t) y x = K (p t) x (y x) at hM'
    change y x = energyPairMap (0,U l (p t) x) at hY
    rw [hf,hx,show Z t = M [] (p t) y from hZ,hM',hY]
    exact velocityFeedback_snd_split a R c γ v (p t,x) (U l (p t) x)
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ⟨F,?_,?_⟩
  · filter_upwards [hEq,hTime] with t ht htI
    have hs : (p t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT (Ioo_subset_Icc_self htI))
    filter_upwards [ht] with x hx
    rw [hs] at hx
    exact hx
  · have hNonneg : 0 ≤ Cv' := by dsimp only [Cv']; positivity
    have hCap : ‖F‖ ≤ Cv'*‖V‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hEq,traceToLp_ae hT (U l)] with t ht hvt
      change V t = U l (p t) at hvt
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [ht] with x hx
      obtain ⟨hV,hD,hγ⟩ := hLow (p t) x
      let g := conjugatingLogGradient a R x
      let y := U l (p t) x
      have hg : ‖g‖ ≤ |a|/(2*R) := (conjugatingWeight_log_gradient_bounds a hR x).1
      have hi : |⟪v (p t,x),g⟫| ≤ Cv*(|a|/(2*R)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hV hg (norm_nonneg _) hCv)
      rw [hx,hvt]
      change ‖-((2:ℝ) • velocityJacobian v (p t,x) y-γ (p t,x) • y)+⟪v (p t,x),g⟫ • y‖ ≤ _
      calc
        _ ≤ ‖(2:ℝ) • velocityJacobian v (p t,x) y‖+‖γ (p t,x) • y‖+
            ‖⟪v (p t,x),g⟫ • y‖ := (norm_add_le _ _).trans
          (add_le_add ((norm_neg _).le.trans (norm_sub_le _ _)) le_rfl)
        _ = 2*‖velocityJacobian v (p t,x) y‖+|γ (p t,x)| * ‖y‖+|⟪v (p t,x),g⟫| * ‖y‖ := by
          simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
        _ ≤ 2*(Cd*‖y‖)+Cγ*‖y‖+(Cv*(|a|/(2*R)))*‖y‖ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left
            ((velocityJacobian v (p t,x)).le_of_opNorm_le hD _) zero_le_two)
            (mul_le_mul_of_nonneg_right hγ (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
        _ = Cv'*‖y‖ := by dsimp only [Cv']; ring
    exact hCap.trans (mul_le_mul_of_nonneg_left
      (((predecessor_traceToLp_spatialWord_bound hT U hU).2 m le_rfl).2 w hw) hNonneg)

end ChaplyginBlowup.Acoustic
