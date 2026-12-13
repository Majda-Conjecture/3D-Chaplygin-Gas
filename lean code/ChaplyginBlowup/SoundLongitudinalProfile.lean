import ChaplyginBlowup.SoundProfileJet
import ChaplyginBlowup.ProfileAngularSmooth

/-! Solve the actual zero-mean acoustic profile equation at every order. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private def soundExchangeCLM (m : Space) : SoundState →L[ℝ] SoundState :=
  ((toSpanSingleton ℝ m).comp (snd ℝ Space ℝ)).prod ((innerSL ℝ m).comp (fst ℝ Space ℝ))

private theorem soundExchangeCLM_apply (m : Space) (W : SoundState) :
    soundExchangeCLM m W = soundExchange m W := rfl

private theorem soundExchange_norm_le (m : Space) (W : SoundState) :
    ‖soundExchange m W‖ ≤ ‖m‖ * ‖W‖ := by
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖W.snd • m‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_snd_le W) (norm_nonneg m)
  · change ‖⟪m,W.fst⟫‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le W) (norm_nonneg m))

private def phaseAcousticInverseCLM (c : ℝ) (m : Space) : SoundState →L[ℝ] SoundState :=
  (-(c * ‖m‖^2)⁻¹) • soundExchangeCLM m

private theorem phaseAcousticInverseCLM_apply (c : ℝ) (m : Space) (W : SoundState) :
    phaseAcousticInverseCLM c m W = phaseAcousticInverse c m W := by
  rw [phaseAcousticInverseCLM,smul_apply,soundExchangeCLM_apply]
  apply Prod.ext
  · change (-(c * ‖m‖^2)⁻¹) • (W.snd • m) = (-W.snd/(c * ‖m‖^2)) • m
    rw [smul_smul]
    congr 1
    ring
  · change (-(c * ‖m‖^2)⁻¹) * ⟪m,W.fst⟫ = -⟪m,W.fst⟫/(c * ‖m‖^2)
    ring

private theorem phaseAcousticInverse_norm_le {c : ℝ} {m : Space}
    (hc : c ≠ 0) (hm : m ≠ 0) (W : SoundState) :
    ‖phaseAcousticInverse c m W‖ ≤ (|c| * ‖m‖)⁻¹ * ‖W‖ := by
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hc' : 0 < |c| := abs_pos.mpr hc
  rw [← phaseAcousticInverseCLM_apply,phaseAcousticInverseCLM,smul_apply,
    soundExchangeCLM_apply,norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,abs_mul,
    abs_of_nonneg (sq_nonneg ‖m‖)]
  calc
    _ ≤ (|c| * ‖m‖^2)⁻¹ * (‖m‖ * ‖W‖) :=
      mul_le_mul_of_nonneg_left (soundExchange_norm_le m W) (by positivity)
    _ = _ := by field_simp

/-- The normalized periodic acoustic primitive at one physical base point. -/
def longitudinalProfile (P c : ℝ) (m : Space) (F : ℝ → SoundState) : ℝ → SoundState :=
  fun θ => (-phaseAcousticInverseCLM c m) (Angle.normalizedPrimitive P F θ)

theorem longitudinalProfile_eq (P c : ℝ) (m : Space) (F : ℝ → SoundState) (θ : ℝ) :
    longitudinalProfile P c m F θ = -phaseAcousticInverse c m (Angle.normalizedPrimitive P F θ) := by
  rw [longitudinalProfile,neg_apply,phaseAcousticInverseCLM_apply]

theorem longitudinalProfile_hasDerivAt (P c : ℝ) (m : Space) {F : ℝ → SoundState}
    (hF : Continuous F) (θ : ℝ) :
    HasDerivAt (longitudinalProfile P c m F) (-phaseAcousticInverse c m (F θ)) θ := by
  let A := -phaseAcousticInverseCLM c m
  have hA : A (F θ) = -phaseAcousticInverse c m (F θ) := by
    rw [show A (F θ) = (-phaseAcousticInverseCLM c m) (F θ) from rfl,
      neg_apply,phaseAcousticInverseCLM_apply]
  rw [← hA]
  exact A.hasFDerivAt.comp_hasDerivAt θ (Angle.normalizedPrimitive_hasDerivAt P hF θ)

/-- An angular term in the kernel of the fast symbol does not contribute
to the differentiated longitudinal primitive. -/
theorem soundExchange_angleDerivative_of_longitudinalProfile {P c θ : ℝ} {m : Space}
    {F K V : ℝ → SoundState} {d : SoundState} (hF : Continuous F)
    (hV : HasDerivAt V d θ) (hK : ∀ s, soundExchange m (K s) = 0)
    (hEq : ∀ s, V s = K s + longitudinalProfile P c m F s) :
    soundExchange m d = soundExchange m (-phaseAcousticInverse c m (F θ)) := by
  let X := soundExchangeCLM m
  let A := longitudinalProfile P c m F
  have h : (fun s => X (V s)) = fun s => X (A s) := by
    funext s
    rw [hEq s,map_add,show X (K s) = 0 from hK s,zero_add]
  have hV' : HasDerivAt (fun s => X (V s)) (X d) θ :=
    X.hasFDerivAt.comp_hasDerivAt θ hV
  have hA : HasDerivAt (fun s => X (A s)) (X (-phaseAcousticInverse c m (F θ))) θ :=
    X.hasFDerivAt.comp_hasDerivAt θ (longitudinalProfile_hasDerivAt P c m hF θ)
  rw [h] at hV'
  exact hV'.unique hA

set_option maxHeartbeats 4800000 in
theorem longitudinalProfile_slice {c P M : ℝ} {m : Space}
    (hc : c ≠ 0) (hm : m ≠ 0) (hP : 0 < P) {F : ℝ → SoundState}
    (hF : Continuous F) (hPer : Function.Periodic F P) (hZero : Angle.averageOf P F = 0)
    (hLong : ∀ θ, ∃ b : ℝ, (F θ).fst = b • m) (hM : ∀ θ, ‖F θ‖ ≤ M) :
    let W := longitudinalProfile P c m F
    Function.Periodic W P ∧ Angle.averageOf P W = 0 ∧
      ∀ θ, (∃ b : ℝ, (W θ).fst = b • m) ∧
        HasDerivAt W (-phaseAcousticInverse c m (F θ)) θ ∧
        (-c) • soundExchange m (deriv W θ) + F θ = 0 ∧
        ‖W θ‖ ≤ (|c| * ‖m‖)⁻¹ * (2 * P * M) := by
  let A := -phaseAcousticInverseCLM c m
  let primitive := Angle.normalizedPrimitive P F
  intro W
  have hPrimitive : Continuous primitive := continuous_iff_continuousAt.mpr fun θ =>
    (Angle.normalizedPrimitive_hasDerivAt P hF θ).continuousAt
  have hMean : Angle.averageOf P W = 0 := by
    unfold Angle.averageOf
    change P⁻¹ • (∫ θ in 0..P, A (primitive θ)) = 0
    rw [A.intervalIntegral_comp_comm (hPrimitive.intervalIntegrable _ _),← map_smul]
    change A (Angle.averageOf P primitive) = 0
    rw [Angle.averageOf_normalizedPrimitive hP hF,map_zero]
  refine ⟨fun θ => congrArg A (Angle.normalizedPrimitive_periodic hP hF hPer hZero θ),hMean,?_⟩
  intro θ
  have hA (x : SoundState) : A x = -phaseAcousticInverse c m x := by
    dsimp only [A]
    rw [neg_apply,phaseAcousticInverseCLM_apply]
  have hDer : HasDerivAt W (-phaseAcousticInverse c m (F θ)) θ :=
    longitudinalProfile_hasDerivAt P c m hF θ
  have hInv : (-c) • soundExchange m (phaseAcousticInverse c m (F θ)) = F θ := by
    rw [soundFast_acousticInverse hc hm]
    obtain ⟨b,hb⟩ := hLong θ
    apply Prod.ext
    · change (⟪m,(F θ).fst⟫/‖m‖^2) • m = (F θ).fst
      rw [hb,real_inner_smul_right,real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm))]
    · rfl
  have hW : W θ = -phaseAcousticInverse c m (primitive θ) := hA _
  refine ⟨⟨(primitive θ).snd/(c * ‖m‖^2),?_⟩,hDer,?_,?_⟩
  · rw [hW]
    change -((-(primitive θ).snd/(c * ‖m‖^2)) • m) = _
    rw [← neg_smul, neg_div,neg_neg]
  · rw [hDer.deriv]
    change (-c) • soundExchangeCLM m (-phaseAcousticInverse c m (F θ)) + F θ = 0
    rw [map_neg,smul_neg,soundExchangeCLM_apply,hInv,neg_add_cancel]
  · rw [hW,norm_neg]
    exact (phaseAcousticInverse_norm_le hc hm _).trans
      (mul_le_mul_of_nonneg_left (Angle.normalizedPrimitive_norm_le hP hF hPer hZero hM θ)
        (by positivity))

theorem exists_longitudinalProfile {c P M : ℝ} {m : Space}
    (hc : c ≠ 0) (hm : m ≠ 0) (hP : 0 < P) {F : ℝ → SoundState}
    (hF : Continuous F) (hPer : Function.Periodic F P) (hZero : Angle.averageOf P F = 0)
    (hLong : ∀ θ, ∃ b : ℝ, (F θ).fst = b • m) (hM : ∀ θ, ‖F θ‖ ≤ M) :
    ∃ W : ℝ → SoundState, Function.Periodic W P ∧ Angle.averageOf P W = 0 ∧
      ∀ θ, (∃ b : ℝ, (W θ).fst = b • m) ∧
        HasDerivAt W (-phaseAcousticInverse c m (F θ)) θ ∧
        (-c) • soundExchange m (deriv W θ) + F θ = 0 ∧
        ‖W θ‖ ≤ (|c| * ‖m‖)⁻¹ * (2 * P * M) :=
  ⟨longitudinalProfile P c m F,longitudinalProfile_slice hc hm hP hF hPer hZero hLong hM⟩

set_option maxHeartbeats 8500000 in
/-- The pointwise normalized angular construction gives one jointly smooth
profile on the region where the physical sound speed and phase covector
are nondegenerate. -/
theorem longitudinalProfile_joint_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {P : ℝ} (hP : 0 ≤ P) {c : SpaceTime → ℝ} {m : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hm : ContDiffOn ℝ ∞ m O)
    (hc₀ : ∀ x ∈ O, c x ≠ 0) (hm₀ : ∀ x ∈ O, m x ≠ 0)
    {F : SpaceTime × ℝ → SoundState} (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun z : SpaceTime × ℝ => longitudinalProfile P (c z.1) (m z.1)
      (fun θ => F (z.1,θ)) z.2) (O ×ˢ (univ : Set ℝ)) := by
  let S := O ×ˢ (univ : Set ℝ)
  let C (z : SpaceTime × ℝ) := c z.1
  let M (z : SpaceTime × ℝ) := m z.1
  let W (z : SpaceTime × ℝ) := Angle.normalizedPrimitive P (fun θ => F (z.1,θ)) z.2
  have hC : ContDiffOn ℝ ∞ C S := hc.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hM : ContDiffOn ℝ ∞ M S := hm.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hW : ContDiffOn ℝ ∞ W S := Angle.normalizedPrimitive_joint_contDiffOn hO hP hF
  let D (z : SpaceTime × ℝ) := C z * ⟪M z,M z⟫_ℝ
  have hD : ContDiffOn ℝ ∞ D S := hC.mul (hM.inner ℝ hM)
  have hD₀ (z : SpaceTime × ℝ) (hz : z ∈ S) : D z ≠ 0 := by
    dsimp only [D,C,M]
    exact mul_ne_zero (hc₀ z.1 hz.1) (inner_self_ne_zero.mpr (hm₀ z.1 hz.1))
  have hVec : ContDiffOn ℝ ∞ (fun z => (-(W z).snd / D z) • M z) S :=
    ((hW.snd.neg.div hD hD₀).smul hM)
  have hSound : ContDiffOn ℝ ∞ (fun z => -⟪M z,(W z).fst⟫_ℝ / D z) S :=
    (hM.inner ℝ hW.fst).neg.div hD hD₀
  refine (hVec.prodMk hSound).neg.congr ?_
  intro z _
  simp only [longitudinalProfile_eq,phaseAcousticInverse,D,C,M,W,real_inner_self_eq_norm_sq]

/-- The angular construction is zero at every base point where the
projected source is zero for every angle. -/
theorem longitudinalProfile_eq_zero_of_source_eq_zero (P c : ℝ) (m : Space)
    {F : ℝ → SoundState} (hF : ∀ θ, F θ = 0) (θ : ℝ) :
    longitudinalProfile P c m F θ = 0 := by
  simp only [longitudinalProfile,Angle.normalizedPrimitive,Angle.averageOf,
    hF,intervalIntegral.integral_zero,smul_zero,sub_zero,map_zero]

end ChaplyginBlowup.Acoustic
