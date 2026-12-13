import ChaplyginBlowup.CompletedProfileRecursiveCostOnOuterSchedule
import ChaplyginBlowup.OuterActualTerminalProfileCost

/-! Read the actual retained words on the terminal budget shared by the first
and positive packets. The derivative shift here covers the retained time grades,
one residual derivative and one spatial-angle trace derivative. -/

noncomputable section
open Set Finset MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray

private theorem retained_form_le_terminal {Cshift Cmajor : ℝ} (hShift : 1 ≤ Cshift)
    (hMajor : 1 ≤ Cmajor) (N degree k : ℕ) :
    let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    Seed.outerProfileFormExponent k N 0 M (max (retainedProfileWordCount N) 1) ≤
      finiteProfileTerminalCoefficient Cshift Cmajor N degree k := by
  intro M
  let count := max 1 (max (retainedProfileWordCount N) 1)
  have card (j : ℕ) (hj : j ≤ N) : ((Finset.Icc 1 j).card : ℝ) ≤ (N:ℝ)+1 := by
    have subset : Finset.Icc 1 j ⊆ Finset.range (N+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hi).2.trans hj))
    exact_mod_cast (show (Finset.Icc 1 j).card ≤ N+1 by
      simpa only [Finset.card_range] using Finset.card_le_card subset)
  have countBound : retainedProfileWordCount N ≤ 4*((N:ℝ)+1) := by
    unfold retainedProfileWordCount
    linarith only [card (N-1) (Nat.sub_le N 1), card N le_rfl]
  have oneBound : (1:ℝ) ≤ 4*((N:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have countLe : count ≤ 4*((N:ℝ)+1) := max_le oneBound (max_le countBound oneBound)
  have countPos : 0 < count := zero_lt_one.trans_le (le_max_left _ _)
  have nr : 0 < (N:ℝ)+1 := by positivity
  have logBound : Real.log count ≤ 3+(N:ℝ) := calc
    Real.log count ≤ Real.log (4*((N:ℝ)+1)) := Real.log_le_log countPos countLe
    _ = Real.log 4 + Real.log ((N:ℝ)+1) := Real.log_mul (by norm_num) nr.ne'
    _ ≤ 3+(N:ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
        Real.log_le_sub_one_of_pos nr]
  let order : ℝ := 1+(k:ℝ)+(k:ℝ)^16
  let amount : ℝ := Cshift*(1020+3*((N:ℝ)+1))
  have oneM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2)
  have oneOrder : 1 ≤ order := (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans
    (le_add_of_nonneg_right (pow_nonneg (Nat.cast_nonneg k) 16))
  have oneProduct : 1 ≤ M*order := one_le_mul_of_one_le_of_one_le oneM oneOrder
  have room : 1+(3+(N:ℝ)) ≤ amount := calc
    _ ≤ 1020+3*((N:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ amount := le_mul_of_one_le_left (by positivity) hShift
  have paysCount : M*order + Real.log count ≤ amount*M*order := calc
    _ ≤ M*order + (3+(N:ℝ))*(M*order) :=
      add_le_add le_rfl (logBound.trans (le_mul_of_one_le_right (by positivity) oneProduct))
    _ = (1+(3+(N:ℝ)))*(M*order) := by ring
    _ ≤ amount*(M*order) := mul_le_mul_of_nonneg_right room (zero_le_one.trans oneProduct)
    _ = amount*M*order := (mul_assoc _ _ _).symm
  let F := 2*Real.log (k.factorial:ℝ)
  have hF : 0 ≤ F := mul_nonneg zero_le_two
    (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)))
  have levelBound : M ≤ amount*M*order + F := calc
    M ≤ M*order := le_mul_of_one_le_right (zero_le_one.trans oneM) oneOrder
    _ ≤ M*order + Real.log count := le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))
    _ ≤ amount*M*order := paysCount
    _ ≤ _ := le_add_of_nonneg_right hF
  have readout : Seed.outerPacketProfileReadoutOrder 0 k N 0 = k := by
    simp [Seed.outerPacketProfileReadoutOrder]
  simp only [Seed.outerProfileFormExponent, readout, Seed.fixedProfileReadoutExponent,
    finiteProfileTerminalCoefficient]
  refine max_le (oneM.trans levelBound) (max_le levelBound ?_)
  change M*order + F + Real.log count ≤ amount*M*order + F
  linarith only [paysCount]

/-- Both norms of all retained means and normalized oscillations are paid at the
actual terminal coefficient, even when their construction uses a smaller primitive
constant than the one shared by the seed and the positive packets. -/
theorem ClosedSoundProfilePrefix.retained_word_sum_at_shared_terminal_coefficient
    {T a R Cshift Cmajor Ccommon Ξ ΞA : ℝ} {N degree k : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hN : 2 ≤ N) (hShift : 1 ≤ Cshift) (hMajor : 1 ≤ Cmajor) (common : Cmajor ≤ Ccommon)
    (hΞ : 1 ≤ Ξ) (hΞA : ΞA ≤ Ξ) :
    let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    P.CommonCostBound (M*Ξ) (M*ΞA) → ∀ (t : Icc (0:ℝ) T) {j m : ℕ},
      j ≤ 3 → m+j ≤ k → P.retainedWordNormSum t j m ≤
        Real.exp (finiteProfileTerminalCoefficient Cshift Ccommon N degree k*Ξ) := by
  intro M cost t j m grade width
  have width' : m+j ≤ Seed.outerPacketProfileReadoutOrder 0 k N 0 := by
    simpa [Seed.outerPacketProfileReadoutOrder] using width
  have sumBound := P.retained_word_sum_at_recursive_cost (shift := 0) hN hMajor hΞ hΞA
    k 1 cost t grade width'
  have sameCost := (retained_form_le_terminal hShift hMajor N degree k).trans
    (Seed.finiteProfileTerminalCoefficient_mono_majorant (zero_le_one.trans hShift) hMajor common N degree k)
  exact sumBound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right sameCost (zero_le_one.trans hΞ)))

/-- Each mean and each normalized oscillation keeps its own time grade. Reading
up to two additional spatial-angle derivatives uses the same already chosen
formation order, including for the terminal oscillation. -/
theorem ClosedSoundProfilePrefix.all_retained_time_grades_at_shared_terminal_coefficient
    {T a R Cshift Cmajor Ccommon Ξ ΞA shift : ℝ} {N degree q base : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hN : 2 ≤ N) (hShift : 1 ≤ Cshift) (hMajor : 1 ≤ Cmajor) (common : Cmajor ≤ Ccommon)
    (hΞ : 1 ≤ Ξ) (hΞA : ΞA ≤ Ξ) (spatialShift : 2 ≤ shift) :
    let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    let k := Seed.outerPacketProfileReadoutOrder base q N shift
    let price := Real.exp (finiteProfileTerminalCoefficient Cshift Ccommon N degree k*Ξ)
    let word (m : ℕ) (J : (Space × ℝ) → FiniteL2Array (Fin m → Fin 4) AcousticFibre) := MemLp J 2 (profileCylinderMeasure a R) ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ price ∧
      lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ price
    P.CommonCostBound (M*Ξ) (M*ΞA) → ∀ (t : Icc (0:ℝ) T) (m : ℕ), m ≤ q+2 →
      (∀ i ∈ Finset.Icc 1 (N-1), ∀ j ≤ finiteProfileTimeGrade N i,
        word m (profileSlabTimeWordJet transverseLabelAngleAxis (1:ℝ)⁻¹
          (profileSoundFibre (P.mean i ∘ Prod.fst)) j t m)) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ j ≤ finiteProfileTimeGrade N i+(if i = N then 1 else 0),
        word m (profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
          (profileSoundFibre (P.oscillation i)) j t m)) := by
  intro M k price word cost t m hm
  have roomℝ : (q:ℝ)+2*((N:ℝ)+1) ≤ (k:ℝ) :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right spatialShift (by positivity))).trans
      (Seed.outerPacketProfileReadoutOrder_spec base q N (zero_le_two.trans spatialShift)).2.2
  have room : q+2*(N+1) ≤ k := by exact_mod_cast roomℝ
  have kId : Seed.outerPacketProfileReadoutOrder 0 k N 0 = k := by
    simp [Seed.outerPacketProfileReadoutOrder]
  have seedCost := (retained_form_le_terminal hShift hMajor N degree k).trans
    (Seed.finiteProfileTerminalCoefficient_mono_majorant (zero_le_one.trans hShift) hMajor common N degree k)
  have hM : 0 ≤ M := zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2))
  let count := max (retainedProfileWordCount N) 1
  have priceBound := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right seedCost (zero_le_one.trans hΞ))
  obtain ⟨means, oscillations⟩ := P.words_at_fixed_profile_exponent (shift := 0)
    cost hM hΞ le_rfl (mul_le_mul_of_nonneg_left hΞA hM) k count
  have pay {v : ℝ} (nonneg : 0 ≤ v)
      (h : max 1 count * v ≤ Real.exp (Seed.outerProfileFormExponent k N 0 M count*Ξ)) :
      v ≤ price := ((le_mul_of_one_le_left nonneg (le_max_left _ _)).trans h).trans priceBound
  constructor
  · intro i hi j hj
    have iLo := (Finset.mem_Icc.mp hi).1
    have width : m+j ≤ Seed.outerPacketProfileReadoutOrder 0 k N 0 := by
      rw [kId]
      unfold finiteProfileTimeGrade at hj
      omega
    obtain ⟨mem₂, memSup, bound₂, boundSup⟩ := means i hi t j hj m width
    exact ⟨mem₂, memSup, pay lpNorm_nonneg bound₂, pay lpNorm_nonneg boundSup⟩
  · intro i hi j hj
    have iLo := (Finset.mem_Icc.mp hi).1
    have width : m+j ≤ Seed.outerPacketProfileReadoutOrder 0 k N 0 := by
      rw [kId]
      unfold finiteProfileTimeGrade at hj
      split at hj <;> omega
    obtain ⟨mem₂, memSup, bound₂, boundSup⟩ := oscillations i hi t j hj m width
    exact ⟨mem₂, memSup, pay lpNorm_nonneg bound₂, pay lpNorm_nonneg boundSup⟩

end ChaplyginBlowup.Acoustic
