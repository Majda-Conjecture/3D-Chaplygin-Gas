import ChaplyginBlowup.ProfileMixedWordPointwiseWeight
import ChaplyginBlowup.SoundProfilePhaseMatrices
import ChaplyginBlowup.SoundProfileFastProductMixedWeight
import ChaplyginBlowup.SoundProfileKnownSlowMixedWeight

/-! On the physical cylinder, read the actual phase normal and the
left profile before applying either of the two angular coefficients. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option synthInstance.maxSize 128

local instance : NormedAddCommGroup (AcousticFibre →L[ℝ] AcousticFibre) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup (AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The physical phase direction evaluated independently of the angle. -/
def profilePhaseDirection (b : SpaceTime → Space) (z : ℝ × (Space × ℝ)) : Space :=
  b (z.1,z.2.1)

theorem profilePhaseDirection_contDiffOn {T : ℝ} {b : SpaceTime → Space}
    (hb : ContDiffOn ℝ ∞ b (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (profilePhaseDirection b) (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) :=
  hb.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

/-- The operator on the angular derivative of the right profile. -/
def profilePhaseCoefficient (B : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    (b : SpaceTime → Space) (U : SoundProfile)
    (z : ℝ × (Space × ℝ)) : AcousticFibre →L[ℝ] AcousticFibre :=
  B (profilePhaseDirection b z) (profileSoundFibre U z)

theorem profilePhaseCoefficient_contDiffOn {T : ℝ}
    (B : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    {b : SpaceTime → Space} {U : SoundProfile}
    (hb : ContDiffOn ℝ ∞ b (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hU : ContDiffOn ℝ ∞ U ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (profilePhaseCoefficient B b U) (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) := by
  exact contDiffOn_profileBilinear (E := Space) (F := AcousticFibre)
    (G := AcousticFibre →L[ℝ] AcousticFibre) B (profilePhaseDirection_contDiffOn hb)
    (profileSoundFibre_contDiffOn hU)

set_option maxHeartbeats 2700000 in
/-- The phase and left profile cost only their indicated total grades.
The derivative estimates on those fields are used at the given point. -/
theorem profilePhaseCoefficient_mixedWord_le_totalWeight {T : ℝ} (hT : 0 < T)
    (B : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ y, ‖B y‖ ≤ M * ‖y‖) (b : SpaceTime → Space) (U : SoundProfile)
    (t : Icc (0:ℝ) T) (x : Space × ℝ) (m k oB oU : ℕ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ)) →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        C j * weight (l+j+oB) a r) →
    (∀ j ≤ k, ∀ l ≤ m,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre U) j t) x l‖ ≤
        H j * weight (l+j+oU) a r) →
    ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseCoefficient B b U) k t) x m‖ ≤
      (∑ j ∈ range (k+1), 3 * (M * C j) * H (k-j)) * weight (m+k+oB+oU) a r := by
  intro S d hb hU hC hH hBJ hUJ
  have h := norm_profileSlabTimeWordJet_bilinear_le_of_bound (E := Space) (F := AcousticFibre)
    (G := AcousticFibre →L[ℝ] AcousticFibre) hT d B hM hB
    (profilePhaseDirection b) (profileSoundFibre U) t x m k oB oU 1 ha hr C H
    (profilePhaseDirection_contDiffOn hb) (profileSoundFibre_contDiffOn hU) hC hH hBJ
    (fun j hj l hl => by simpa only [profileSlabTimeWordJet,one_smul] using hUJ j hj l hl)
  have he : profilePhaseCoefficient B b U =
      fun z => B (profilePhaseDirection b z) (profileSoundFibre U z) := rfl
  rw [he]
  simpa only [profileSlabTimeWordJet,one_smul] using h

/-- The velocity modulation used when the angular derivative is that
of the first transverse profile. -/
def closedProfileVelocityModulation (T : ℝ) (b : SpaceTime → Space) (U V : SoundProfile)
    (w : SpaceTime × ℝ) : SoundState :=
  (inner ℝ (b w.1) (U w).fst • (closedProfileAngleDerivative T V w).fst,0)

theorem meanProfileIntegrandWithin_eq_closedPhaseProducts {T : ℝ} (n : ℕ)
    (b : SpaceTime → Space) (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) :
    meanProfileIntegrandWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space)) n b V w =
      (closedProfileKnownSlow T n V w +
        ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), closedProfileFastProduct T b (V ij.1) (V ij.2) w) +
        closedProfileVelocityModulation T b (V n) (V 1) w := rfl

set_option maxHeartbeats 4900000 in
/-- Both genuine angular products are estimated from the actual phase,
left profile and differentiated right profile on the same closed slab. -/
theorem closedProfilePhaseProducts_mixedWord_le_of_profiles
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (b : SpaceTime → Space) (U V : SoundProfile) (t : Icc (0:ℝ) T) (m k oB oU oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H K : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) → (∀ j ≤ k, 0 ≤ K j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        C j * weight (l+j+oB) a r) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre U) j t) x l‖ ≤
        H j * weight (l+j+oU) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre V) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ K j * weight (l+j+oV) a r) →
    let D (M : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), 3 * (M * C i) * H (j-i)
    let J (W : SoundProfile) := profileSlabTimeWordJet d q (profileSoundFibre W) k t m
    let cost (M : ℝ) := (∑ j ∈ range (k+1), 3 * D M j * K (k-j)) * weight (m+k+(oB+oU)+oV+1) a r
    let F := closedProfileFastProduct T b U V
    let G := closedProfileVelocityModulation T b U V
    (ContDiffOn ℝ ∞ (profileSoundFibre F) P ∧ MemLp (J F) p ν ∧ lpNorm (J F) p ν ≤ cost 2) ∧
    (ContDiffOn ℝ ∞ (profileSoundFibre G) P ∧ MemLp (J G) p ν ∧ lpNorm (J G) p ν ≤ cost 1) := by
  intro S Ω P d hb hU hV hC hH hK hBJet hUJet hVJet D J cost F G
  have hApply (B : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (M : ℝ) (hM : 0 ≤ M) (hNorm : ∀ y, ‖B y‖ ≤ M * ‖y‖) (W : SoundProfile)
      (hEq : EqOn (profileSoundFibre W)
        (fun z => profilePhaseCoefficient B b U z (profileSoundFibre (closedProfileAngleDerivative T V) z)) P) :
      ContDiffOn ℝ ∞ (profileSoundFibre W) P ∧ MemLp (J W) p ν ∧ lpNorm (J W) p ν ≤ cost M := by
    refine closedProfileAngleProduct_mixedWord_le_totalWeight hT hp (profilePhaseCoefficient B b U) V
      (profileSoundFibre W) t m k (oB+oU) oV q ha hr (D M) K
      (profilePhaseCoefficient_contDiffOn B hb hU) hV hEq ?_ hK ?_ hVJet
    · intro j hj
      exact sum_nonneg fun i hi => by
        have hij := Nat.le_of_lt_succ (mem_range.mp hi)
        exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hM (hC i (hij.trans hj))))
          (hH (j-i) ((Nat.sub_le _ _).trans hj))
    · intro j hj l hl x
      have hh := profilePhaseCoefficient_mixedWord_le_totalWeight hT B hM hNorm b U t x l j oB oU ha hr C H
        hb hU (fun i hi => hC i (hi.trans hj)) (fun i hi => hH i (hi.trans hj))
        (fun i hi v hv => hBJet i (hi.trans hj) v (hv.trans hl) x)
        (fun i hi v hv => hUJet i (hi.trans hj) v (hv.trans hl) x)
      simpa only [Nat.add_assoc] using hh
  refine ⟨hApply soundFastDirection 2 (by norm_num) norm_soundFastDirection_apply_le F ?_,
    hApply soundModulationDirection 1 zero_le_one norm_soundModulationDirection_apply_le G ?_⟩
  · intro z _
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv (profileFastProduct (b w.1) (U w) (closedProfileAngleDerivative T V w)) =
      soundFastDirection (b w.1) (soundFibreEquiv (U w)) (soundFibreEquiv (closedProfileAngleDerivative T V w))
    rw [profileFastProduct_fibre_eq,soundFastDirection_apply,neg_apply,neg_apply]
  · intro z _
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    exact (soundModulationDirection_fibre_eq (b w.1) (U w) (closedProfileAngleDerivative T V w)).symm

end ChaplyginBlowup.Acoustic
