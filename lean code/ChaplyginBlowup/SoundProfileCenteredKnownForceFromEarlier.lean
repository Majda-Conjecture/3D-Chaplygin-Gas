import ChaplyginBlowup.SoundProfileCenteredAcousticBudget
import ChaplyginBlowup.SoundProfileTransverseOscillatoryBudget

/-! The centered known force of the longitudinal step uses only the
finished lower profiles. The current modulation is absent, including
from the derivative budget used for the angular average. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

/-- The two actual sums in the centered force. The factor two accounts
for taking the angular mean away from the nonconstant part. -/
def centeredEarlierProfileCost (n k : ℕ) (B : ℕ → ℝ)
    (C D H : ℕ → ℕ → ℝ) : ℝ :=
  let slow (ij : ℕ × ℕ) :=
    18*(∑ j ∈ range (k+1), C ij.2 j*H ij.1 (k-j))+
    18*(∑ j ∈ range (k+1), D ij.1 j*H ij.2 (k-j))
  let phase (i j : ℕ) := ∑ l ∈ range (j+1), 3*(2*B l)*C i (j-l)
  let fast (ij : ℕ × ℕ) := ∑ j ∈ range (k+1), 3*phase ij.1 j*H ij.2 (k-j)
  2*((∑ ij ∈ profileLevelPairs 1 (n-1) n, slow ij)+
    ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), fast ij)

private theorem zero_cylinder_timeWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (t : Icc (0:ℝ) T) (k l : ℕ) (q : ℝ) :
    profileSlabTimeWordJet transverseLabelAngleAxis q (0 : ℝ × (Space × ℝ) → E) k t l = 0 := by
  have hSlice : profileSlabTimeSlice T (0 : ℝ × (Space × ℝ) → E) k t = 0 := by
    funext x
    change iteratedDerivWithin k (fun _ : ℝ => (0:E)) (Icc 0 T) t = 0
    cases k <;> simp
  have hWord (v : List (Space × ℝ)) :
      orderedDerivative v (fun _ : Space × ℝ => (0:E)) = 0 := by
    induction v with
    | nil => rfl
    | cons e v ih =>
      rw [orderedDerivative,ih]
      funext x
      change fderiv ℝ (0 : Space × ℝ → E) x e = 0
      rw [fderiv_zero] <;> rfl
  funext x
  change q • orderedWordJet transverseLabelAngleAxis
    (profileSlabTimeSlice T (0 : ℝ × (Space × ℝ) → E) k t) x l = 0
  rw [hSlice]
  have hArr : orderedWordJet transverseLabelAngleAxis (0 : Space × ℝ → E) x l = 0 := by
    apply PiLp.ext
    intro w
    change orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ w)) (fun _ => (0:E)) x = 0
    exact congrFun (hWord _) x
  rw [hArr,smul_zero]

set_option maxHeartbeats 15000000 in
theorem centeredKnownForcing_mixedWord_le_of_earlierProfiles
    {T a r w R : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (m k : ℕ) (q : ℝ)
    (B : ℕ → ℝ) (C D H₂ H₀ : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let I := Finset.Icc 1 (n-1)
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let V₀ := Function.update V n (U n)
    let G := closedProfileKnownForcing T n b V₀
    let A (z : SpaceTime × ℝ) := G z-averageOf (2*Real.pi) (fun θ => G (z.1,θ))
    let J (z : SoundProfile) := profileSlabTimeWordJet d q (profileSoundFibre z)
    ContDiffOn ℝ ∞ b S → (∀ i ∈ I, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ j ≤ k, 0 ≤ B j) →
    (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ D i j ∧ 0 ≤ H₂ i j ∧ 0 ≤ H₀ i j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        B j*weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤
        C i j*weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x l‖ ≤
        D i j*weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1,
      MemLp (J (U i) j t l) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J (U i) j t l) 2 (profileCylinderMeasure w R) ≤ H₂ i j*weight (l+j) a r ∧
      MemLp (J (U i) j t l) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J (U i) j t l) ∞ (profileCylinderMeasure 0 R) ≤ H₀ i j*weight (l+j) a r) →
    ContDiffOn ℝ ∞ A Ω ∧
    MemLp (J A k t m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J A k t m) 2 (profileCylinderMeasure w R) ≤ centeredEarlierProfileCost n k B C D H₂*weight (m+k+1) a r ∧
    MemLp (J A k t m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J A k t m) ∞ (profileCylinderMeasure 0 R) ≤ centeredEarlierProfileCost n k B C D H₀*weight (m+k+1) a r := by
  intro S Ω I d V V₀ G A J hb hPrev hB hCaps hbJet hVJet hMJet hUJet
  let M₀ := Function.update M n 0
  let U₀ := Function.update U n 0
  let V₁ (i : ℕ) (z : SpaceTime × ℝ) := M₀ i z.1+U₀ i z
  let restrictBudget (F : ℕ → ℕ → ℝ) (i : ℕ) := if i = n then 0 else F i
  let H := profileOscillatoryIntegrand T n b M₀ U₀
  let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
  have hEarlier (i : ℕ) (hi : i ∈ I) : i < n := by
    have h := (Finset.mem_Icc.mp hi).2
    omega
  have hClassify (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (he : i ≠ n) : i ∈ I := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl,by omega⟩
  have hMone : M₀ n = 0 := Function.update_self _ _ _
  have hUone : U₀ n = 0 := Function.update_self _ _ _
  have hVone : V₁ n = 0 := by funext z; simp [V₁,hMone,hUone]
  have hMlift : M₀ n ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime) = 0 := by rw [hMone]; rfl
  have hFibre0 : profileSoundFibre (0 : SoundProfile) = 0 := by
    funext z
    exact map_zero soundFibreEquiv
  have hZero (j l : ℕ) (q₀ : ℝ) :
      profileSlabTimeWordJet d q₀ (profileSoundFibre (0 : SoundProfile)) j t l = 0 := by
    rw [hFibre0]
    exact zero_cylinder_timeWord t j l q₀
  have hSmooth (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      ContDiffOn ℝ ∞ (M₀ i) S ∧ ContDiffOn ℝ ∞ (U₀ i) Ω := by
    by_cases he : i = n
    · subst i
      rw [hMone,hUone]
      exact ⟨contDiffOn_const,contDiffOn_const⟩
    · rw [show M₀ i = M i from Function.update_of_ne he _ _,show U₀ i = U i from Function.update_of_ne he _ _]
      exact hPrev i (hClassify i hi he)
  have hVpart (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (j : ℕ) (hj : j ≤ k)
      (l : ℕ) (hl : l ≤ m+1) (x : Space × ℝ) :
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V₁ i)) j t) x l‖ ≤
        restrictBudget C i j*weight (l+j) a r := by
    by_cases he : i = n
    · subst i
      rw [hVone]
      have hz := congrFun (hZero j l 1) x
      change 1 • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (0:SoundProfile)) j t) x l = 0 at hz
      simp only [one_smul] at hz
      rw [hz,norm_zero]
      simp [restrictBudget]
    · have hV : V₁ i = V i := by funext z; simp [V₁,V,M₀,U₀,Function.update_of_ne he]
      rw [hV]
      simpa only [restrictBudget,if_neg he] using hVJet i (hClassify i hi he) j hj l hl x
  have hMpart (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (j : ℕ) (hj : j ≤ k)
      (l : ℕ) (hl : l ≤ m) (x : Space × ℝ) :
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M₀ i ∘ Prod.fst)) j t) x l‖ ≤
        restrictBudget D i j*weight (l+j) a r := by
    by_cases he : i = n
    · subst i
      rw [hMlift]
      have hz := congrFun (hZero j l 1) x
      change 1 • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (0:SoundProfile)) j t) x l = 0 at hz
      simp only [one_smul] at hz
      rw [hz,norm_zero]
      simp [restrictBudget]
    · rw [show M₀ i = M i from Function.update_of_ne he _ _]
      simpa only [restrictBudget,if_neg he] using hMJet i (hClassify i hi he) j hj l hl x
  have hBudget {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure (Space × ℝ)} (D' : ℕ → ℕ → ℝ)
      (hD' : ∀ i ∈ I, ∀ j ≤ k, 0 ≤ D' i j)
      (hU' : ∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1, MemLp (J (U i) j t l) p μ ∧
        lpNorm (J (U i) j t l) p μ ≤ D' i j*weight (l+j) a r) :
      ContDiffOn ℝ ∞ (profileSoundFibre H) Λ ∧ MemLp (J H k t m) p μ ∧
        lpNorm (J H k t m) p μ ≤ (centeredEarlierProfileCost n k B C D D'/2)*weight (m+k+1) a r := by
    have hPos (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (j : ℕ) (hj : j ≤ k) :
        0 ≤ restrictBudget C i j ∧ 0 ≤ restrictBudget D i j ∧ 0 ≤ restrictBudget D' i j := by
      by_cases he : i = n
      · simp [restrictBudget,he]
      · let hi' := hClassify i hi he
        simpa only [restrictBudget,if_neg he] using
          And.intro (hCaps i hi' j hj).1 (And.intro (hCaps i hi' j hj).2.1 (hD' i hi' j hj))
    have hU₀jets (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m+1) :
        MemLp (J (U₀ i) j t l) p μ ∧
        lpNorm (J (U₀ i) j t l) p μ ≤ restrictBudget D' i j*weight (l+j) a r := by
      by_cases he : i = n
      · subst i
        rw [hUone]
        change MemLp (profileSlabTimeWordJet d q (profileSoundFibre (0:SoundProfile)) j t l) p μ ∧
          lpNorm (profileSlabTimeWordJet d q (profileSoundFibre (0:SoundProfile)) j t l) p μ ≤ _
        rw [hZero j l q]
        simp [restrictBudget]
      · rw [show U₀ i = U i from Function.update_of_ne he _ _]
        simpa only [restrictBudget,if_neg he] using hU' i (hClassify i hi he) j hj l hl
    have hbnd := profileOscillatoryIntegrand_mixedWord_le_totalWeight hT hp hn b M₀ U₀ t m k 0 0 q
      ha hr B (restrictBudget C) (restrictBudget D) (restrictBudget D') hb hSmooth hB hPos hbJet
      (fun i hi j hj l hl x => by simpa only [Nat.add_zero] using hVpart i hi j hj l hl x)
      (fun i hi j hj l hl x => by simpa only [Nat.add_zero] using hMpart i hi j hj l hl x)
      (fun i hi j hj l hl => by simpa only [Nat.add_zero] using hU₀jets i hi j hj l hl)
    refine ⟨hbnd.1,hbnd.2.1,hbnd.2.2.trans_eq ?_⟩
    have hHalf (x : ℝ) : 2*x/2 = x := by ring
    simp only [Nat.add_zero,centeredEarlierProfileCost,hHalf]
    congr 1
    have hPair {l d : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs l (n-1) d) :
        ij.1 ≠ n ∧ ij.2 ≠ n := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
      have h₁' := (Finset.mem_Icc.mp h₁).2
      have h₂' := (Finset.mem_Icc.mp h₂).2
      exact ⟨by omega,by omega⟩
    have hTop (j : ℕ) : ∑ l ∈ range (j+1), 3*(1*B l)*restrictBudget C n (j-l) = 0 := by
      simp [restrictBudget]
    simp only [hTop,zero_mul,mul_zero,sum_const_zero,add_zero]
    congr 1
    · apply sum_congr rfl
      intro ij hij
      simp only [restrictBudget,if_neg (hPair hij).1,if_neg (hPair hij).2]
    · apply sum_congr rfl
      intro ij hij
      simp only [restrictBudget,if_neg (hPair hij).1,if_neg (hPair hij).2]
  obtain ⟨hs,hm₂,h₂⟩ := hBudget (by norm_num : (1:ℝ≥0∞) ≤ 2) H₂ (fun i hi j hj => (hCaps i hi j hj).2.2.1)
    (fun i hi j hj l hl => ⟨(hUJet i hi j hj l hl).1,(hUJet i hi j hj l hl).2.1⟩)
  obtain ⟨_,hm₀,h₀⟩ := hBudget (le_top : (1:ℝ≥0∞) ≤ ⊤) H₀ (fun i hi j hj => (hCaps i hi j hj).2.2.2)
    (fun i hi j hj l hl => (hUJet i hi j hj l hl).2.2)
  obtain ⟨hA,hmA₂,hA₂,hmA₀,hA₀⟩ := profile_centeredKnownForcing_cylinder_bounds hT hn b M U t k m q
    hb hPrev hs hm₂ h₂ hm₀ h₀
  exact ⟨hA,hmA₂,hA₂.trans_eq (by ring),hmA₀,hA₀.trans_eq (by ring)⟩

end ChaplyginBlowup.Acoustic
