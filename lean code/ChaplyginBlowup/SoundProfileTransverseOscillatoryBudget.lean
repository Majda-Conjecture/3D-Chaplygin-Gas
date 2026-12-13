import ChaplyginBlowup.SoundProfileSpatialProductMeasuredLeft
import ChaplyginBlowup.SoundProfileTransverseOscillatorySource

/-! Every term in the centered source has a measured oscillatory input.
The slow and angular products retain exactly one derivative and can be
estimated with a common weight on the physical cylinder. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 3000000 in
theorem profileOscillatoryIntegrand_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (b : SpaceTime → Space)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (m k o₁ o₂ : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (B : ℕ → ℝ) (C D H : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let I := Finset.Icc 1 n
    let d := transverseLabelAngleAxis
    let M' (i : ℕ) : SoundProfile := M i ∘ Prod.fst
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1 + U i z
    ContDiffOn ℝ ∞ b S →
    (∀ i ∈ I, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ j ≤ k, 0 ≤ B j) → (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ D i j ∧ 0 ≤ H i j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        B j * weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤
        C i j * weight (l+j+o₁) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M' i)) j t) x l‖ ≤
        D i j * weight (l+j+o₁) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre (U i)) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H i j * weight (l+j+o₂) a r) →
    let slow (ij : ℕ × ℕ) :=
      (18 * ∑ j ∈ range (k+1), C ij.2 j * H ij.1 (k-j)) +
        18 * ∑ j ∈ range (k+1), D ij.1 j * H ij.2 (k-j)
    let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3 * (A * B l) * C i (j-l)
    let angular (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3 * phase A i j * H l (k-j)
    let cost := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow ij) +
      (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular 2 ij.1 ij.2) + angular 1 n 1
    let Z := profileSoundFibre (profileOscillatoryIntegrand T n b M U)
    let J := profileSlabTimeWordJet d q Z k t m
    ContDiffOn ℝ ∞ Z P ∧ MemLp J p ν ∧ lpNorm J p ν ≤ cost * weight (m+k+o₁+o₂+1) a r := by
  intro S Ω P I d M' V hb hU hB hCDH hPhase hCJet hDJet hHJet slow phase angular cost Z J
  let W := weight (m+k+o₁+o₂+1) a r
  let jets (f : ℝ × (Space × ℝ) → AcousticFibre) := profileSlabTimeWordJet d q f k t m
  let Budget (f : ℝ × (Space × ℝ) → AcousticFibre) (K : ℝ) :=
    ContDiffOn ℝ ∞ f P ∧ MemLp (jets f) p ν ∧ lpNorm (jets f) p ν ≤ K * W
  have sumBudget {ι : Type} (s : Finset ι) (f : ι → ℝ × (Space × ℝ) → AcousticFibre)
      (K : ι → ℝ) (h : ∀ i ∈ s, Budget (f i) (K i)) :
      Budget (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, K i) := by
    have hDiff (i : ι) (hi : i ∈ s) := (h i hi).1
    have hMem (i : ι) (hi : i ∈ s) := (h i hi).2.1
    have hJ : jets (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, jets (f i) :=
      profileSlabTimeWordJet_fun_sum hT s d q f hDiff k t m
    refine ⟨ContDiffOn.sum hDiff, ?_⟩
    rw [hJ]
    exact ⟨memLp_finsetSum' _ hMem, (lpNorm_sum_le hMem hp).trans
      ((sum_le_sum fun i hi => (h i hi).2.2).trans_eq (sum_mul s K W).symm)⟩
  have addBudget {f g : ℝ × (Space × ℝ) → AcousticFibre} {c e : ℝ}
      (hf : Budget f c) (hg : Budget g e) : Budget (fun z => f z + g z) (c+e) := by
    have h : ∀ i ∈ (univ : Finset (Fin 2)), Budget (![f,g] i) (![c,e] i) := by
      intro i _
      fin_cases i
      · exact hf
      · exact hg
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      sumBudget univ ![f,g] ![c,e] h
  have hM (i : ℕ) (hi : i ∈ I) : ContDiffOn ℝ ∞ (M' i) Ω :=
    (hU i hi).1.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hV (i : ℕ) (hi : i ∈ I) : ContDiffOn ℝ ∞ (V i) Ω := (hM i hi).add (hU i hi).2
  have hLevels {lo d : ℕ} (hlo : 1 ≤ lo) {ij : ℕ × ℕ}
      (hij : ij ∈ profileLevelPairs lo (n-1) d) : ij.1 ∈ I ∧ ij.2 ∈ I := by
    obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hij).1
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
    obtain ⟨h₃, h₄⟩ := Finset.mem_Icc.mp hj
    exact ⟨Finset.mem_Icc.mpr ⟨hlo.trans h₁, h₂.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨hlo.trans h₃, h₄.trans (Nat.sub_le _ _)⟩⟩
  let L (ij : ℕ × ℕ) := profileSoundFibre (closedProfileSpatialProduct T (U ij.1) (V ij.2))
  let R (ij : ℕ × ℕ) := profileSoundFibre (closedProfileSpatialProduct T (M' ij.1) (U ij.2))
  have hSlow (ij : ℕ × ℕ) (hij : ij ∈ profileLevelPairs 1 (n-1) n) :
      Budget (fun z => L ij z+R ij z) (slow ij) := by
    obtain ⟨hi, hj⟩ := hLevels le_rfl hij
    have hL := closedProfileSpatialProduct_measuredLeft_mixedWord_le_totalWeight hT hp
      (U ij.1) (V ij.2) t m k o₂ o₁ q ha hr (H ij.1) (C ij.2) (hU _ hi).2 (hV _ hj)
      (fun j hj' => (hCDH _ hi j hj').2.2) (fun j hj' => (hCDH _ hj j hj').1)
      (fun j hj' l hl => hHJet _ hi j hj' l (hl.trans (Nat.le_succ _))) (hCJet _ hj)
    have hR := closedProfileSpatialProduct_mixedWord_le_totalWeight hT hp
      (M' ij.1) (U ij.2) t m k o₁ o₂ q ha hr (D ij.1) (H ij.2) (hM _ hi) (hU _ hj).2
      (fun j hj' => (hCDH _ hi j hj').2.1) (fun j hj' => (hCDH _ hj j hj').2.2)
      (hDJet _ hi) (hHJet _ hj)
    have hL' : Budget (L ij) (18 * ∑ j ∈ range (k+1), C ij.2 j * H ij.1 (k-j)) := by
      simpa only [Budget, L, jets, W, show m+k+o₂+o₁+1 = m+k+o₁+o₂+1 by omega] using hL
    have hR' : Budget (R ij) (18 * ∑ j ∈ range (k+1), D ij.1 j * H ij.2 (k-j)) := hR
    exact addBudget hL' hR'
  have hAngular (i l : ℕ) (hi : i ∈ I) (hl : l ∈ I) :=
    closedProfilePhaseProducts_mixedWord_le_of_profiles hT hp b (V i) (U l) t m k 0 o₁ o₂ q ha hr B (C i) (H l)
      hb (hV i hi) (hU l hl).2 hB (fun j hj => (hCDH i hi j hj).1) (fun j hj => (hCDH l hl j hj).2.2)
      (fun j hj o ho x => by simpa only [Nat.add_zero] using hPhase j hj o ho x)
      (fun j hj o ho x => hCJet i hi j hj o (ho.trans (Nat.le_succ _)) x) (hHJet l hl)
  let F (ij : ℕ × ℕ) := profileSoundFibre (closedProfileFastProduct T b (V ij.1) (U ij.2))
  let G := profileSoundFibre (closedProfileVelocityModulation T b (V n) (U 1))
  have hFast (ij : ℕ × ℕ) (hij : ij ∈ profileLevelPairs 2 (n-1) (n+1)) : Budget (F ij) (angular 2 ij.1 ij.2) := by
    obtain ⟨hi, hj⟩ := hLevels (by decide : 1 ≤ 2) hij
    simpa only [Budget, F, jets, angular, phase, W, Nat.zero_add] using (hAngular _ _ hi hj).1
  have hMod : Budget G (angular 1 n 1) := by
    have hi : n ∈ I := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    have hj : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    simpa only [Budget, G, jets, angular, phase, W, Nat.zero_add] using (hAngular n 1 hi hj).2
  have hRead : Z = fun z =>
      ((∑ ij ∈ profileLevelPairs 1 (n-1) n, (L ij z+R ij z)) +
        ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), F ij z) + G z := by
    funext z
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv (profileOscillatoryIntegrand T n b M U w) = _
    simp only [profileOscillatoryIntegrand, L, R, F, G, V, M', profileSoundFibre, map_add, map_sum, w]
  change Budget Z cost
  rw [hRead]
  exact addBudget (addBudget
    (sumBudget (profileLevelPairs 1 (n-1) n) (fun ij z => L ij z+R ij z) slow hSlow)
    (sumBudget (profileLevelPairs 2 (n-1) (n+1)) F (fun ij => angular 2 ij.1 ij.2) hFast)) hMod

end ChaplyginBlowup.Acoustic
