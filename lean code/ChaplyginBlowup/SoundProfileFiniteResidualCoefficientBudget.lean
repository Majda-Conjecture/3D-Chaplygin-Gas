import ChaplyginBlowup.SoundProfileResidualHighCoefficients
import ChaplyginBlowup.SoundProfileFiniteResidualWordSum
import ChaplyginBlowup.SoundProfileAcousticSlowBudget

/-! The actual surviving coefficients of the finite residual use one
more time, spatial, or angular derivative of the completed profiles.
The same calculation gives the two norms required by the finite expansion. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

/-- Coefficient cost with time derivatives assigned by Leibniz's formula. -/
def closedProfileResidualCoefficientCost (N n k : ℕ)
    (C Hb : ℕ → ℝ) (HV H : ℕ → ℕ → ℝ) : ℝ :=
  let slow (i : ℕ) := H i (k+1)+36*(∑ j ∈ range (k+1), C j*H i (k-j))
  let space (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), HV ij.1 j*H ij.2 (k-j))
  let phase (i j : ℕ) := ∑ u ∈ range (j+1), 3*(2*Hb u)*HV i (j-u)
  let fast (ij : ℕ × ℕ) := ∑ j ∈ range (k+1), 3*phase ij.1 j*H ij.2 (k-j)
  (∑ i ∈ (Finset.Icc 1 N).filter (fun i => i=n), slow i) +
    (∑ ij ∈ profileLevelPairs 1 N n, space ij) + ∑ ij ∈ profileLevelPairs 1 N (n+1), fast ij

set_option maxHeartbeats 14500000 in
theorem soundProfileCoefficientWithin_high_mixedWord_le_totalWeight
    {T a r : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hr : 0 ≤ r)
    {μ : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {N n : ℕ} (hn : N ≤ n) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ)
    (b : SpaceTime → Space) (V : ℕ → SoundProfile) (t : Icc (0:ℝ) T) (k m : ℕ)
    (C Hb : ℕ → ℝ) (HV H : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let K := Finset.Icc 1 N
    let J (F : SoundProfile) (j l : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre F) j t l
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ b S →
    (∀ z ∈ S, ∀ e : Space, fderivWithin ℝ φ S z (0,e) = inner ℝ (b z) e) →
    (∀ i ∈ K, ContDiffOn ℝ ∞ (V i) Ω) →
    (∀ j ≤ k, 0 ≤ C j ∧ 0 ≤ Hb j) → (∀ i ∈ K, ∀ j ≤ k, 0 ≤ HV i j ∧ 0 ≤ H i j) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x, ‖J (Z ∘ Prod.fst) j l x‖ ≤ C j*weight (l+j) a r) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ Hb j*weight (l+j) a r) →
    (∀ i ∈ K, ∀ j ≤ k, ∀ l ≤ m, ∀ x, ‖J (V i) j l x‖ ≤ HV i j*weight (l+j) a r) →
    (∀ i ∈ K, ∀ j ≤ k, ∀ l ≤ m+1, MemLp (J (V i) j l) p μ ∧
      lpNorm (J (V i) j l) p μ ≤ H i j*weight (l+j) a r) →
    (∀ i ∈ K.filter (fun i => i=n), MemLp (J (V i) (k+1) m) p μ ∧
      lpNorm (J (V i) (k+1) m) p μ ≤ H i (k+1)*weight (m+k+1) a r) →
    let F := soundProfileCoefficientWithin S N n Z φ V
    ContDiffOn ℝ ∞ (profileSoundFibre F) Λ ∧ MemLp (J F k m) p μ ∧
      lpNorm (J F k m) p μ ≤ closedProfileResidualCoefficientCost N n k C Hb HV H*weight (m+k+1) a r := by
  intro S Ω Λ d K J hZ hb hPairing hV hBnd hVNonneg hZJet hbJet hVJet hMeasure hRate F
  let Cslow (i : ℕ) := H i (k+1)+36*(∑ j ∈ range (k+1), C j*H i (k-j))
  let Cspace (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), HV ij.1 j*H ij.2 (k-j))
  let phase (i j : ℕ) := ∑ u ∈ range (j+1), 3*(2*Hb u)*HV i (j-u)
  let Cfast (ij : ℕ × ℕ) := ∑ j ∈ range (k+1), 3*phase ij.1 j*H ij.2 (k-j)
  let wgt := weight (m+k+1) a r
  let Ks := K.filter (fun i => i=n)
  let Kl := profileLevelPairs 1 N n
  let Ka := profileLevelPairs 1 N (n+1)
  let slow (i : ℕ) := profileSoundFibre (closedProfileSlowLinearization T Z (V i))
  let space (ij : ℕ × ℕ) := profileSoundFibre (closedProfileSpatialProduct T (V ij.1) (V ij.2))
  let fast (ij : ℕ × ℕ) := profileSoundFibre (closedProfileFastProduct T b (V ij.1) (V ij.2))
  let D (G : ℝ × (Space × ℝ) → AcousticFibre) := profileSlabTimeWordJet d 1 G k t m
  have hSlow (i : ℕ) (hi : i ∈ Ks) : ContDiffOn ℝ ∞ (slow i) Λ ∧ MemLp (D (slow i)) p μ ∧
      lpNorm (D (slow i)) p μ ≤ Cslow i*wgt := by
    have hi' : i ∈ K := (mem_filter.mp hi).1
    refine ⟨profileSoundFibre_contDiffOn (closedProfileSlowLinearization_contDiffOn hT Z (V i) hZ (hV i hi')),?_⟩
    have h := closedProfileSlowLinearization_mixedWord_le_totalWeight hT hp Z (V i) t m k 0 1 ha hr C (H i)
      hZ (hV i hi') (fun j hj => (hBnd j hj).1) (fun j hj => (hVNonneg i hi' j hj).2)
      (fun j hj l hl x => by simpa only [J,profileSlabTimeWordJet,one_smul] using hZJet j hj l hl x)
      (fun j hj l hl => by simpa only [Nat.add_zero,J] using hMeasure i hi' j hj l hl)
      (by simpa only [Nat.add_zero,Nat.add_assoc,J] using hRate i hi)
    simpa only [Nat.add_zero,D,d,slow,Cslow,wgt] using h
  have hPair {j : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N j) : ij.1 ∈ K ∧ ij.2 ∈ K :=
    mem_product.mp (mem_filter.mp hi).1
  have hSpace (ij : ℕ × ℕ) (hi : ij ∈ Kl) : ContDiffOn ℝ ∞ (space ij) Λ ∧ MemLp (D (space ij)) p μ ∧
      lpNorm (D (space ij)) p μ ≤ Cspace ij*wgt := by
    obtain ⟨hi₁,hi₂⟩ := hPair hi
    have h := closedProfileSpatialProduct_mixedWord_le_totalWeight hT hp (V ij.1) (V ij.2) t m k 0 0 1 ha hr
      (HV ij.1) (H ij.2) (hV _ hi₁) (hV _ hi₂) (fun j hj => (hVNonneg _ hi₁ j hj).1)
      (fun j hj => (hVNonneg _ hi₂ j hj).2)
      (fun j hj l hl x => by simpa only [J,profileSlabTimeWordJet,one_smul,Nat.add_zero] using hVJet _ hi₁ j hj l hl x)
      (fun j hj l hl => by simpa only [J,Nat.add_zero] using hMeasure _ hi₂ j hj l hl)
    simpa only [Nat.add_zero,space,D,d,Cspace,wgt] using h
  have hFast (ij : ℕ × ℕ) (hi : ij ∈ Ka) : ContDiffOn ℝ ∞ (fast ij) Λ ∧ MemLp (D (fast ij)) p μ ∧
      lpNorm (D (fast ij)) p μ ≤ Cfast ij*wgt := by
    obtain ⟨hi₁,hi₂⟩ := hPair hi
    have hP (j : ℕ) (hj : j ≤ k) : 0 ≤ phase ij.1 j := by
      apply Finset.sum_nonneg
      intro u hu
      have hU := (hBnd u ((Nat.lt_succ_iff.mp (mem_range.mp hu)).trans hj)).2
      have hV₁ := (hVNonneg _ hi₁ (j-u) ((Nat.sub_le _ _).trans hj)).1
      positivity
    have hPhaseReg := profilePhaseCoefficient_contDiffOn soundFastDirection hb (hV _ hi₁)
    have hPhaseJet (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m) (x : Space × ℝ) :
        ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseCoefficient soundFastDirection b (V ij.1)) j t) x l‖ ≤
          phase ij.1 j * weight (l+j+0) a r := by
      have h := profilePhaseCoefficient_mixedWord_le_totalWeight hT soundFastDirection (by norm_num)
        norm_soundFastDirection_apply_le b (V ij.1) t x l j 0 0 ha hr Hb (HV ij.1) hb (hV _ hi₁)
        (fun u hu => (hBnd u (hu.trans hj)).2) (fun u hu => (hVNonneg _ hi₁ u (hu.trans hj)).1)
        (fun u hu e he => by simpa only [Nat.add_zero] using hbJet u (hu.trans hj) e (he.trans hl) x)
        (fun u hu e he => by
          simpa only [J,profileSlabTimeWordJet,one_smul,Nat.add_zero] using
            hVJet _ hi₁ u (hu.trans hj) e (he.trans hl) x)
      simpa only [phase,Nat.add_zero,d] using h
    have h := closedProfileFastProduct_mixedWord_le_totalWeight hT hp b (V ij.1) (V ij.2) t m k 0 0 1 ha hr
      (phase ij.1) (H ij.2) hPhaseReg (hV _ hi₂) hP (fun j hj => (hVNonneg _ hi₂ j hj).2)
      hPhaseJet (fun j hj l hl => by simpa only [J,Nat.add_zero] using hMeasure _ hi₂ j hj l hl)
    simpa only [fast,D,d,Cfast,Nat.add_zero,wgt] using h
  let F₀ (z : ℝ × (Space × ℝ)) := ∑ i ∈ Ks, slow i z
  let F₁ (z : ℝ × (Space × ℝ)) := ∑ ij ∈ Kl, space ij z
  let F₂ (z : ℝ × (Space × ℝ)) := ∑ ij ∈ Ka, fast ij z
  let parts : Fin 3 → ℝ × (Space × ℝ) → AcousticFibre := ![F₀,F₁,F₂]
  let costs : Fin 3 → ℝ := ![(∑ i ∈ Ks, Cslow i)*wgt,(∑ ij ∈ Kl, Cspace ij)*wgt,(∑ ij ∈ Ka, Cfast ij)*wgt]
  have h₀ := profileSlabTimeWordJet_sum_bounds hT hp Ks slow (fun i => Cslow i*wgt) 1 t k m hSlow
  have h₁ := profileSlabTimeWordJet_sum_bounds hT hp Kl space (fun ij => Cspace ij*wgt) 1 t k m hSpace
  have h₂ := profileSlabTimeWordJet_sum_bounds hT hp Ka fast (fun ij => Cfast ij*wgt) 1 t k m hFast
  have hParts (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      ContDiffOn ℝ ∞ (parts i) Λ ∧ MemLp (D (parts i)) p μ ∧ lpNorm (D (parts i)) p μ ≤ costs i := by
    fin_cases i
    · change ContDiffOn ℝ ∞ F₀ Λ ∧ MemLp (D F₀) p μ ∧
        lpNorm (D F₀) p μ ≤ (∑ i ∈ Ks, Cslow i)*wgt
      rw [Finset.sum_mul]
      exact h₀
    · change ContDiffOn ℝ ∞ F₁ Λ ∧ MemLp (D F₁) p μ ∧
        lpNorm (D F₁) p μ ≤ (∑ ij ∈ Kl, Cspace ij)*wgt
      rw [Finset.sum_mul]
      exact h₁
    · change ContDiffOn ℝ ∞ F₂ Λ ∧ MemLp (D F₂) p μ ∧
        lpNorm (D F₂) p μ ≤ (∑ ij ∈ Ka, Cfast ij)*wgt
      rw [Finset.sum_mul]
      exact h₂
  let G (z : ℝ × (Space × ℝ)) := ∑ i : Fin 3, parts i z
  have hRead : EqOn (profileSoundFibre F) G Λ := by
    intro z hz
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    have h := soundProfileCoefficientWithin_eq_slow_spatial_angular_of_le (T := T) hn Z φ b V w
      (hPairing w.1 ⟨hz.1,mem_univ _⟩)
    change soundFibreEquiv (soundProfileCoefficientWithin S N n Z φ V w) = ∑ i : Fin 3, parts i z
    rw [h,Fin.sum_univ_three,map_add,map_add,map_sum,map_sum,map_sum] <;> rfl
  have hG := profileSlabTimeWordJet_sum_bounds hT hp Finset.univ parts costs 1 t k m hParts
  have hJ : J F k m = D G := profileSlabTimeWordJet_congr_closed hRead 1 t k m
  rw [hJ]
  refine ⟨hG.1.congr hRead,hG.2.1,hG.2.2.trans_eq ?_⟩
  change (∑ i : Fin 3, costs i) =
    ((∑ i ∈ Ks, Cslow i) + (∑ ij ∈ Kl, Cspace ij) + ∑ ij ∈ Ka, Cfast ij)*wgt
  rw [Fin.sum_univ_three]
  change (∑ i ∈ Ks, Cslow i)*wgt + (∑ ij ∈ Kl, Cspace ij)*wgt + (∑ ij ∈ Ka, Cfast ij)*wgt = _
  ring

end ChaplyginBlowup.Acoustic
