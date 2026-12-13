import ChaplyginBlowup.SoundProfileAcousticInputFromStageWords

/-! Collect the actual acoustic source bounds over one finite recursion
step, retaining the extra incoming time slot only for the slow term. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

/-- A common source prefactor for the actual slow, angular and mean terms
through the retained time grades. -/
def closedAcousticInputUniformWordCap (n q : ℕ) (Cz B : ℕ → ℝ)
    (C D H : ℕ → ℕ → ℝ) (P K : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (q+1), max 0 (acousticInputStageWordCost n j Cz B C D H P K)

set_option maxHeartbeats 20000000 in
theorem closedProfileAcousticInput_uniformStageWords
    {T A r w R : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (Z : SpaceTime → SoundState) (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space) (N : ℕ) (amp : Icc (0:ℝ) T → ℝ)
    (Cz B : ℕ → ℝ) (C D H₂ H₀ : ℕ → ℕ → ℝ) (P₂ P₀ K₂ K₀ : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let earlier := Finset.Icc 1 (n-1)
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let F := closedProfileAcousticInput T p n Z b M U κ
    let J (f : SoundProfile) (t : I) (j l : ℕ) := profileSlabTimeWordJet d (amp t)⁻¹ (profileSoundFibre f) j t l
    let Jκ (t : I) (j l : ℕ) := profileSlabTimeWordJet d (amp t)⁻¹
      (fun z => κ ((z.1,z.2.1),z.2.2)) j t l
    let μ₂ := profileCylinderMeasure w R
    let μ₀ := profileCylinderMeasure 0 R
    let cost (H : ℕ → ℕ → ℝ) (P K : ℕ → ℝ) (j : ℕ) := acousticInputStageWordCost n j Cz B C D H P K
    let cap (h : ℕ → ℝ) := ∑ j ∈ range (N+1), max 0 (h j)
    let H₂' := closedAcousticInputUniformWordCap n N Cz B C D H₂ P₂ K₂
    let H₀' := closedAcousticInputUniformWordCap n N Cz B C D H₀ P₀ K₀
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ (U n) Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ i ∈ earlier, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ j ≤ N, 0 ≤ Cz j ∧ 0 ≤ B j ∧ 0 ≤ P₂ j ∧ 0 ≤ P₀ j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ i ∈ earlier, ∀ j ≤ N, 0 ≤ C i j ∧ 0 ≤ D i j ∧ 0 ≤ H₂ i j ∧ 0 ≤ H₀ i j) →
    (∀ (t : I) j, j ≤ N → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x l‖ ≤ Cz j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ N → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ B j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ N → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤ C i j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ N → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x l‖ ≤ D i j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ N → ∀ l,
      MemLp (J (U i) t j l) 2 μ₂ ∧ lpNorm (J (U i) t j l) 2 μ₂ ≤ H₂ i j*weight (l+j) A r ∧
      MemLp (J (U i) t j l) ∞ μ₀ ∧ lpNorm (J (U i) t j l) ∞ μ₀ ≤ H₀ i j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ N+1 → ∀ l,
      MemLp (J (U n) t j l) 2 μ₂ ∧ lpNorm (J (U n) t j l) 2 μ₂ ≤ P₂ j*weight (l+j) A r ∧
      MemLp (J (U n) t j l) ∞ μ₀ ∧ lpNorm (J (U n) t j l) ∞ μ₀ ≤ P₀ j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ N → ∀ l,
      MemLp (Jκ t j l) 2 μ₂ ∧ lpNorm (Jκ t j l) 2 μ₂ ≤ K₂ j*weight (l+j) A r ∧
      MemLp (Jκ t j l) ∞ μ₀ ∧ lpNorm (Jκ t j l) ∞ μ₀ ≤ K₀ j*weight (l+j) A r) →
    0 ≤ H₂' ∧ 0 ≤ H₀' ∧ ContDiffOn ℝ ∞ F Ω ∧
    ∀ (t : I) j, j ≤ N → ∀ l,
      MemLp (J F t j l) 2 μ₂ ∧ lpNorm (J F t j l) 2 μ₂ ≤ H₂'*weight (l+j+1) A r ∧
      MemLp (J F t j l) ∞ μ₀ ∧ lpNorm (J F t j l) ∞ μ₀ ≤ H₀'*weight (l+j+1) A r := by
  intro I S Ω p earlier d V F J Jκ μ₂ μ₀ cost cap H₂' H₀'
    hZ hb hU hκ hEarlier hCosts hEarlierCosts hZWords hbWords hVWords hMWords hEarlierWords hUWords hκWords
  have hCap (h : ℕ → ℝ) : 0 ≤ cap h := sum_nonneg fun i _ => le_max_left _ _
  have hDom (h : ℕ → ℝ) {j : ℕ} (hj : j ≤ N) : h j ≤ cap h :=
    (le_max_right 0 (h j)).trans (single_le_sum (f := fun j => max 0 (h j))
      (fun i _ => le_max_left 0 (h i)) (mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hStep (t : I) (j : ℕ) (hj : j ≤ N) (l : ℕ) :=
    closedProfileAcousticInput_mixedWord_le_of_stageWords (w := w) (R := R)
      hT hn hA hr Z b M U κ t l j (amp t)⁻¹ Cz B C D H₂ H₀ P₂ P₀ K₂ K₀ hZ hb hU hκ hEarlier
      (fun k hk => hCosts k (hk.trans hj)) (fun i hi k hk => hEarlierCosts i hi k (hk.trans hj))
      (fun k hk m _ x => hZWords t k (hk.trans hj) m x)
      (fun k hk m _ x => hbWords t k (hk.trans hj) m x)
      (fun i hi k hk m _ x => hVWords i hi t k (hk.trans hj) m x)
      (fun i hi k hk m _ x => hMWords i hi t k (hk.trans hj) m x)
      (fun i hi k hk m _ => hEarlierWords i hi t k (hk.trans hj) m)
      (fun k hk m _ => hUWords t k ((hk.trans hj).trans (Nat.le_succ _)) m)
      (hUWords t (j+1) (Nat.succ_le_succ hj) l)
      (fun k hk m _ => hκWords t k (hk.trans hj) m)
  have hSmooth : ContDiffOn ℝ ∞ F Ω := by
    let L (z : SpaceTime × ℝ) : ℝ × (Space × ℝ) := (z.1.1,(z.1.2,z.2))
    have hL : ContDiff ℝ ∞ L := (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    let t₀ : I := ⟨0,le_rfl,hT.le⟩
    exact soundFibreEquiv.symm.contDiff.comp_contDiffOn
      ((hStep t₀ 0 (Nat.zero_le _) 0).1.comp hL.contDiffOn (fun _ h => ⟨h.1.1,mem_univ _⟩))
  refine ⟨hCap _,hCap _,hSmooth,?_⟩
  intro t j hj l
  have h := (hStep t j hj l).2
  have hW : 0 ≤ weight (l+j+1) A r := by unfold weight; positivity
  exact ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right (hDom (cost H₂ P₂ K₂) hj) hW),
    h.2.2.1,h.2.2.2.trans (mul_le_mul_of_nonneg_right (hDom (cost H₀ P₀ K₀) hj) hW)⟩

end ChaplyginBlowup.Acoustic
