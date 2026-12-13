import ChaplyginBlowup.SoundProfileActualMeanForcingBudget

/-! A single forcing bound over the time grades used by the original
mean equation and its subsequent time differentiation. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 16000000 in
theorem actualMeanForcing_uniformStageWords_of_splitProfiles
    {T a R A r : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (B : ℕ → ℝ) (C H : ℕ → ℕ → ℝ) (q : ℕ) :
    let p := 2*Real.pi
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let levels := Finset.Icc 1 n
    let d := transverseLabelAngleAxis
    let V := Function.update (fun i (z : SpaceTime × ℝ) => M i z.1+U i z) n (U n)
    let W := meanProfileIntegrandWithin S n b V
    let μ := densityMeasure (fun x : Space => (conjugatingWeight a R x)^2)
    let ν := μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))
    let phase (c : ℝ) (i j : ℕ) := ∑ l ∈ Finset.range (j+1), 3*(c*B l)*C i (j-l)
    let angle (c : ℝ) (i l k : ℕ) := ∑ j ∈ Finset.range (k+1), 3*phase c i j*H l (k-j)
    let cost (k : ℕ) :=
      (∑ ij ∈ profileLevelPairs 1 (n-1) n, 18*∑ j ∈ Finset.range (k+1), C ij.1 j*H ij.2 (k-j))+
      (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angle 2 ij.1 ij.2 k)+angle 1 n 1 k
    let D := ∑ k ∈ Finset.range (q+1), cost k
    let J (F : SoundProfile) (j l : ℕ) (t : I) :=
      profileSlabTimeWordJet d 1 (profileSoundFibre F) j t l
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ (U n) Ω →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ j ≤ q, 0 ≤ B j) → (∀ i ∈ levels, ∀ j ≤ q, 0 ≤ C i j ∧ 0 ≤ H i j) →
    (∀ j ≤ q, ∀ (t : I) l x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        B j*weight (l+j) A r) →
    (∀ i ∈ levels, ∀ j ≤ q, ∀ (t : I) l x, ‖J (V i) j l t x‖ ≤ C i j*weight (l+j) A r) →
    (∀ i ∈ levels, ∀ j ≤ q, ∀ (t : I) l,
      MemLp (J (V i) j l t) 2 (profileCylinderMeasure a R) ∧
      lpNorm (J (V i) j l t) 2 (profileCylinderMeasure a R) ≤ H i j*weight (l+j) A r) →
    0 ≤ D ∧ (∀ i ∈ levels, ContDiffOn ℝ ∞ (V i) Ω) ∧
    ∀ j ≤ q, ∀ (t : I) l, MemLp (J W j l t) 2 ν ∧
      lpNorm (J W j l t) 2 ν ≤ D*weight (l+j+1) A r := by
  intro p I S Ω levels d V W μ ν phase angle cost D J hb hUn hPrev hB hCH hbJet hVJet hMem
  have hProfiles (i : ℕ) (hi : i ∈ levels) : ContDiffOn ℝ ∞ (V i) Ω := by
    by_cases he : i = n
    · subst i
      rw [show V n = U n from Function.update_self _ _ _]
      exact hUn
    · rw [show V i = fun z => M i z.1+U i z from Function.update_of_ne he _ _]
      have h' := Finset.mem_Icc.mp hi
      have hi' : i ∈ Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨h'.1,by omega⟩
      exact ((hPrev i hi').1.comp contDiff_fst.contDiffOn (fun _ h => h.1)).add (hPrev i hi').2
  have hpairs {a s : ℕ} {ij : ℕ × ℕ} (ha : 1 ≤ a) (hij : ij ∈ profileLevelPairs a (n-1) s) :
      ij.1 ∈ levels ∧ ij.2 ∈ levels := by
    have h := (Finset.mem_filter.mp hij).1
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    obtain ⟨h₁l,h₁r⟩ := Finset.mem_Icc.mp h₁
    obtain ⟨h₂l,h₂r⟩ := Finset.mem_Icc.mp h₂
    exact ⟨Finset.mem_Icc.mpr ⟨ha.trans h₁l, h₁r.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨ha.trans h₂l, h₂r.trans (Nat.sub_le _ _)⟩⟩
  have hAngle {c : ℝ} (hc : 0 ≤ c) {i l k : ℕ} (hi : i ∈ levels) (hl : l ∈ levels) (hk : k ≤ q) :
      0 ≤ angle c i l k := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hPhase : 0 ≤ phase c i j := by
      apply Finset.sum_nonneg
      intro m hm
      have hm' : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hBm := hB m (by omega)
      exact mul_nonneg (by positivity : 0 ≤ (3:ℝ)*(c*B m)) ((hCH i hi (j-m) (by omega)).1)
    exact mul_nonneg (by positivity : 0 ≤ (3:ℝ)*phase c i j) ((hCH l hl (k-j) (by omega)).2)
  have hCost {k : ℕ} (hk : k ≤ q) : 0 ≤ cost k := by
    have h₁ : 0 ≤ ∑ ij ∈ profileLevelPairs 1 (n-1) n,
        18*∑ j ∈ Finset.range (k+1), C ij.1 j*H ij.2 (k-j) := by
      apply Finset.sum_nonneg
      intro ij hij
      obtain ⟨hi,hl⟩ := hpairs le_rfl hij
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_nonneg ((hCH ij.1 hi j (by omega)).1) ((hCH ij.2 hl (k-j) (by omega)).2)
    have h₂ : 0 ≤ ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angle 2 ij.1 ij.2 k :=
      Finset.sum_nonneg fun _ hij => hAngle (by norm_num) (hpairs (by decide) hij).1 (hpairs (by decide) hij).2 hk
    have h₃ := hAngle zero_le_one (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩) (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩) hk
    exact add_nonneg (add_nonneg h₁ h₂) h₃
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ hk => hCost (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  refine ⟨hD,hProfiles,?_⟩
  intro k hk t m
  have h := actualMeanForcing_mixedWord_le_of_splitProfiles (w := a) (R := R) hT hn hA hr b M U B C H t m k
    hb hUn hPrev (fun j hj => hB j (hj.trans hk)) (fun i hi j hj => hCH i hi j (hj.trans hk))
    (fun j hj l _ x => hbJet j (hj.trans hk) t l x)
    (fun i hi j hj l _ x => hVJet i hi j (hj.trans hk) t l x)
    (fun i hi j hj l _ => hMem i hi j (hj.trans hk) t l)
  have hLe : cost k ≤ D :=
    Finset.single_le_sum (f := cost) (fun j hj => hCost (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact ⟨h.2.2.1, h.2.2.2.trans (mul_le_mul_of_nonneg_right hLe (by unfold weight; positivity))⟩

end ChaplyginBlowup.Acoustic
