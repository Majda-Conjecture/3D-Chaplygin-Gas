import ChaplyginBlowup.SoundProfileActualMeanStageForcing
import ChaplyginBlowup.SoundProfileCompletedMixedBounds

/-! The mean forcing uses the unnormalized profiles. Its inputs are the
already completed means and the oscillations after differentiation and
normalization by the single amplitude at that time. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 17000000 in
theorem actualMeanForcing_uniformStageWords_of_normalizedOscillations
    {T w R A r Peak : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hPeak : 0 ≤ Peak)
    (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (amp : Icc (0:ℝ) T → ℝ) (B : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ) (q : ℕ) :
    let p := 2*Real.pi
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let leveled := Finset.Icc 1 n
    let completed := Finset.Icc 1 (n-1)
    let V := Function.update (fun i (z : SpaceTime × ℝ) => M i z.1+U i z) n (U n)
    let W := meanProfileIntegrandWithin S n b V
    let μ := densityMeasure (fun x : Space => (conjugatingWeight w R x)^2)
    let ν := μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))
    let C (i j : ℕ) := (if i=n then 0 else Hm i j)+Peak*Hu i j
    let phase (c : ℝ) (i j : ℕ) := ∑ l ∈ Finset.range (j+1), 3*(c*B l)*C i (j-l)
    let angle (c : ℝ) (i l k : ℕ) := ∑ j ∈ Finset.range (k+1), 3*phase c i j* C l (k-j)
    let cost (k : ℕ) :=
      (∑ ij ∈ profileLevelPairs 1 (n-1) n, 18*∑ j ∈ Finset.range (k+1), C ij.1 j*C ij.2 (k-j))+
      (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angle 2 ij.1 ij.2 k)+angle 1 n 1 k
    let D := ∑ k ∈ Finset.range (q+1), cost k
    let J (c : ℝ) (F : SoundProfile) (j l : ℕ) (t : I) :=
      profileSlabTimeWordJet d c (profileSoundFibre F) j t l
    ContDiffOn ℝ ∞ b S → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
    (∀ i ∈ leveled, ContDiffOn ℝ ∞ (U i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun β => U i (z,β)) p) →
    (∀ i ∈ completed, ContDiffOn ℝ ∞ (M i) S) →
    (∀ j ≤ q, 0 ≤ B j) → (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
    (∀ j ≤ q, ∀ (t : I) l x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤
        B j*weight (l+j) A r) →
    (∀ i ∈ completed, ∀ j ≤ q, ∀ (t : I) l,
      let K := J 1 (M i ∘ Prod.fst) j l t
      let cap := Hm i j*weight (l+j) A r
      MemLp K 2 (profileCylinderMeasure w R) ∧ lpNorm K 2 (profileCylinderMeasure w R) ≤ cap ∧
      MemLp K ∞ (profileCylinderMeasure 0 R) ∧ lpNorm K ∞ (profileCylinderMeasure 0 R) ≤ cap) →
    (∀ i ∈ leveled, ∀ j ≤ q, ∀ (t : I) l,
      let K := J (amp t)⁻¹ (U i) j l t
      let cap := Hu i j*weight (l+j) A r
      MemLp K 2 (profileCylinderMeasure w R) ∧ lpNorm K 2 (profileCylinderMeasure w R) ≤ cap ∧
      MemLp K ∞ (profileCylinderMeasure 0 R) ∧ lpNorm K ∞ (profileCylinderMeasure 0 R) ≤ cap) →
    0 ≤ D ∧ (∀ i ∈ leveled, ContDiffOn ℝ ∞ (V i) Ω) ∧
    ∀ j ≤ q, ∀ (t : I) l, MemLp (J 1 W j l t) 2 ν ∧
      lpNorm (J 1 W j l t) 2 ν ≤ D*weight (l+j+1) A r := by
  intro p I S Ω d leveled completed V W μ ν C phase angle cost D J hb hAmp hU hM hB hMU hbJ hMJet hUJet
  have hn' : n ∈ leveled := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have completed_of_ne (i : ℕ) (hi : i ∈ leveled) (he : i ≠ n) : i ∈ completed := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl,by omega⟩
  have leveled_of_completed (i : ℕ) (hi : i ∈ completed) : i ∈ leveled := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl,hr.trans (Nat.sub_le _ _)⟩
  let M₀ := Function.update M n (0 : SpaceTime → SoundState)
  have hV (i : ℕ) : V i = fun z => M₀ i z.1+U i z := by
    by_cases he : i=n
    · subst i
      rw [show V n = U n from Function.update_self _ _ _,show M₀ n = 0 from Function.update_self _ _ _]
      funext z
      exact (zero_add (U n z)).symm
    · rw [show V i = (fun z => M i z.1+U i z) from Function.update_of_ne he _ _,
        show M₀ i = M i from Function.update_of_ne he _ _]
  have hSmooth (i : ℕ) (hi : i ∈ leveled) : ContDiffOn ℝ ∞ (M₀ i) S := by
    by_cases he : i=n
    · subst i
      rw [show M₀ n = 0 from Function.update_self _ _ _]
      exact contDiffOn_const
    · rw [show M₀ i = M i from Function.update_of_ne he _ _]
      exact hM i (completed_of_ne i hi he)
  let MC (i j : ℕ) := if i=n then 0 else Hm i j
  have hC (i j : ℕ) : 0 ≤ C i j := by
    dsimp only [C]
    exact add_nonneg (by split <;> first | exact le_rfl | exact (hMU i j).1) (mul_nonneg hPeak (hMU i j).2)
  have hMean (i : ℕ) (hi : i ∈ leveled) (j : ℕ) (hj : j ≤ q) (t : I) (l : ℕ) :
      let K := J 1 (M₀ i ∘ Prod.fst) j l t
      let cap := MC i j*weight (l+j) A r
      MemLp K 2 (profileCylinderMeasure w R) ∧ lpNorm K 2 (profileCylinderMeasure w R) ≤ cap ∧
      MemLp K ∞ (profileCylinderMeasure 0 R) ∧ lpNorm K ∞ (profileCylinderMeasure 0 R) ≤ cap := by
    by_cases he : i=n
    · subst i
      have hZero : J 1 (M₀ n ∘ Prod.fst) j l t = 0 := by
        have hF : profileSoundFibre (M₀ n ∘ Prod.fst) = 0 := by
          rw [show M₀ n = 0 from Function.update_self _ _ _]
          funext z
          exact soundFibreEquiv.map_zero
        have hSlice : profileSlabTimeSlice T (0 : ℝ × (Space × ℝ) → AcousticFibre) j t = 0 := by
          funext x
          change iteratedDerivWithin j (fun _ : ℝ => (0 : AcousticFibre)) I t = 0
          simp only [iteratedDerivWithin_const,ite_self]
        change (fun z => (1:ℝ) • orderedWordJet d (profileSlabTimeSlice T _ j t) z l) = 0
        rw [hF,hSlice]
        funext x
        apply PiLp.ext
        intro v
        change (1:ℝ) • orderedDerivative (List.ofFn (d ∘ v)) (fun _ : Space × ℝ => (0 : AcousticFibre)) x = 0
        rw [orderedDerivative_zero,Pi.zero_apply,smul_zero]
      simp only [MC,if_true,zero_mul,hZero]
      exact ⟨MemLp.zero,by simp,MemLp.zero,by simp⟩
    · dsimp only [MC]
      rw [if_neg he,show M₀ i = M i from Function.update_of_ne he _ _]
      exact hMJet i (completed_of_ne i hi he) j hj t l
  have hArrays (i : ℕ) (hi : i ∈ leveled) (j : ℕ) (hj : j ≤ q) (t : I) (l : ℕ) :
      (MemLp (J 1 (V i) j l t) 2 (profileCylinderMeasure w R) ∧
        lpNorm (J 1 (V i) j l t) 2 (profileCylinderMeasure w R) ≤ C i j*weight (l+j) A r) ∧
      ∀ x, ‖J 1 (V i) j l t x‖ ≤ C i j*weight (l+j) A r := by
    rw [hV i]
    have h := profile_completed_mixedNorms_le_of_split hT (hAmp t).1 (hAmp t).2 hr (hMU i j).2 (hMU i j).2
      (M₀ i) (U i) t j l (hSmooth i hi) (hU i hi).1 (hU i hi).2 (hMean i hi j hj t l) (hUJet i hi j hj t l)
    exact ⟨⟨h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2.2.2⟩
  exact actualMeanForcing_uniformStageWords_of_splitProfiles hT (by omega) hA hr b M U B C C q hb (hU n hn').1
    (fun i hi => ⟨hM i hi,(hU i (leveled_of_completed i hi)).1⟩) hB (fun i _ j _ => ⟨hC i j,hC i j⟩)
    hbJ (fun i hi j hj t l => (hArrays i hi j hj t l).2) (fun i hi j hj t l => (hArrays i hi j hj t l).1)

end ChaplyginBlowup.Acoustic
