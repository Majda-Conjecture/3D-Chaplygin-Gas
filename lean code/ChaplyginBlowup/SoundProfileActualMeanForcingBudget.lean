import ChaplyginBlowup.SoundProfileIntegrandMixedWeight
import ChaplyginBlowup.ProfileCylinderMeasure

/-! Prepare the actual mean forcing for the whole-space right inverse.
The current slot is the incoming longitudinal profile, and the angle
average uses the normalized period measure of the original equation. -/

noncomputable section

open Set Finset Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

private theorem normalizedCylinder_memLp_and_lpNorm_le {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} {F : Space × ℝ → E}
    (hF : MemLp F 2 (profileCylinderMeasure a R)) :
    let p := 2*Real.pi
    let μ := densityMeasure (fun x : Space => (conjugatingWeight a R x)^2)
    let ν := μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))
    MemLp F 2 ν ∧ lpNorm F 2 ν ≤ lpNorm F 2 (profileCylinderMeasure a R) := by
  intro p μ ν
  let c : ℝ≥0 := p.toNNReal
  have hp : 1 ≤ p := by dsimp only [p]; linarith only [Real.pi_gt_three]
  have hp₀ := zero_lt_one.trans_le hp
  have hc : c ≠ 0 := ne_of_gt (by simpa only [c,Real.toNNReal_pos] using hp₀)
  have he : ν = (c⁻¹:ℝ≥0) • profileCylinderMeasure a R := by
    dsimp only [ν,profileCylinderMeasure,μ,p]
    rw [← restrict_Ico_eq_restrict_Ioc,
      ← show (↑c : ℝ≥0∞) = ENNReal.ofReal (2*Real.pi) from rfl,
      ← ENNReal.coe_inv hc,Measure.prod_smul_right]
    rfl
  rw [he]
  refine ⟨hF.smul_measure ENNReal.coe_ne_top,?_⟩
  rw [lpNorm_smul_measure_of_ne_top (by norm_num)]
  apply mul_le_of_le_one_left lpNorm_nonneg
  have hpc : (c:ℝ) = p := Real.coe_toNNReal p hp₀.le
  change ((c:ℝ)⁻¹)^((2:ℝ)⁻¹) ≤ 1
  rw [hpc]
  exact Real.rpow_le_one (inv_nonneg.mpr hp₀.le) (inv_le_one_of_one_le₀ hp) (by positivity)

set_option maxHeartbeats 14500000 in
/-- Before choosing the current mean, prepare its actual forcing from
the lower completed profiles and the incoming longitudinal profile.
The output uses the same radius and the normalized cylinder measure
expected by the Chapter 3 inverse. -/
theorem actualMeanForcing_mixedWord_le_of_splitProfiles
    {T w R A r : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (B : ℕ → ℝ) (C H : ℕ → ℕ → ℝ) (t : Icc (0:ℝ) T) (m k : ℕ) :
    let p := 2*Real.pi
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let I := Finset.Icc 1 n
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let V₀ := Function.update V n (U n)
    let W := meanProfileIntegrandWithin S n b V₀
    let G (z : SpaceTime) := -averageOf p (fun β => W (z,β))
    let μ := densityMeasure (fun x : Space => (conjugatingWeight w R x)^2)
    let ν := μ.prod ((ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p))
    let phase (d : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(d*B l)*C i (j-l)
    let angle (c : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase c i j*H l (k-j)
    let cost := (∑ ij ∈ profileLevelPairs 1 (n-1) n, 18*∑ j ∈ range (k+1), C ij.1 j*H ij.2 (k-j))+
      (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angle 2 ij.1 ij.2)+angle 1 n 1
    let J (F : SoundProfile) (j l : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre F) j t l
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ (U n) Ω →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ j ≤ k, 0 ≤ B j) → (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ H i j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ B j*weight (l+j) A r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖J (V₀ i) j l x‖ ≤ C i j*weight (l+j) A r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1,
      MemLp (J (V₀ i) j l) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J (V₀ i) j l) 2 (profileCylinderMeasure w R) ≤ H i j*weight (l+j) A r) →
    ContDiffOn ℝ ∞ G S ∧ EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V₀ (z,θ)+
      (⟪b z,(U n (z,θ)).fst⟫ • (profileAngleDerivative (V₀ 1) (z,θ)).fst,0))) O ∧
    MemLp (J W k m) 2 ν ∧ lpNorm (J W k m) 2 ν ≤ cost*weight (m+k+1) A r := by
  intro p S O Ω I d V V₀ W G μ ν phase angle cost J hb hUn hPrev hB hCH hbJet hVJet hMem
  have hP : 0 ≤ p := by dsimp only [p]; positivity
  have hV₀n : V₀ n = U n := Function.update_self _ _ _
  have hV₀ (i : ℕ) (hi : i ∈ I) : ContDiffOn ℝ ∞ (V₀ i) Ω := by
    by_cases he : i = n
    · subst i
      rw [hV₀n]
      exact hUn
    · rw [show V₀ i = V i from Function.update_of_ne he _ _]
      have h' := Finset.mem_Icc.mp hi
      have hi' : i ∈ Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨h'.1,by omega⟩
      exact ((hPrev i hi').1.comp contDiff_fst.contDiffOn (fun _ h => h.1)).add (hPrev i hi').2
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hW := meanProfileIntegrandWithin_contDiffOn hS hn hb hV₀
  have hG : ContDiffOn ℝ ∞ G S :=
    ((intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) hS hP hW).const_smul p⁻¹).neg
  have hRead (z : SpaceTime) (hz : z ∈ O) : G z = -averageOf p (fun θ =>
      profileKnownForce n (b z) V₀ (z,θ)+
      (⟪b z,(U n (z,θ)).fst⟫ • (profileAngleDerivative (V₀ 1) (z,θ)).fst,0)) := by
    have hNear : S ∈ 𝓝 z :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) (prod_mono Ioo_subset_Icc_self subset_rfl)
    apply congrArg (fun q : ℝ → SoundState => -averageOf p q)
    funext θ
    have h := meanProfileIntegrandWithin_eq_open (n := n) (V := V₀) (m := b) (w := (z,θ)) hNear
    simpa only [hV₀n] using h
  have hBound := meanProfileIntegrandWithin_mixedWord_le_of_profiles
    (ν := profileCylinderMeasure w R) hT (by norm_num : (1:ℝ≥0∞) ≤ 2) hn b V₀ t m k 0 0 1 hA hr B C H hb hV₀ hB hCH
    (fun j hj l hl x => by simpa only [Nat.add_zero] using hbJet j hj l hl x)
    (fun i hi j hj l hl x => by
      have hz := hVJet i hi j hj l hl x
      change ‖1 • orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V₀ i)) j t) x l‖ ≤ _ at hz
      simpa only [one_smul,Nat.add_zero] using hz)
    (fun i hi j hj l hl => by simpa only [Nat.add_zero] using hMem i hi j hj l hl)
  obtain ⟨hLp,hSize⟩ := normalizedCylinder_memLp_and_lpNorm_le hBound.2.1
  exact ⟨hG,hRead,hLp,hSize.trans (by simpa only [Nat.add_zero] using hBound.2.2)⟩

end ChaplyginBlowup.Acoustic
