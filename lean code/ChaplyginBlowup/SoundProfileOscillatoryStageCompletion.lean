import ChaplyginBlowup.SoundProfileOscillatorySumBounds
import ChaplyginBlowup.SoundProfileVelocityFibreBudget

/-! The completed oscillation on the closed slab is the incoming
longitudinal profile plus the solved transverse velocity, with the same
normalization and the same physical support. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 16500000 in
theorem soundProfile_completedOscillation_of_transverse {T p w R A r Aκ rκ Dκ : ℝ}
    (hT : 0 < T) (hr : 0 ≤ r) (hrκ : 0 ≤ rκ)
    (hDκ : 0 ≤ Dκ) (X : SpaceTime → Space) (K : Set Space)
    (P : SoundProfile) (κ : SpaceTime × ℝ → Space) (N : ℕ) (H : ℕ → ℝ)
    (amp : Icc (0:ℝ) T → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let B (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let U := P+B
    let d := transverseLabelAngleAxis
    let J (V : SoundProfile) (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet d (amp t)⁻¹ (profileSoundFibre V) j t m
    let Jκ (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet d (amp t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
    let Stop (V : SoundProfile) (t : I) (j m : ℕ) (cap : ℝ) :=
      MemLp (J V t j m) 2 (profileCylinderMeasure w R) ∧ lpNorm (J V t j m) 2 (profileCylinderMeasure w R) ≤ cap ∧
      MemLp (J V t j m) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (J V t j m) ∞ (profileCylinderMeasure 0 R) ≤ cap
    let A₁ := max A Aκ
    let r₁ := max r rκ
    ContDiffOn ℝ ∞ P Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) →
    (∀ (t : I) y, y ∉ K → ∀ θ, P ((t,X (t,y)),θ) = 0) →
    (∀ (t : I) y, y ∉ K → ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    (∀ j ≤ N, 0 ≤ H j) → (∀ (t : I) j, j ≤ N → ∀ m, Stop P t j m (H j*weight (m+j) A r)) →
    (∀ (t : I) j, j ≤ N → ∀ m,
      let Q := Jκ t j m
      let cap := Dκ*weight (m+j) Aκ rκ
      MemLp Q 2 (profileCylinderMeasure w R) ∧ lpNorm Q 2 (profileCylinderMeasure w R) ≤ cap ∧
      MemLp Q ∞ (profileCylinderMeasure 0 R) ∧ lpNorm Q ∞ (profileCylinderMeasure 0 R) ≤ cap) →
    ContDiffOn ℝ ∞ U Ω ∧
    (∀ z ∈ S, Function.Periodic (fun θ => U (z,θ)) p ∧ averageOf p (fun θ => U (z,θ)) = 0) ∧
    (∀ (t : I) y, y ∉ K → ∀ θ, U ((t,X (t,y)),θ) = 0) ∧
    ∀ (t : I) j, j ≤ N → ∀ m, Stop U t j m ((H j+Dκ)*weight (m+j) A₁ r₁) := by
  intro I S Ω B U d J Jκ Stop A₁ r₁ hP hκ hPAng hκAng hPoff hκoff hH hPword hκword
  have hB : ContDiffOn ℝ ∞ B Ω := hκ.prodMk contDiffOn_const
  refine ⟨hP.add hB,?_,?_,?_⟩
  · intro z hz
    let inc := inl ℝ Space ℝ
    have hSlice {E : Type} [TopologicalSpace E] {F : SpaceTime × ℝ → E} (hF : ContinuousOn F Ω) :
        Continuous (fun θ => F (z,θ)) :=
      continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨hz,mem_univ θ⟩))
    refine ⟨?_,?_⟩
    · intro θ
      change P (z,θ+p)+(κ (z,θ+p),0) = P (z,θ)+(κ (z,θ),0)
      have hpθ : P (z,θ+p) = P (z,θ) := (hPAng z hz).1 θ
      have hκθ : κ (z,θ+p) = κ (z,θ) := (hκAng z hz).1 θ
      rw [hpθ,hκθ]
    · change averageOf p (fun θ => P (z,θ)+B (z,θ)) = 0
      unfold averageOf
      change p⁻¹ • (∫ θ in 0..p, P (z,θ)+B (z,θ)) = 0
      rw [intervalIntegral.integral_add ((hSlice hP.continuousOn).intervalIntegrable _ _)
        ((hSlice hB.continuousOn).intervalIntegrable _ _),smul_add]
      change averageOf p (fun θ => P (z,θ))+p⁻¹ • (∫ θ in 0..p, inc (κ (z,θ))) = 0
      rw [inc.intervalIntegral_comp_comm ((hSlice hκ.continuousOn).intervalIntegrable _ _),← map_smul]
      change averageOf p (fun θ => P (z,θ))+inc (averageOf p (fun θ => κ (z,θ))) = 0
      rw [(hPAng z hz).2,(hκAng z hz).2,map_zero,add_zero]
  · intro t y hy θ
    change P ((t,X (t,y)),θ)+(κ ((t,X (t,y)),θ),0) = 0
    rw [hPoff t y hy θ,hκoff t y hy θ]
    exact add_zero (0 : SoundState)
  · intro t j hj m
    obtain ⟨hP₂,hPb₂,hP₀,hPb₀⟩ := hPword t j hj m
    obtain ⟨hκ₂,hκb₂,hκ₀,hκb₀⟩ := hκword t j hj m
    obtain ⟨hB₂,hBb₂⟩ := memLp_soundVelocityProfileWord_le hT κ t j m (amp t)⁻¹ hκ hκ₂
    obtain ⟨hB₀,hBb₀⟩ := memLp_soundVelocityProfileWord_le hT κ t j m (amp t)⁻¹ hκ hκ₀
    obtain ⟨hU₂,hUb₂⟩ := memLp_soundProfile_mixedWord_add_le hT (by norm_num : (1:ℝ≥0∞) ≤ 2)
      P B t j m (amp t)⁻¹ hP hB hP₂ hPb₂ hB₂ (hBb₂.trans hκb₂)
    obtain ⟨hU₀,hUb₀⟩ := memLp_soundProfile_mixedWord_add_le hT (le_top : (1:ℝ≥0∞) ≤ ⊤)
      P B t j m (amp t)⁻¹ hP hB hP₀ hPb₀ hB₀ (hBb₀.trans hκb₀)
    have ha : weight (m+j) A r ≤ weight (m+j) A₁ r₁ := by
      unfold weight
      dsimp only [A₁,r₁]
      gcongr <;> exact le_max_left _ _
    have haκ : weight (m+j) Aκ rκ ≤ weight (m+j) A₁ r₁ := by
      unfold weight
      dsimp only [A₁,r₁]
      gcongr <;> exact le_max_right _ _
    have hLe : H j*weight (m+j) A r+Dκ*weight (m+j) Aκ rκ ≤ (H j+Dκ)*weight (m+j) A₁ r₁ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (hH j hj)) (mul_le_mul_of_nonneg_left haκ hDκ)
    exact ⟨hU₂,hUb₂.trans hLe,hU₀,hUb₀.trans hLe⟩

end ChaplyginBlowup.Acoustic
