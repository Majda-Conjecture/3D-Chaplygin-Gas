import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.SoundProfileFirstReflection

/-! Reflection of the two literal starting profiles and of the finite
physical approximation used in Proposition 5.3. -/

noncomputable section

open Set Finset InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray

set_option maxHeartbeats 8500000 in
/-- If the first prefix consists of the actual leading wave and its acoustic
primitive, reflection holds on the complete closed cylinder. -/
theorem ClosedSoundProfilePrefix.firstProfiles_reflect {T w R : ℝ} {N : ℕ}
    {X b : SpaceTime → Space} {K : Set Space} {v a : SpaceTime → Space}
    {c φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hPer : Function.Periodic f (2*Real.pi))
    (hf₀ : averageOf (2*Real.pi) f = 0) (hfOdd : Function.Odd f) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let D (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    let P₂ (z : SpaceTime × ℝ) := longitudinalProfile (2*Real.pi) (c z.1) (b z.1)
      (fun β => D (z.1,β)) z.2
    ∀ P : ClosedSoundProfilePrefix T w R N 2 X b K Z φ amp K₁,
      P.mean = 0 → P.oscillation 2 = P₂ →
      ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
      (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧
        b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
      ∀ i ∈ Finset.Icc 1 2, ∀ z ∈ Ω,
        P.mean i (soundSpaceReflect z.1)+P.oscillation i (soundProfileInputReflect z) =
          soundStateReflect (P.mean i z.1+P.oscillation i z) := by
  intro I S Ω Z κ K₁ D P₂ P hMean hP₂ hv hc ha hReflection i hi z hz
  have hp : 0 < 2*Real.pi := by positivity
  obtain ⟨hK,_,hP⟩ := closedFirstProfiles_reflect (T := T) hp v c b a f hf hPer hf₀ hfOdd hv hc ha hReflection z hz
  have hi' := Finset.mem_Icc.mp hi
  have hIndex : i=1 ∨ i=2 := by omega
  rw [hMean]
  simp only [Pi.zero_apply,zero_add]
  rcases hIndex with rfl|rfl
  · rw [P.first_eq]
    exact hK
  · rw [hP₂]
    exact hP

/-- The phase pulled back by the actual odd forward flow is odd in the
physical spatial variable, including at the two temporal endpoints. -/
theorem actualFlowPhase_reflect {T : ℝ} {X Y : SpaceTime → Space}
    (φ : SpaceTime → ℝ) (m₀ : Space)
    (hX : ∀ (t : Icc (0:ℝ) T) y, X (t,-y) = -X (t,y))
    (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
    (hPhase : ∀ (t : Icc (0:ℝ) T) y, φ (t,X (t,y)) = ⟪m₀,y⟫_ℝ) :
    ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), φ (soundSpaceReflect z) = -φ z := by
  rintro ⟨t,x⟩ hx
  let τ : Icc (0:ℝ) T := ⟨t,hx.1⟩
  change φ (τ,-x) = -φ (τ,x)
  calc
    φ (τ,-x) = φ (τ,X (τ,-Y (τ,x))) := by rw [hX,hXY]
    _ = ⟪m₀,-Y (τ,x)⟫_ℝ := hPhase _ _
    _ = -φ (τ,x) := by rw [inner_neg_right,← hPhase,hXY]

/-- Reflection of the physical approximation formed from the same completed
prefix that supplies the normalized residual and the cylinder norms. -/
theorem ClosedSoundProfilePrefix.phaseGraph_reflect {T w R freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp leading) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let A (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    (∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) →
    (∀ z ∈ S, φ (soundSpaceReflect z) = -φ z) →
    (∀ i ∈ Finset.Icc 1 N, ∀ z ∈ Ω,
      P.mean i (soundSpaceReflect z.1)+P.oscillation i (soundProfileInputReflect z) =
        soundStateReflect (P.mean i z.1+P.oscillation i z)) →
    ∀ z ∈ S, A (soundSpaceReflect z) = soundStateReflect (A z) := by
  intro S Ω V A hOld hφ hV
  exact finiteSoundPhaseGraph_reflect N freq hOld hφ hV

end ChaplyginBlowup.Acoustic
