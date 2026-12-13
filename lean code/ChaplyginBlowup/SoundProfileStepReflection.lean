import ChaplyginBlowup.SeedPositiveProfileRemainderReflection
import ChaplyginBlowup.SoundProfilePretransverseAcousticReadout
import ChaplyginBlowup.SoundLongitudinalProfile

/-! Reflection of the original remainders on the closed slab and hence
of the outgoing acoustic primitive, once the selected mean and transverse
solutions have their reflection. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle Ray

private theorem soundProfile_reflection_of_open {T : ℝ} (hT : 0 < T) {R : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := O ×ˢ (univ : Set ℝ)
    ContinuousOn R Ω →
    (∀ w ∈ Ω₀, R (soundProfileInputReflect w) = soundStateReflect (R w)) →
    ∀ w ∈ Ω, R (soundProfileInputReflect w) = soundStateReflect (R w) := by
  intro S O Ω Ω₀ hR hSym
  have hSub : Ω₀ ⊆ Ω := prod_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) Subset.rfl
  have hDense : Ω ⊆ closure Ω₀ := by
    simp only [Ω,Ω₀,O,S,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have hMap : MapsTo soundProfileInputReflect Ω Ω := fun _ hw => ⟨⟨hw.1.1,mem_univ _⟩,mem_univ _⟩
  exact EqOn.of_subset_closure (f := R ∘ soundProfileInputReflect) (g := soundStateReflect ∘ R) hSym
    (hR.comp soundProfileInputReflect.continuous.continuousOn hMap)
    (soundStateReflect.continuous.comp_continuousOn hR) hSub hDense

set_option maxHeartbeats 9500000 in
theorem closedProfileRemainder_reflect_on_closedSlab {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n)
    (Z : SpaceTime → SoundState) (m : SpaceTime → Space) (V : ℕ → SoundProfile) (W U R : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let parity (g : SoundProfile) := ∀ e ∈ Ω, g (soundProfileInputReflect e) = soundStateReflect (g e)
    ContDiffOn ℝ ∞ Z S → (∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z)) →
    (∀ z ∈ S, m (soundSpaceReflect z) = m z) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧ parity (V j)) →
    ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ W Ω → parity W → parity U →
    EqOn R (fun e => profileLinearized Z W e+profileKnownForce n (m e.1) V e+
      (⟪m e.1,(U e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)) (O ×ˢ univ) →
    parity R := by
  intro S O Ω parity hZ hZSym hMSym hPrev hR hW hWSym hUSym hRaw
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  have hMap : MapsTo soundSpaceReflect O O := fun _ he => ⟨he.1,mem_univ _⟩
  apply soundProfile_reflection_of_open hT hR.continuousOn
  intro w hw
  have hwr : soundProfileInputReflect w ∈ O ×ˢ (univ : Set ℝ) := ⟨hMap hw.1,mem_univ _⟩
  change R (soundProfileInputReflect w) = soundStateReflect (R w)
  rw [hRaw hwr,hRaw hw]
  exact soundProfileRemainder_reflect_positive (isOpen_Ioo.prod isOpen_univ) hMap hn
    ((hZ.mono hOS).differentiableOn (by simp))
    (fun j lo hi => ((hPrev j (Finset.mem_Icc.mpr ⟨lo,hi.le⟩)).1.mono hSub).differentiableOn (by simp))
    ((hW.mono hSub).differentiableOn (by simp))
    (fun z hz => hZSym z (hOS hz)) (fun z hz => hMSym z (hOS hz))
    (fun j lo hi y hy => (hPrev j (Finset.mem_Icc.mpr ⟨lo,hi.le⟩)).2 y (hSub hy))
    (fun y hy => hWSym y (hSub hy)) (fun y hy => hUSym y (hSub hy)) w hw

set_option maxHeartbeats 10500000 in
theorem closedLongitudinalProfile_reflect_of_actualTransverse {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (Z : SpaceTime → SoundState) (m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (R R' : SoundProfile) (κ : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (m w.1) (fun β => R' (w.1,β)) w.2
    ContDiffOn ℝ ∞ Z S → (∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z)) →
    (∀ z ∈ S, c (soundSpaceReflect z) = c z ∧ m (soundSpaceReflect z) = m z) →
    ContDiffOn ℝ ∞ R' Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ w ∈ Ω, R (soundProfileInputReflect w) = soundStateReflect (R w)) →
    (∀ w ∈ Ω, κ (soundProfileInputReflect w) = -κ w) →
    EqOn R' (fun w => R w+closedProfileSlowLinearization T Z B w) Ω →
    (∀ z ∈ S, Function.Periodic (fun β => R' (z,β)) p ∧ averageOf p (fun β => R' (z,β)) = 0) →
    (∀ w ∈ Ω, R' (soundProfileInputReflect w) = soundStateReflect (R' w)) ∧
    ∀ w ∈ Ω, P (soundProfileInputReflect w) = soundStateReflect (P w) := by
  intro S Ω B P hZ hZsym hCM hR' hκ hRsym hκsym hRread hAngles
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω₀ := O ×ˢ (univ : Set ℝ)
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : Ω₀ ⊆ Ω := prod_mono hOS Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hΩ₀ : IsOpen Ω₀ := hO.prod isOpen_univ
  have hMap : MapsTo soundSpaceReflect O O := fun _ hw => ⟨hw.1,mem_univ _⟩
  have hB : ContDiffOn ℝ ∞ B Ω := hκ.prodMk contDiffOn_const
  have hBsym (w : SpaceTime × ℝ) (hw : w ∈ Ω) : B (soundProfileInputReflect w) = soundStateReflect (B w) := by
    change (κ (soundProfileInputReflect w), (0:ℝ)) = (-κ w,0)
    rw [hκsym w hw]
  have hSlow (w : SpaceTime × ℝ) (hw : w ∈ Ω₀) :
      closedProfileSlowLinearization T Z B w = profileLinearized Z B w := by
    have hNs : Icc (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 w.1 :=
      Filter.mem_of_superset (hO.mem_nhds hw.1) hOS
    have hNΩ : ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ∈ 𝓝 w :=
      Filter.mem_of_superset (hΩ₀.mem_nhds hw) hSub
    unfold closedProfileSlowLinearization profileLinearized profileSlowJet
    dsimp only
    rw [fderivWithin_of_mem_nhds hNs,fderivWithin_of_mem_nhds hNΩ]
  have hSym (w : SpaceTime × ℝ) (hw : w ∈ Ω) : R' (soundProfileInputReflect w) = soundStateReflect (R' w) := by
    apply soundProfile_reflection_of_open hT hR'.continuousOn _ w hw
    intro z hz
    have hzr : soundProfileInputReflect z ∈ Ω₀ := ⟨hMap hz.1,mem_univ _⟩
    have hLin := soundProfileLinearized_reflect hO hMap ((hZ.mono hOS).differentiableOn (by simp))
      ((hB.mono hSub).differentiableOn (by simp)) (fun y hy => hZsym y (hOS hy))
      (fun y hy => hBsym y (hSub hy)) hz
    rw [hRread (hSub hzr),hRread (hSub hz)]
    change R (soundProfileInputReflect z)+closedProfileSlowLinearization T Z B (soundProfileInputReflect z) =
      soundStateReflect (R z+closedProfileSlowLinearization T Z B z)
    rw [hRsym z (hSub hz),hSlow _ hzr,hSlow _ hz,hLin,map_add]
  refine ⟨hSym,?_⟩
  rintro ⟨z,β⟩ hz
  have hSlice : Continuous (fun θ => R' (z,θ)) := continuousOn_univ.mp (hR'.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun θ _ => ⟨hz.1,mem_univ θ⟩))
  have h := longitudinalPrimitive_reflect hp (hCM z hz.1).1 (hCM z hz.1).2 hSlice
    (hAngles z hz.1).1 (hAngles z hz.1).2 (fun θ => hSym (z,θ) ⟨hz.1,mem_univ θ⟩) β
  simpa only [P,soundProfileInputReflect_apply,longitudinalProfile_eq] using h

end ChaplyginBlowup.Acoustic
