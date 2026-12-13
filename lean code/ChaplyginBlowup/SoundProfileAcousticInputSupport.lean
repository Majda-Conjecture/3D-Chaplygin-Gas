import ChaplyginBlowup.SoundProfileAcousticTransverseBudget
import ChaplyginBlowup.SoundProfileCenteredKnownAcousticForcing
import ChaplyginBlowup.SoundProfileActualAcousticRemainder

/-! The entire source before the longitudinal projection is supported on
the common moving label set, including both one-sided time faces. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open Angle

/-- The original two sums, incoming slow term, and transverse correction
on the common physical slab. -/
def closedProfileAcousticInput (T p : ℝ) (n : ℕ) (Z : SpaceTime → SoundState)
    (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (κ : SpaceTime × ℝ → Space) (w : SpaceTime × ℝ) : SoundState :=
  let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
  let V₀ := Function.update V n (U n)
  let G := closedProfileKnownForcing T n b V₀
  closedProfileSlowLinearization T Z (U n) w + (G w-averageOf p (fun θ => G (w.1,θ))) +
    closedProfileAcousticTransverseInput T Z κ w

private theorem profile_fderivWithin_zero_off_labels {T : ℝ} {K : Set Space} (hK : IsClosed K)
    (Y : SpaceTime → Space) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime × ℝ → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContinuousOn Y S → (∀ z ∈ Ω, Y z.1 ∉ K → F z = 0) →
    ∀ w ∈ Ω, Y w.1 ∉ K → fderivWithin ℝ F Ω w = 0 := by
  intro S Ω hY hF w hw hy
  have hC : ContinuousOn (Y ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime)) Ω :=
    hY.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hNear : ∀ᶠ z in 𝓝[Ω] w, Y z.1 ∉ K := (hC w hw).eventually
    (hK.isOpen_compl.mem_nhds (show Y w.1 ∈ Kᶜ from hy))
  have hEq : F =ᶠ[𝓝[Ω] w] (fun _ => (0:E)) := by
    filter_upwards [self_mem_nhdsWithin,hNear] with z hz hne
    exact hF z hz hne
  rw [hEq.fderivWithin_eq_of_mem hw]
  change fderivWithin ℝ (Function.const (SpaceTime × ℝ) (0:E)) Ω w = 0
  rw [fderivWithin_const]
  rfl

set_option maxHeartbeats 10500000 in
theorem closedProfileAcousticInput_off_labels {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 1 ≤ n) {K : Set Space} (hK : IsClosed K) (Y b : SpaceTime → Space)
    (Z : SpaceTime → SoundState) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (κ : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContinuousOn Y S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ i ∈ Finset.Icc 1 n, ∀ w ∈ Ω, Y w.1 ∉ K → U i w = 0) →
    (∀ w ∈ Ω, Y w.1 ∉ K → κ w = 0) →
    ∀ w ∈ Ω, Y w.1 ∉ K → closedProfileAcousticInput T p n Z b M U κ w = 0 := by
  intro S Ω hY hb hReg hU hκ w hw hy
  let M₀ := Function.update M n (0 : SpaceTime → SoundState)
  let U₀ := Function.update U n (0 : SoundProfile)
  let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
  let V₀ := Function.update V n (U n)
  let G := closedProfileKnownForcing T n b V₀
  let H := profileOscillatoryIntegrand T n b M₀ U₀
  have hnI : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hOff₀ (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ∀ w ∈ Ω, Y w.1 ∉ K → U₀ i w = 0 := by
    by_cases he : i = n
    · subst i
      rw [show U₀ n = 0 from Function.update_self _ _ _]
      exact fun _ _ _ => rfl
    · rw [show U₀ i = U i from Function.update_of_ne he _ _]
      exact hU i hi
  have hDer (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (v : SpaceTime × ℝ) (hv : v ∈ Ω) (ho : Y v.1 ∉ K) :
      fderivWithin ℝ (U₀ i) Ω v = 0 :=
    profile_fderivWithin_zero_off_labels hK Y (U₀ i) hY (hOff₀ i hi) v hv ho
  have hPair {l k : ℕ} (hl : 1 ≤ l) {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs l (n-1) k) :
      ij.1 ∈ Finset.Icc 1 n ∧ ij.2 ∈ Finset.Icc 1 n := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Finset.mem_Icc.mpr ⟨hl.trans (Finset.mem_Icc.mp h₁).1,(Finset.mem_Icc.mp h₁).2.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨hl.trans (Finset.mem_Icc.mp h₂).1,(Finset.mem_Icc.mp h₂).2.trans (Nat.sub_le _ _)⟩⟩
  have hOsc (v : SpaceTime × ℝ) (hv : v ∈ Ω) (ho : Y v.1 ∉ K) : H v = 0 := by
    let W (i : ℕ) (z : SpaceTime × ℝ) := M₀ i z.1+U₀ i z
    have hSlow : (∑ ij ∈ profileLevelPairs 1 (n-1) n,
        (closedProfileSpatialProduct T (U₀ ij.1) (W ij.2) v +
          closedProfileSpatialProduct T (M₀ ij.1 ∘ Prod.fst) (U₀ ij.2) v)) = 0 := by
      apply Finset.sum_eq_zero
      intro ij hi
      have h := hPair le_rfl hi
      have hDiff := hDer _ h.2 v hv ho
      dsimp only [Ω,S] at hDiff
      simp [closedProfileSpatialProduct,hOff₀ _ h.1 v hv ho,hDiff]
    have hFast : (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), closedProfileFastProduct T b (W ij.1) (U₀ ij.2) v) = 0 := by
      apply Finset.sum_eq_zero
      intro ij hi
      change profileFastProduct (b v.1) (W ij.1 v) (fderivWithin ℝ (U₀ ij.2) Ω v (0,1)) = 0
      rw [hDer _ (hPair (by decide : 1 ≤ 2) hi).2 v hv ho,zero_apply]
      simp [profileFastProduct,soundExchange]
    have hOne := hDer 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩) v hv ho
    change _ + _ + closedProfileVelocityModulation T b (W n) (U₀ 1) v = 0
    rw [hSlow,hFast]
    change 0 + 0 + (inner ℝ (b v.1) (W n v).fst • (fderivWithin ℝ (U₀ 1) Ω v (0,1)).fst,0) = 0
    rw [hOne]
    simp
  obtain ⟨_,hEq⟩ := profile_centeredKnownForcing_eq_earlierProfiles hT hp hn b M U hb hReg
  have hc : G w-averageOf p (fun θ => G (w.1,θ)) = 0 := by
    have h := hEq hw
    change G w-averageOf p (fun θ => G (w.1,θ)) = H w-averageOf p (fun θ => H (w.1,θ)) at h
    rw [h,hOsc w hw hy,show (fun θ => H (w.1,θ)) = 0 from funext fun θ => hOsc (w.1,θ) ⟨hw.1,mem_univ _⟩ hy]
    simp [averageOf]
  have hD : fderivWithin ℝ (U n) Ω w = 0 :=
    profile_fderivWithin_zero_off_labels hK Y (U n) hY (hU n hnI) w hw hy
  have hL : closedProfileSlowLinearization T Z (U n) w = 0 := by
    change soundJetResidual (Z w.1) ((fderivWithin ℝ (U n) Ω w).comp (inl ℝ SpaceTime ℝ))+
      soundSpaceOperator (U n w) (fderivWithin ℝ Z S w.1) = 0
    rw [hD,hU n hnI w hw hy]
    simp [soundJetResidual]
  let B (z : SpaceTime × ℝ) : SoundState := (κ z,0)
  have hOffB (z : SpaceTime × ℝ) (hz : z ∈ Ω) (he : Y z.1 ∉ K) : B z = 0 := by
    change (κ z,0) = 0
    rw [hκ z hz he]
    rfl
  have hKder := profile_fderivWithin_zero_off_labels hK Y B hY hOffB w hw hy
  have hTrans : closedProfileAcousticTransverseInput T Z κ w = 0 := by
    have hA : closedProfileSpatialProduct T B (Z ∘ Prod.fst) w = 0 := by
      simp [closedProfileSpatialProduct,hOffB w hw hy]
    have hB : closedProfileSpatialProduct T (Z ∘ Prod.fst) B w = 0 := by
      simp [closedProfileSpatialProduct,hKder]
    change ((2:ℝ) • (closedProfileSpatialProduct T B (Z ∘ Prod.fst) w).fst,
      (closedProfileSpatialProduct T B (Z ∘ Prod.fst) w).snd+(closedProfileSpatialProduct T (Z ∘ Prod.fst) B w).snd) = 0
    rw [hA,hB]
    simp
  change closedProfileSlowLinearization T Z (U n) w+(G w-averageOf p (fun θ => G (w.1,θ)))+
    closedProfileAcousticTransverseInput T Z κ w = 0
  rw [hL,hc,hTrans]
  simp

set_option maxHeartbeats 10000000 in
theorem closedProfileAcousticRemainder_eq_projection_of_input {T p : ℝ} {n : ℕ} {K : Set Space}
    (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space) (R' : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let V₀ := Function.update V n (U n)
    let G := closedProfileKnownForcing T n b V₀
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) w +
      (G w-averageOf p (fun β => G (w.1,β)))
    let F := closedProfileAcousticInput T p n Z b M U κ
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ κ Ω →
    (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ w ∈ Ω, Y w.1 ∉ K → F w = 0) → (∀ w ∈ Ω, Y w.1 ∉ K → R' w = 0) →
    (∀ t ∈ I, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      (R' (z,θ)).fst = phaseLongitudinal (b z) (read (z,θ)).fst +
        (2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (κ (z,θ))) ∧
      (R' (z,θ)).snd = (read (z,θ)).snd +
        (fderiv ℝ (fun x => c (t,x)) z.2 (κ (z,θ))-c z*spatialDivergence (fun x => κ (x,θ)) z)) →
    EqOn R' (fun w => (phaseLongitudinal (b w.1) (F w).fst,(F w).snd)) Ω := by
  intro I S Ω Z V V₀ G read F hv hc hκ hInv hFoff hRoff hRead w hw
  rcases w with ⟨⟨s,x⟩,θ⟩
  let t : I := ⟨s,hw.1.1⟩
  by_cases h : Y (s,x) ∈ K
  · have hh := hRead s t.property (Y (s,x)) h θ
    change (R' ((s,X (s,Y (s,x))),θ)).fst = _ ∧ (R' ((s,X (s,Y (s,x))),θ)).snd = _ at hh
    have hBack : X (s,Y (s,x)) = x := hInv t x
    rw [hBack] at hh
    have hT := closedProfileAcousticTransverseInput_eq_closedSlice v c κ hv hc hκ t x θ
    change R' ((s,x),θ) = (phaseLongitudinal (b (s,x)) (F ((s,x),θ)).fst,(F ((s,x),θ)).snd)
    have he : F ((s,x),θ) = read ((s,x),θ)+closedProfileAcousticTransverseInput T Z κ ((s,x),θ) := rfl
    rw [he,hT]
    exact Prod.ext (by rw [Prod.fst_add,map_add,map_smul]; exact hh.1) hh.2
  · change R' ((s,x),θ) = (phaseLongitudinal (b (s,x)) (F ((s,x),θ)).fst,(F ((s,x),θ)).snd)
    rw [hFoff _ hw h,hRoff _ hw h]
    simp
    rfl

end ChaplyginBlowup.Acoustic
