import ChaplyginBlowup.SoundProfileAcousticInputSupport

/-! The actual source is periodic on both time faces as well as the interior.
Angle translation preserves the domain of each one-sided derivative. -/

noncomputable section

open Set Function
open scoped Pointwise

namespace ChaplyginBlowup.Acoustic

theorem fderivWithin_closedProfile_periodic {T p : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SpaceTime × ℝ → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    (∀ z ∈ S, Periodic (fun θ => F (z,θ)) p) →
    ∀ z ∈ S, Periodic (fun θ => fderivWithin ℝ F Ω (z,θ)) p := by
  intro S Ω hF z hz θ
  let a : SpaceTime × ℝ := (0,p)
  have ht : a +ᵥ Ω = Ω := by
    ext w
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Ω, Set.mem_prod]
    simp [a]
  have hEq : EqOn (fun w => F (w+a)) F Ω := by
    rintro ⟨x,β⟩ hw
    simpa only [a,Prod.mk_add_mk,add_zero] using hF x hw.1 β
  have hw : (z,θ) ∈ Ω := ⟨hz,mem_univ _⟩
  have he := fderivWithin_congr' (𝕜 := ℝ) hEq hw
  rw [fderivWithin_comp_add_right,ht] at he
  simpa only [a,Prod.mk_add_mk,add_zero] using he

set_option maxHeartbeats 5000000 in
theorem closedProfileAcousticInput_periodic {T p : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (Z : SpaceTime → SoundState) (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ i ∈ Finset.Icc 1 n, ∀ z ∈ S, Periodic (fun θ => U i (z,θ)) p) →
    (∀ z ∈ S, Periodic (fun θ => κ (z,θ)) p) →
    ∀ z ∈ S, Periodic (fun θ => closedProfileAcousticInput T p n Z b M U κ (z,θ)) p := by
  intro S hU hκ z hz θ
  let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
  let V₀ := Function.update V n (U n)
  have hv (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ∀ x ∈ S, Periodic (fun β => V₀ i (x,β)) p := by
    intro x hx β
    by_cases he : i = n
    · subst i
      simpa only [V₀,Function.update_self] using hU n hi x hx β
    · have h := hU i hi x hx β
      change U i (x,β+p) = U i (x,β) at h
      simpa only [V₀,Function.update_of_ne he,V] using congrArg (fun u => M i x+u) h
  have hPair {lo total : ℕ} (hlo : 1 ≤ lo) {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs lo (n-1) total) :
      ij.1 ∈ Finset.Icc 1 n ∧ ij.2 ∈ Finset.Icc 1 n := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Finset.mem_Icc.mpr ⟨hlo.trans (Finset.mem_Icc.mp h₁).1,(Finset.mem_Icc.mp h₁).2.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨hlo.trans (Finset.mem_Icc.mp h₂).1,(Finset.mem_Icc.mp h₂).2.trans (Nat.sub_le _ _)⟩⟩
  let G := closedProfileKnownForcing T n b V₀
  have hG : G (z,θ+p) = G (z,θ) := by
    unfold G closedProfileKnownForcing closedProfileKnownSlow
    congr 1
    · apply Finset.sum_congr rfl
      intro ij hi
      obtain ⟨ha,hb⟩ := hPair le_rfl hi
      have hs : V₀ ij.1 (z,θ+p) = V₀ ij.1 (z,θ) := hv _ ha z hz θ
      have hd := fderivWithin_closedProfile_periodic (T := T) (V₀ ij.2) (hv _ hb) z hz θ
      change fderivWithin ℝ (V₀ ij.2) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) (z,θ+p) = _ at hd
      simp only [closedProfileSpatialProduct,hs,hd]
    · apply Finset.sum_congr rfl
      intro ij hi
      obtain ⟨ha,hb⟩ := hPair (by decide : 1 ≤ 2) hi
      have hs : V₀ ij.1 (z,θ+p) = V₀ ij.1 (z,θ) := hv _ ha z hz θ
      have hd := fderivWithin_closedProfile_periodic (T := T) (V₀ ij.2) (hv _ hb) z hz θ
      change fderivWithin ℝ (V₀ ij.2) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) (z,θ+p) = _ at hd
      simp only [closedProfileFastProduct,closedProfileAngleDerivative,hs,hd]
  have hni : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hU' : U n (z,θ+p) = U n (z,θ) := hU n hni z hz θ
  have hD := fderivWithin_closedProfile_periodic (T := T) (U n) (hU n hni) z hz θ
  change fderivWithin ℝ (U n) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) (z,θ+p) = _ at hD
  have hL : closedProfileSlowLinearization T Z (U n) (z,θ+p) = closedProfileSlowLinearization T Z (U n) (z,θ) := by
    simp only [closedProfileSlowLinearization,hU',hD]
  let K (w : SpaceTime × ℝ) : SoundState := (κ w,0)
  have hk : ∀ x ∈ S, Periodic (fun β => K (x,β)) p := fun x hx β =>
    congrArg (fun a : Space => (a,(0:ℝ))) (hκ x hx β)
  have hKv : K (z,θ+p) = K (z,θ) := hk z hz θ
  have hKd := fderivWithin_closedProfile_periodic (T := T) K hk z hz θ
  have hZd := fderivWithin_closedProfile_periodic (T := T) (Z ∘ Prod.fst) (p := p) (fun _ _ _ => rfl) z hz θ
  have hTrans : closedProfileAcousticTransverseInput T Z κ (z,θ+p) = closedProfileAcousticTransverseInput T Z κ (z,θ) := by
    change let A (β : ℝ) := closedProfileSpatialProduct T K (Z ∘ Prod.fst) (z,β)
      let B (β : ℝ) := closedProfileSpatialProduct T (Z ∘ Prod.fst) K (z,β)
      ((2:ℝ) • (A (θ+p)).fst,(A (θ+p)).snd+(B (θ+p)).snd) = ((2:ℝ) • (A θ).fst,(A θ).snd+(B θ).snd)
    change fderivWithin ℝ K ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) (z,θ+p) = _ at hKd
    change fderivWithin ℝ (Z ∘ Prod.fst) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) (z,θ+p) = _ at hZd
    simp only [closedProfileSpatialProduct,hKv,hKd,hZd,Function.comp_apply]
  change closedProfileSlowLinearization T Z (U n) (z,θ+p) + (G (z,θ+p)-Angle.averageOf p (fun β => G (z,β))) +
    closedProfileAcousticTransverseInput T Z κ (z,θ+p) = _
  simp only [hL,hG,hTrans]
  rfl

end ChaplyginBlowup.Acoustic
