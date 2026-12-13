import ChaplyginBlowup.SeedFirstAcousticClosedReadout

/-! The first transverse and longitudinal profiles are supported
in the common compact spatial support of the actual amplitude. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic Angle

set_option maxHeartbeats 11900000 in
theorem seedFirstProfiles_zero_outside_amplitude_slices {T p : ℝ}
    {f : ℝ → ℝ} {a m v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {V : ℕ → SoundProfile} {K : ℝ → Set Space} (hK : ∀ t, IsClosed (K t)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2 (a z)/c z-spatialDivergence a z
    (∀ t ∈ I, ∀ x ∉ K t, a (t,x) = 0) → V 1 = (fun z => (f z.2 • a z.1,0)) →
    (∀ z ∈ Ω, (V 2 z).fst = (normalizedPrimitive p f z.2*d z.1/‖m z.1‖^2) • m z.1) →
    (∀ z ∈ Ω, (V 2 z).snd =
      (2*⟪m z.1, velocityJacobian v z.1 (a z.1)⟫_ℝ/(c z.1*‖m z.1‖^2))*
        normalizedPrimitive p f z.2) →
    ∀ j ∈ Finset.Icc 1 2, ∀ t ∈ I, ∀ x ∉ K t, ∀ θ, V j ((t,x),θ) = 0 := by
  intro I S Ω d hA hV₁ hv hc j hj t ht x hx θ
  have hZero := hA t ht x hx
  have hj' : j = 1 ∨ j = 2 := by have := Finset.mem_Icc.mp hj; omega
  rcases hj' with rfl | rfl
  · rw [hV₁]
    change (f θ • a (t,x),(0:ℝ)) = 0
    rw [hZero,smul_zero]
    rfl
  · have hNz : ((t,x),θ) ∈ Ω := ⟨⟨ht,mem_univ x⟩,mem_univ θ⟩
    have hNx : ∀ᶠ y in 𝓝 x, y ∉ K t := (hK t).isOpen_compl.mem_nhds hx
    have hNear : (fun y => a (t,y)) =ᶠ[𝓝 x] (0:Space → Space) := by
      filter_upwards [hNx] with y hy
      exact hA t ht y hy
    have hDer : fderiv ℝ (fun y => a (t,y)) x = 0 :=
      hNear.fderiv_eq.trans (by rw [fderiv_zero] <;> rfl)
    have hDiv : spatialDivergence a (t,x) = 0 := by
      change divergence (fun y => a (t,y)) x = 0
      simp only [divergence,hDer,zero_apply,PiLp.zero_apply,Finset.sum_const_zero]
    have hd : d (t,x) = 0 := by
      change fderiv ℝ (fun y => c (t,y)) x (a (t,x))/c (t,x)-spatialDivergence a (t,x) = 0
      rw [hZero,map_zero,zero_div,hDiv,sub_self]
    apply Prod.ext
    · change (V 2 ((t,x),θ)).fst = 0
      rw [hv _ hNz,hd,mul_zero,zero_div,zero_smul]
    · change (V 2 ((t,x),θ)).snd = 0
      rw [hc _ hNz,hZero,map_zero,inner_zero_right,mul_zero,zero_div,zero_mul]

set_option maxHeartbeats 11900000 in
theorem seedFirstProfiles_eq_zero_outside_amplitude {T p : ℝ}
    {f : ℝ → ℝ} {a m v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {V : ℕ → SoundProfile} {K : Set Space} (hK : IsClosed K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2 (a z)/c z-spatialDivergence a z
    (∀ t ∈ I, ∀ x ∉ K, a (t,x) = 0) → V 1 = (fun z => (f z.2 • a z.1,0)) →
    (∀ z ∈ Ω, (V 2 z).fst = (normalizedPrimitive p f z.2*d z.1/‖m z.1‖^2) • m z.1) →
    (∀ z ∈ Ω, (V 2 z).snd =
      (2*⟪m z.1, velocityJacobian v z.1 (a z.1)⟫_ℝ/(c z.1*‖m z.1‖^2))*
        normalizedPrimitive p f z.2) →
    ∀ j ∈ Finset.Icc 1 2, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0 := by
  exact seedFirstProfiles_zero_outside_amplitude_slices (K := fun _ => K) (fun _ => hK)

end ChaplyginBlowup.Seed
