import ChaplyginBlowup.SoundProfileRecursionPreservation

/-! Inserting the actual mean, transverse field, and next acoustic
profile cancels the current coefficient and keeps the earlier ones.
The cancellation uses the fast-symbol identity even off the packet. -/

noncomputable section

open Set Function
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7500000 in
theorem soundProfileCoefficients_cancel_after_actualStage {O : Set SpaceTime} (hO : IsOpen O)
    {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    (Z M : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile)
    (κ : SpaceTime × ℝ → Space) (R P : SoundProfile)
    (a : SpaceTime → Space) (f fθ : SpaceTime × ℝ → ℝ) :
    let m := spatialGradient φ
    let Ω := O ×ˢ (univ : Set ℝ)
    let K (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let B (w : SpaceTime × ℝ) := M w.1+V n w
    let W (w : SpaceTime × ℝ) := B w+K w
    let U := Function.update (Function.update V n W) (n+1) P
    (∀ x ∈ O, DifferentiableAt ℝ φ x) →
    (∀ x ∈ O, materialDerivative (fun z => (Z z).fst) φ x = 0) →
    (∀ x ∈ O, ⟪m x,a x⟫ = 0) →
    (∀ w ∈ Ω, V 1 w = (f w • a w.1,0)) →
    (∀ w ∈ Ω, profileAngleDerivative (V 1) w = (fθ w • a w.1,0)) →
    ContDiffOn ℝ ∞ M O → ContDiffOn ℝ ∞ (V n) Ω → ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ P Ω →
    (∀ w ∈ Ω, ⟪m w.1,κ w⟫ = 0) →
    EqOn R (fun w => profileLinearized Z W w + (profileKnownForce n (m w.1) V w+
      (⟪m w.1,(B w).fst⟫ • (profileAngleDerivative (V 1) w).fst,0))) Ω →
    (∀ x ∈ O, ∀ θ, (-(Z x).snd) • soundExchange (m x) (deriv (fun β => P (x,β)) θ)+R (x,θ) = 0) →
    (∀ k < n, EqOn (soundProfileCoefficient N k Z φ V) 0 Ω) →
    ∀ k ≤ n, EqOn (soundProfileCoefficient N k Z φ U) 0 Ω := by
  intro m Ω K B W U hφ hPhase ha hV₁ hVθ hM hV hκ hP hOrth hR hFast hLower
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hW : ContDiffOn ℝ ∞ W Ω :=
    ((hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add hV).add (hκ.prodMk contDiffOn_const)
  have hOlder (j : ℕ) (hj : j < n) : U j = V j := by
    change Function.update (Function.update V n W) (n+1) P j = V j
    rw [Function.update_of_ne (by omega : j ≠ n+1),Function.update_of_ne hj.ne]
  have hOne : U 1 = V 1 := hOlder 1 (by omega)
  have hUₙ : U n = W := by
    change Function.update (Function.update V n W) (n+1) P n = W
    rw [Function.update_of_ne (by omega : n ≠ n+1),Function.update_self]
  have hNext : U (n+1) = P := Function.update_self _ _ _
  intro k hk w hw
  have hx := hw.1
  rcases lt_or_eq_of_le hk with hkn | he
  · have hSame (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ k) : V j = U j := (hOlder j (hj.trans_lt hkn)).symm
    by_cases he : k+1 = n
    · have hOld : DifferentiableAt ℝ (V (k+1)) w := by
        rw [he]
        exact (hV.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
      have hNew : DifferentiableAt ℝ (U (k+1)) w := by
        rw [he,hUₙ]
        exact (hW.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
      have hK (θ : ℝ) : soundExchange (m w.1) (K (w.1,θ)) = 0 := by
        simp only [K,soundExchange,zero_smul,hOrth (w.1,θ) ⟨hx,mem_univ θ⟩]
        rfl
      have hUpdate (s : ℝ) : U (k+1) (w.1,s) = V (k+1) (w.1,s)+M w.1+K (w.1,s) := by
        rw [he,hUₙ]
        change (M w.1+V n (w.1,s))+K (w.1,s) = _
        rw [add_comm (M w.1)]
      have hEqual := soundProfileCoefficient_eq_after_mean_transverse_update (N := N)
        (hφ w.1 hx) (hPhase w.1 hx) hSame hOld hNew (M w.1) (fun θ => K (w.1,θ)) hK hUpdate
      exact hEqual.symm.trans (hLower k hkn hw)
    · have hEqual := soundProfileCoefficient_eq_of_prefix_and_exchange (N := N)
        (w := w) (hφ w.1 hx) (hPhase w.1 hx) hSame
        (by rw [hOlder (k+1) (by omega)])
      exact hEqual.symm.trans (hLower k hkn hw)
  · subst k
    have hOneV : U 1 w = (f w • a w.1,0) := by rw [hOne]; exact hV₁ w hw
    have hOneD : profileAngleDerivative (U 1) w = (fθ w • a w.1,0) := by rw [hOne]; exact hVθ w hw
    have hCoeff := soundProfileCoefficient_intermediate_triangular hn hN (hφ w.1 hx) (hPhase w.1 hx)
      (ha w.1 hx) hOneV hOneD
    have hRead : profileAngleDerivative P w = deriv (fun β => P (w.1,β)) w.2 := by
      have hPdiff := (hP.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
      exact ((hPdiff.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right w.1 w.2)).hasDerivAt.deriv).symm
    have hLowerRead : profileLinearized Z (U n) w + profileKnownForce n (m w.1) U w +
        (⟪m w.1,(U n w).fst⟫ • (fθ w • a w.1),0) = R w := by
      rw [hUₙ,profileKnownForce_congr hOlder,hR hw]
      change profileLinearized Z W w + profileKnownForce n (m w.1) V w +
        (⟪m w.1,(B w+K w).fst⟫ • (fθ w • a w.1),0) =
        profileLinearized Z W w + (profileKnownForce n (m w.1) V w +
          (⟪m w.1,(B w).fst⟫ • (profileAngleDerivative (V 1) w).fst,0))
      rw [hVθ w hw,Prod.fst_add,inner_add_right,show (K w).fst = κ w from rfl,hOrth w hw,add_zero,add_assoc]
    change soundProfileCoefficient N n Z φ U w = 0
    rw [hCoeff,hNext,hRead,hLowerRead]
    exact hFast w.1 hx w.2

end ChaplyginBlowup.Acoustic
