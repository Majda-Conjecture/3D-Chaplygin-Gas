import ChaplyginBlowup.SoundProfileRemainderWithLabelSupport

/-! Insert the actual transverse solution into the closed remainder.
Its orthogonality leaves the mean equation and fast source unchanged. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 5250000 in
theorem exists_closedProfileRemainder_after_transverse {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) {K : Set Space} (hK : IsClosed K)
    (Z M : SpaceTime → SoundState) (m X Y : SpaceTime → Space)
    (V : ℕ → SoundProfile) (A : ℕ → SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space) :
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (inner ℝ (m w.1) (V n w).fst • (profileAngleDerivative (V 1) w).fst,0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z (fun a => W a+(κ a,0)) w+
      profileKnownForce n (m w.1) V w+
      (inner ℝ (m w.1) (W w).fst • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    ContinuousOn X S → ContinuousOn Y S →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (A j) S) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ y ∉ K, ∀ θ,
      V j ((t,X (t,y)),θ) = A j (t,X (t,y))) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    ContDiffOn ℝ ∞ κ Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) →
    (∀ w ∈ Ω, inner ℝ (m w.1) (κ w) = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    ∃ R : SoundProfile, ContDiffOn ℝ ∞ R Ω ∧ EqOn R F (O ×ˢ univ) ∧
      (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) := by
  intro I O S Ω W F₀ F hZ hM hm hX hY hXY hV hA hOsc hZero hMean hκ hκAng hκOrth hκOff
  let inc := inl ℝ Space ℝ
  let B : SoundProfile := inc ∘ κ
  let V' : ℕ → SoundProfile := Function.update V n (fun w => V n w+B w)
  have hB : ContDiffOn ℝ ∞ B Ω := inc.contDiff.comp_contDiffOn hκ
  have hBn : V' n = fun w => V n w+B w := Function.update_self _ _ _
  have hOld (j : ℕ) (hj : j < n) : V' j = V j := Function.update_of_ne hj.ne _ _
  have hn₁ : 1 < n := Nat.lt_of_lt_of_le (by decide : 1 < 2) hn
  have hnSet : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn₁.le,le_rfl⟩
  have hV' (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V' j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V' j (z,θ)) p := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hjn | hjn
    · rw [hOld j hjn]
      exact hV j hj
    · subst j
      rw [hBn]
      refine ⟨(hV n hnSet).1.add hB,fun z hz θ => ?_⟩
      change V n (z,θ+p)+inc (κ (z,θ+p)) = V n (z,θ)+inc (κ (z,θ))
      exact congrArg₂ (·+·) ((hV n hnSet).2 z hz θ) (congrArg inc ((hκAng z hz).1 θ))
  have hOff' (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∉ K) (θ : ℝ) :
      V' j ((t,X (t,y)),θ) = A j (t,X (t,y)) := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hjn | hjn
    · rw [hOld j hjn]
      exact hOsc j hj t ht y hy θ
    · subst j
      rw [hBn]
      change V n ((t,X (t,y)),θ)+inc (κ ((t,X (t,y)),θ)) = A n (t,X (t,y))
      rw [hκOff t ht y hy θ,map_zero,add_zero,hOsc n hnSet t ht y hy θ]
  have hZero' (z : SpaceTime) (hz : z ∈ S) : averageOf p (fun θ => V' n (z,θ)) = 0 := by
    have hSlice {f : SpaceTime × ℝ → SoundState} (hf : ContDiffOn ℝ ∞ f Ω) : Continuous (fun θ => f (z,θ)) :=
      continuousOn_univ.mp (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨hz,mem_univ θ⟩))
    have hκSlice : Continuous (fun θ => κ (z,θ)) :=
      continuousOn_univ.mp (hκ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨hz,mem_univ θ⟩))
    rw [hBn]
    unfold averageOf
    rw [intervalIntegral.integral_add ((hSlice (hV n hnSet).1).intervalIntegrable _ _)
      ((hSlice hB).intervalIntegrable _ _),smul_add]
    change averageOf p (fun θ => V n (z,θ)) + p⁻¹ • ∫ θ in 0..p, inc (κ (z,θ)) = 0
    rw [hZero z hz,inc.intervalIntegral_comp_comm (hκSlice.intervalIntegrable _ _),← map_smul]
    change 0+inc (averageOf p (fun θ => κ (z,θ))) = 0
    rw [(hκAng z hz).2,map_zero,add_zero]
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hKnown (w : SpaceTime × ℝ) : profileKnownForce n (m w.1) V' w = profileKnownForce n (m w.1) V w :=
    profileKnownForce_congr hOld _ _
  have hInner (v : SoundState) (w : SpaceTime × ℝ) (hw : w ∈ Ω) :
      inner ℝ (m w.1) (v+B w).fst = inner ℝ (m w.1) v.fst := by
    rw [Prod.fst_add,inner_add_right,show (B w).fst = κ w from rfl,hκOrth w hw,add_zero]
  have hMean' (z : SpaceTime) (hz : z ∈ O) :
      soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => profileKnownForce n (m z) V' (z,θ)+
        (inner ℝ (m z) (V' n (z,θ)).fst • (profileAngleDerivative (V' 1) (z,θ)).fst,0)) := by
    rw [hMean z hz]
    apply congrArg (fun f : ℝ → SoundState => -averageOf p f)
    funext θ
    rw [hKnown (z,θ),hOld 1 hn₁,hBn,hInner (V n (z,θ)) (z,θ) ⟨hOS hz,mem_univ θ⟩]
  obtain ⟨R,hR,hRead,hPer,hOff⟩ := exists_closedProfileSlabRemainder_with_oscillatoryLabelSupport
    hT hp hn hK Z M m X Y V' A hZ hM hm hX hY hXY hV' hA hOff' hZero' hMean'
  refine ⟨R,hR,?_,hPer,hOff⟩
  have hW (w : SpaceTime × ℝ) : M w.1+V' n w = W w+B w := by rw [hBn]; exact (add_assoc _ _ _).symm
  intro w hw
  refine (hRead hw).trans ?_
  change profileLinearized Z (fun a => M a.1+V' n a) w+profileKnownForce n (m w.1) V' w+
    (inner ℝ (m w.1) (M w.1+V' n w).fst • (profileAngleDerivative (V' 1) w).fst,0) = F w
  rw [show (fun a => M a.1+V' n a) = (fun a => W a+B a) from funext hW,
    hKnown w,hW w,hOld 1 hn₁,hInner (W w) w ⟨hOS hw.1,hw.2⟩]
  rfl

end ChaplyginBlowup.Acoustic
