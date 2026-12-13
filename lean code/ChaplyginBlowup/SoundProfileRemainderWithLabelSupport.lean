import ChaplyginBlowup.SoundProfileSlabRemainder
import ChaplyginBlowup.SoundProfileMeanZeroRemainder
import ChaplyginBlowup.SoundProfileRemainderOutsideOscillation

/-! The closed-slab oscillatory remainder has the original label support
even when the means are solved on the whole physical space. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open Angle

theorem profile_eq_zero_on_closed_off_labels_of_interior {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {X : SpaceTime → Space} {K : Set Space} {R : SpaceTime × ℝ → E}
    (hX : ContinuousOn X (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hR : ContinuousOn R ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (hOff : ∀ t ∈ Ioo 0 T, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) :
    ∀ t ∈ Icc 0 T, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0 := by
  intro t ht y hy θ
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  have hPath : ContinuousOn (fun s => X (s,y)) I := hX.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hSlice : ContinuousOn (fun s => R ((s,X (s,y)),θ)) I := hR.comp
    ((continuous_id.continuousOn.prodMk hPath).prodMk continuousOn_const)
    (fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩)
  apply EqOn.of_subset_closure (s := Ioo (0:ℝ) T) (t := I) _ hSlice
    continuousOn_const Ioo_subset_Icc_self _ ht
  · exact fun s hs => hOff s hs y hy θ
  · rw [closure_Ioo hT.ne]

set_option maxHeartbeats 3200000 in
theorem exists_closedProfileSlabRemainder_with_oscillatoryLabelSupport {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) {K : Set Space} (hK : IsClosed K)
    (Z M : SpaceTime → SoundState) (m X Y : SpaceTime → Space)
    (V : ℕ → SoundProfile) (A : ℕ → SpaceTime → SoundState) :
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (inner ℝ (m w.1) (V n w).fst • (profileAngleDerivative (V 1) w).fst,0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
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
    ∃ R : SoundProfile, ContDiffOn ℝ ∞ R Ω ∧ EqOn R F (O ×ˢ univ) ∧
      (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) := by
  intro I O S Ω W F₀ F hZ hM hm hX hY hXY hV hA hOsc hZero hMean
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hSubset : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  have hW : ContDiffOn ℝ ∞ W Ω :=
    (hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add
      (hV n (Finset.mem_Icc.mpr ⟨hn₁,le_rfl⟩)).1
  have hPeriodic (z : SpaceTime) (hz : z ∈ O) :
      Function.Periodic (fun θ => F (z,θ)) p ∧ averageOf p (fun θ => F (z,θ)) = 0 := by
    have h := profileMeanZeroRemainder_periodic hO hn hp (hZ.mono hOS) (hm.mono hOS)
      (V := V) (M := M) (hM.mono hOS) (fun j hj => (hV j hj).1.mono hSubset)
      (fun j hj z' hz' => (hV j hj).2 z' (hOS hz')) (fun z' hz' => hZero z' (hOS hz')) hMean z hz
    simpa only [F,W,add_assoc] using h
  obtain ⟨R,hR,hRead,hClosed⟩ := exists_closedProfileSlabRemainder hT hp.le hn₁
    (V := V) (W := W) (U := W) hZ hm (fun j hj => (hV j hj).1) hW hW hPeriodic
  refine ⟨R,hR,hRead,hClosed,profile_eq_zero_on_closed_off_labels_of_interior hT hX hR.continuousOn ?_⟩
  let J := O ∩ Y ⁻¹' Kᶜ
  have hJ : IsOpen J := (hY.mono hOS).isOpen_inter_preimage hO hK.isOpen_compl
  have hVeq (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      EqOn (V j) (A j ∘ Prod.fst) (J ×ˢ (univ : Set ℝ)) := by
    rintro ⟨⟨t,x⟩,θ⟩ ⟨⟨ht,hy⟩,_⟩
    have ht' : t ∈ I := (hOS ht).1
    have hr := hOsc j hj t ht' (Y (t,x)) hy θ
    rw [(hXY t ht' x).2] at hr
    exact hr
  intro t ht y hy θ
  let z : SpaceTime := (t,X (t,y))
  have hz : z ∈ O := ⟨ht,mem_univ _⟩
  have hzJ : z ∈ J := ⟨hz,by change Y (t,X (t,y)) ∉ K; rwa [(hXY t (hOS hz).1 y).1]⟩
  have hd : DifferentiableAt ℝ M z := ((hM.mono hOS).differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hAd (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : DifferentiableAt ℝ (A j) z :=
    (((hA j hj).mono hOS).differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hOff := profileRemainder_zero_on_angleIndependent_exterior hJ hzJ hp hn₁ Z (m z) V M A hd hAd hVeq
    (hPeriodic z hz).2
  exact (hRead (show (z,θ) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)).trans (hOff θ)

end ChaplyginBlowup.Acoustic
