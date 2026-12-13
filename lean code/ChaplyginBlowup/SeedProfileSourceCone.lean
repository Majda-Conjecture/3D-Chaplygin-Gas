import ChaplyginBlowup.SoundProfileClosedSupport

/-! The actual angular mean source and the pre-projection transverse
remainder vanish outside the same moving cone as their input profiles. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

private theorem zero_outside_cone_closed_time {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    {T R c r : ℝ} (hT : 0 < T) {u : ℝ → E} (hu : ContinuousOn u (Icc 0 T))
    (hOpen : ∀ t ∈ Ioo 0 T, R+c*t < r → u t = 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hx : R+c*t < r) : u t = 0 := by
  let A := {s : ℝ | R+c*s < r}
  have hA : IsOpen A := isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
  let J := Ioo 0 T ∩ A
  let K := Icc 0 T ∩ A
  have hJK : J ⊆ K := fun _ hs => ⟨Ioo_subset_Icc_self hs.1,hs.2⟩
  have hCl : K ⊆ closure J := by
    intro s hs
    have h₀ : s ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact hs.1
    refine mem_closure_iff_nhds.mpr fun N hN => ?_
    obtain ⟨y,⟨hy,hyA⟩,hyI⟩ := mem_closure_iff_nhds.mp h₀ (N ∩ A) (inter_mem hN (hA.mem_nhds hs.2))
    exact ⟨y,hy,hyI,hyA⟩
  exact EqOn.of_subset_closure (s := J) (t := K) (fun s hs => hOpen s hs.1 hs.2)
    (hu.mono inter_subset_left) continuousOn_const hJK hCl (show t ∈ K from ⟨ht,hx⟩)

set_option maxHeartbeats 6000000 in
theorem closedProfileRemainder_zero_outside_cone {T R c : ℝ} (hT : 0 < T) {n : ℕ}
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {W U Q : SoundProfile} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContinuousOn Q (S ×ˢ univ) →
    EqOn Q (fun w => profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)) (O ×ˢ univ) →
    (∀ j ∈ Finset.Icc 1 n, ∀ s ∈ I, ∀ x, R+c*s < ‖x‖ → ∀ θ, V j ((s,x),θ) = 0) →
    (∀ s ∈ I, ∀ x, R+c*s < ‖x‖ → ∀ θ, W ((s,x),θ) = 0 ∧ U ((s,x),θ) = 0) →
    ∀ t ∈ I, ∀ x, R+c*t < ‖x‖ → ∀ θ, Q ((t,x),θ) = 0 := by
  intro I S O hQ hEq hV hWU t ht x hx θ
  let G := O ∩ {z : SpaceTime | R+c*z.1 < ‖z.2‖}
  have hG : IsOpen G := (isOpen_Ioo.prod isOpen_univ).inter
    (isOpen_lt (continuous_const.add (continuous_const.mul continuous_fst)) continuous_snd.norm)
  have hQt : ContinuousOn (fun s => Q ((s,x),θ)) I := hQ.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
    (fun s hs => ⟨⟨hs,mem_univ x⟩,mem_univ θ⟩)
  apply zero_outside_cone_closed_time hT hQt _ ht hx
  intro s hs hx'
  change Q ((s,x),θ) = 0
  rw [hEq (show ((s,x),θ) ∈ O ×ˢ univ from ⟨⟨hs,mem_univ x⟩,mem_univ θ⟩)]
  exact profileRemainder_eq_zero_on_open (Z := Z) (m := m) hG
    (fun j hj z hz => hV j hj z.1 (Ioo_subset_Icc_self hz.1.1) z.2 hz.2)
    (fun z hz => hWU z.1 (Ioo_subset_Icc_self hz.1.1) z.2 hz.2)
    (show (s,x) ∈ G from ⟨⟨hs,mem_univ x⟩,hx'⟩) θ

set_option maxHeartbeats 6500000 in
theorem closedProfileMeanSource_zero_outside_cone {T R c p : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 1 ≤ n) {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {F : SpaceTime → SoundState} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContinuousOn F S →
    EqOn F (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
      (⟪m z,(V n (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ j ∈ Finset.Icc 1 n, ∀ s ∈ I, ∀ x, R+c*s < ‖x‖ → ∀ θ, V j ((s,x),θ) = 0) →
    ∀ t ∈ I, ∀ x, R+c*t < ‖x‖ → F (t,x) = 0 := by
  intro I S O hF hEq hV t ht x hx
  let G := O ∩ {z : SpaceTime | R+c*z.1 < ‖z.2‖}
  have hG : IsOpen G := (isOpen_Ioo.prod isOpen_univ).inter
    (isOpen_lt (continuous_const.add (continuous_const.mul continuous_fst)) continuous_snd.norm)
  have hFt : ContinuousOn (fun s => F (s,x)) I := hF.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ x⟩)
  apply zero_outside_cone_closed_time hT hFt _ ht hx
  intro s hs hx'
  have hz : (s,x) ∈ O := ⟨hs,mem_univ x⟩
  change F (s,x) = 0
  rw [hEq hz]
  have hZero (θ : ℝ) : profileKnownForce n (m (s,x)) V ((s,x),θ)+
      (⟪m (s,x),(V n ((s,x),θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) ((s,x),θ)).fst,0) = 0 := by
    have h := profileRemainder_eq_zero_on_open (Z := (0:SpaceTime → SoundState))
      (W := (0:SoundProfile)) (U := V n) (m := m) hG
      (fun j hj z hz => hV j hj z.1 (Ioo_subset_Icc_self hz.1.1) z.2 hz.2)
      (fun z hz θ => ⟨rfl,hV n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩) z.1 (Ioo_subset_Icc_self hz.1.1) z.2 hz.2 θ⟩)
      (show (s,x) ∈ G from ⟨hz,hx'⟩) θ
    have hS₀ : soundSpaceOperator (0:SoundState) = 0 := map_zero soundSpaceOperator
    simpa only [profileLinearized,profileSlowJet,Pi.zero_apply,fderiv_zero,zero_comp,
      soundJetResidual,zero_apply,hS₀,LinearMap.zero_apply,add_zero,zero_add] using h
  simp only [hZero,averageOf,intervalIntegral.integral_zero,smul_zero,neg_zero]

end ChaplyginBlowup.Acoustic
