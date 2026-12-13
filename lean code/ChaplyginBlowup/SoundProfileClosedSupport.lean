import ChaplyginBlowup.SoundProfileSlabRemainder

/-! The actual profile coefficient is local in space. If the current
profiles have a common closed spatial support, their mean source and
closed-slab remainder have the same support. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 14200000 in
theorem profileRemainder_eq_zero_on_open {O : Set SpaceTime} (hO : IsOpen O) {n : ℕ}
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {W U : SoundProfile}
    (hV : ∀ j ∈ Finset.Icc 1 n, ∀ z ∈ O, ∀ θ, V j (z,θ) = 0)
    (hW : ∀ z ∈ O, ∀ θ, W (z,θ) = 0 ∧ U (z,θ) = 0)
    {z : SpaceTime} (hz : z ∈ O) (θ : ℝ) :
    let w : SpaceTime × ℝ := (z,θ)
    profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0) = 0 := by
  intro w
  have hN : O ×ˢ (univ : Set ℝ) ∈ 𝓝 w :=
    (hO.prod isOpen_univ).mem_nhds ⟨hz,mem_univ θ⟩
  have hW₀ : W =ᶠ[𝓝 w] (0 : SoundProfile) := by
    filter_upwards [hN] with y hy
    exact (hW y.1 hy.1 y.2).1
  have hWDer : fderiv ℝ W w = 0 := hW₀.fderiv_eq.trans (by rw [fderiv_zero] <;> rfl)
  have hS0 : soundSpaceOperator (0:SoundState) = 0 := map_zero soundSpaceOperator
  have hLin : profileLinearized Z W w = 0 := by
    rw [profileLinearized,profileSlowJet,hWDer,zero_comp,show W w = 0 from (hW z hz θ).1,hS0]
    simp only [soundJetResidual,zero_apply,LinearMap.zero_apply,map_zero,add_zero]
  have hZero (a b : ℕ) (ha : 1 ≤ a) (ij : ℕ × ℕ) (h : ij ∈ profileLevelPairs a (n-1) b) :
      V ij.1 w = 0 := by
    have hi := (mem_product.mp (mem_filter.mp h).1).1
    exact hV ij.1 (Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)⟩) z hz θ
  have hKnown : profileKnownForce n (m w.1) V w = 0 := by
    unfold profileKnownForce
    have hSlow : (∑ ij ∈ profileLevelPairs 1 (n-1) n,
        soundSpaceOperator (V ij.1 w) (profileSlowJet (V ij.2) w)) = 0 :=
      sum_eq_zero (fun ij hij => by rw [hZero 1 n le_rfl ij hij,hS0,LinearMap.zero_apply])
    have hFast : (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
        profileFastProduct (m w.1) (V ij.1 w) (profileAngleDerivative (V ij.2) w)) = 0 := by
      refine sum_eq_zero fun ij hij => ?_
      rw [hZero 2 (n+1) (by decide) ij hij]
      simp only [profileFastProduct,Prod.fst_zero,Prod.snd_zero,inner_zero_right,zero_smul,sub_zero]
    rw [hSlow,hFast,add_zero]
  rw [hLin,hKnown,show U w = 0 from (hW z hz θ).2]
  simp only [add_zero,zero_add,Prod.fst_zero,inner_zero_right,zero_smul,Prod.mk_eq_zero,and_self]

private theorem profileOpenRemainder_zero_outside {T : ℝ} {n : ℕ} {K : Set Space} (hK : IsClosed K)
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {W U : SoundProfile}
    (hV : ∀ j ∈ Finset.Icc 1 n, ∀ t ∈ Ioo 0 T, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0)
    (hW : ∀ t ∈ Ioo 0 T, ∀ x ∉ K, ∀ θ, W ((t,x),θ) = 0 ∧ U ((t,x),θ) = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Space} (hx : x ∉ K) (θ : ℝ) :
    let w : SpaceTime × ℝ := ((t,x),θ)
    profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0) = 0 := by
  let O := Ioo (0:ℝ) T ×ˢ Kᶜ
  have hO : IsOpen O := isOpen_Ioo.prod hK.isOpen_compl
  exact profileRemainder_eq_zero_on_open (Z := Z) (m := m) hO
    (fun j hj z hz θ => hV j hj z.1 hz.1 z.2 hz.2 θ)
    (fun z hz θ => hW z.1 hz.1 z.2 hz.2 θ) (show (t,x) ∈ O from ⟨ht,hx⟩) θ

theorem closedProfile_eq_zero_outside_of_open {T : ℝ} (hT : 0 < T) {K : Set Space} {R : SoundProfile}
    (hR : ContinuousOn R ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (hOff : ∀ t ∈ Ioo 0 T, ∀ x ∉ K, ∀ θ, R ((t,x),θ) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∉ K, ∀ θ, R ((t,x),θ) = 0 := by
  intro t ht x hx θ
  have hSlice : ContinuousOn (fun s : ℝ => R ((s,x),θ)) (Icc 0 T) := hR.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
    (fun s hs => ⟨⟨hs,mem_univ x⟩,mem_univ θ⟩)
  exact EqOn.of_subset_closure (s := Ioo 0 T) (t := Icc 0 T) (fun s hs => hOff s hs x hx θ)
    hSlice continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht

set_option maxHeartbeats 13700000 in
theorem exists_closedProfileSlabRemainder_with_commonSupport {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {W U : SoundProfile} {K : Set Space} (hK : IsClosed K) :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let F (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    ContDiffOn ℝ ∞ W (S ×ˢ univ) → ContDiffOn ℝ ∞ U (S ×ˢ univ) →
    (∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p ∧ averageOf p (fun θ => F (z,θ)) = 0) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ Icc 0 T, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ Icc 0 T, ∀ x ∉ K, ∀ θ, W ((t,x),θ) = 0 ∧ U ((t,x),θ) = 0) →
    ∃ R : SoundProfile, ContDiffOn ℝ ∞ R (S ×ˢ univ) ∧ EqOn R F (O ×ˢ univ) ∧
      (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ K, ∀ θ, R ((t,x),θ) = 0 := by
  intro O S F hZ hm hV hW hU hP hVS hWS
  obtain ⟨R,hR,hEq,hPer⟩ := exists_closedProfileSlabRemainder hT hp hn hZ hm hV hW hU hP
  refine ⟨R,hR,hEq,hPer,closedProfile_eq_zero_outside_of_open hT hR.continuousOn ?_⟩
  intro t ht x hx θ
  rw [hEq (show ((t,x),θ) ∈ O ×ˢ (univ : Set ℝ) from ⟨⟨ht,mem_univ x⟩,mem_univ θ⟩)]
  exact profileOpenRemainder_zero_outside hK (fun j hj s hs => hVS j hj s (Ioo_subset_Icc_self hs))
    (fun s hs => hWS s (Ioo_subset_Icc_self hs)) ht hx θ

set_option maxHeartbeats 11800000 in
theorem exists_closedProfileMeanSource_with_commonSupport {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {K : Set Space} (hK : IsClosed K) :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ Icc 0 T, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    ∃ F : SpaceTime → SoundState, ContDiffOn ℝ ∞ F S ∧
      EqOn F (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
        (⟪m z,(V n (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0 := by
  intro O S hm hV hVS
  obtain ⟨F,hF,hEq⟩ := exists_closedProfileMeanSource hT hp hn hm hV
  refine ⟨F,hF,hEq,?_⟩
  intro t ht x hx
  have hSlice : ContinuousOn (fun s => F (s,x)) (Icc 0 T) := hF.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ x⟩)
  refine EqOn.of_subset_closure (s := Ioo 0 T) (t := Icc 0 T) ?_ hSlice continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht
  intro s hs
  have hz : (s,x) ∈ O := ⟨hs,mem_univ x⟩
  have hU := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  change F (s,x) = 0
  rw [hEq hz]
  have hZero (θ : ℝ) : profileKnownForce n (m (s,x)) V ((s,x),θ)+
      (⟪m (s,x),(V n ((s,x),θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) ((s,x),θ)).fst,0) = 0 := by
    have h := profileOpenRemainder_zero_outside (Z := (0:SpaceTime → SoundState)) (W := (0:SoundProfile))
      (U := V n) (m := m) hK (fun j hj t ht => hVS j hj t (Ioo_subset_Icc_self ht))
      (fun t ht y hy θ => ⟨rfl,hVS n hU t (Ioo_subset_Icc_self ht) y hy θ⟩) hs hx θ
    have hS0 : soundSpaceOperator (0:SoundState) = 0 := map_zero soundSpaceOperator
    simpa only [profileLinearized,profileSlowJet,Pi.zero_apply,fderiv_zero,zero_comp,soundJetResidual,
      zero_apply,hS0,LinearMap.zero_apply,add_zero,zero_add] using h
  simp only [hZero,averageOf,intervalIntegral.integral_zero,smul_zero,neg_zero]

end ChaplyginBlowup.Acoustic
