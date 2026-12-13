import ChaplyginBlowup.SoundProfileForceRegularity
import ChaplyginBlowup.ClosedParameterIntegral

/-!
The mean is computed before solving the oscillatory remainder, as in
the periodic Euler development, TorusEuler/HierarchyConcreteMean.lean,
revision fd3a1588967810b9abe42a1dcf46ee662d6434e2. Derivatives at the
two time faces are the derivatives within the same closed slab.
-/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

private def profileJetWithin (S : Set SpaceTime) (V : SoundProfile) (w : SpaceTime × ℝ) :=
  fderivWithin ℝ V (S ×ˢ (univ : Set ℝ)) w

private def profileSlowWithin (S : Set SpaceTime) (V : SoundProfile) (w : SpaceTime × ℝ) :=
  (profileJetWithin S V w).comp (inl ℝ SpaceTime ℝ)

private def profileAngleWithin (S : Set SpaceTime) (V : SoundProfile) (w : SpaceTime × ℝ) :=
  profileJetWithin S V w (0,1)

private def profileKnownWithin (S : Set SpaceTime) (n : ℕ) (m : Space)
    (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  (∑ ij ∈ profileLevelPairs 1 (n-1) n, soundSpaceOperator (V ij.1 w) (profileSlowWithin S (V ij.2) w))+
    ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
      profileFastProduct m (V ij.1 w) (profileAngleWithin S (V ij.2) w)

private def profileSlabRemainder (S : Set SpaceTime) (n : ℕ) (Z : SpaceTime → SoundState)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (W U : SoundProfile) (w : SpaceTime × ℝ) :
    SoundState :=
  (soundJetResidual (Z w.1) (profileSlowWithin S W w)+
    soundSpaceOperator (W w) (fderivWithin ℝ Z S w.1))+
    profileKnownWithin S n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleWithin S (V 1) w).fst,0)

set_option maxHeartbeats 12500000 in
private theorem profileSlabRemainder_contDiffOn {S : Set SpaceTime} (hU : UniqueDiffOn ℝ S)
    {n : ℕ} (hn : 1 ≤ n) {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {W U : SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z S) (hm : ContDiffOn ℝ ∞ m S)
    (hV : ∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ))
    (hW : ContDiffOn ℝ ∞ W (S ×ˢ univ)) (hU₁ : ContDiffOn ℝ ∞ U (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (profileSlabRemainder S n Z m V W U) (S ×ˢ univ) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  have hfst : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ h => h.1
  have hM := hm.comp contDiff_fst.contDiffOn hfst
  have hJ {W : SoundProfile} (hW : ContDiffOn ℝ ∞ W Ω) :
      ContDiffOn ℝ ∞ (profileJetWithin S W) Ω :=
    hW.fderivWithin (hU.prod uniqueDiffOn_univ) (m := ∞) (by simp)
  have hSlow {W : SoundProfile} (hW : ContDiffOn ℝ ∞ W Ω) :
      ContDiffOn ℝ ∞ (profileSlowWithin S W) Ω := (hJ hW).clm_comp contDiffOn_const
  have hAngle {W : SoundProfile} (hW : ContDiffOn ℝ ∞ W Ω) :
      ContDiffOn ℝ ∞ (profileAngleWithin S W) Ω := (hJ hW).clm_apply contDiffOn_const
  have hPair {a b : ℕ} (ha : 1 ≤ a) {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs a (n-1) b) :
      ij.1 ∈ Finset.Icc 1 n ∧ ij.2 ∈ Finset.Icc 1 n := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hi).1
    exact ⟨Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans (Nat.sub_le _ _)⟩⟩
  have hKnown : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => profileKnownWithin S n (m w.1) V w) Ω := by
    unfold profileKnownWithin
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro ij hij
      exact soundSpace_contDiffOn (hV ij.1 (hPair le_rfl hij).1) (hSlow (hV ij.2 (hPair le_rfl hij).2))
    · apply ContDiffOn.sum
      intro ij hij
      have hP := hV ij.1 (hPair (by decide) hij).1
      have hA := hAngle (hV ij.2 (hPair (by decide) hij).2)
      have hEx : ContDiffOn ℝ ∞ (fun w => soundExchange (m w.1) (profileAngleWithin S (V ij.2) w)) Ω :=
        (hA.snd.smul hM).prodMk (hM.inner ℝ hA.fst)
      unfold profileFastProduct
      exact ((hM.inner ℝ hP.fst).smul hA).sub (hP.snd.smul hEx)
  have hZc := hZ.comp contDiff_fst.contDiffOn hfst
  have hZJ := (hZ.fderivWithin hU (m := ∞) (by simp)).comp contDiff_fst.contDiffOn hfst
  have hLin : ContDiffOn ℝ ∞ (fun w => soundJetResidual (Z w.1) (profileSlowWithin S W w)+
      soundSpaceOperator (W w) (fderivWithin ℝ Z S w.1)) Ω := by
    unfold soundJetResidual
    exact (((hSlow hW).clm_apply contDiffOn_const).add
      (soundSpace_contDiffOn hZc (hSlow hW))).add (soundSpace_contDiffOn hW hZJ)
  exact (hLin.add hKnown).add
    (((hM.inner ℝ hU₁.fst).smul (hAngle (hV 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))).fst).prodMk contDiffOn_const)

private theorem profileSlabRemainder_eq {S : Set SpaceTime} {n : ℕ}
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {W U : SoundProfile} {w : SpaceTime × ℝ} (hw : S ∈ 𝓝 w.1) :
    profileSlabRemainder S n Z m V W U w =
      (profileLinearized Z W w+profileKnownForce n (m w.1) V w)+
        (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0) := by
  have hΩ : S ×ˢ (univ : Set ℝ) ∈ 𝓝 w :=
    prod_mem_nhds hw Filter.univ_mem
  simp only [profileSlabRemainder,profileLinearized,profileKnownWithin,profileKnownForce,
    profileSlowWithin,profileAngleWithin,profileJetWithin,profileSlowJet,profileAngleDerivative,
    fderivWithin_of_mem_nhds hΩ,fderivWithin_of_mem_nhds hw]

theorem closedProfileSlab_periodic_and_mean {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {R : SoundProfile} :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContinuousOn R (S ×ˢ (univ : Set ℝ)) →
    (∀ z ∈ O, Function.Periodic (fun θ => R (z,θ)) p ∧
      averageOf p (fun θ => R (z,θ)) = 0) →
    ∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0 := by
  intro O S hR h
  have hS : S = closure O := by
    simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ]
  have hOS : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSlice (θ : ℝ) : ContinuousOn (fun z : SpaceTime => R (z,θ)) S :=
    hR.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have hAvg : ContinuousOn (fun z => averageOf p (fun θ => R (z,θ))) S := by
    change ContinuousOn (p⁻¹ • (fun z : SpaceTime => ∫ θ in 0..p, R (z,θ))) S
    exact (intervalIntegral_continuousOn_product (isClosed_Icc.prod isClosed_univ) hp hR).const_smul p⁻¹
  intro z hz
  refine ⟨fun θ => ?_,?_⟩
  · exact Set.EqOn.of_subset_closure (s := O) (t := S)
      (fun z hz => (h z hz).1 θ) (hSlice (θ+p)) (hSlice θ) hOS hS.subset hz
  · exact Set.EqOn.of_subset_closure (s := O) (t := S)
      (fun z hz => (h z hz).2) hAvg continuousOn_const hOS hS.subset hz

set_option maxHeartbeats 9700000 in
theorem exists_closedProfileMeanSource {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) {m : SpaceTime → Space} {V : ℕ → SoundProfile} :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    ∃ F : SpaceTime → SoundState, ContDiffOn ℝ ∞ F S ∧
      EqOn F (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
        (⟪m z,(V n (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O := by
  intro O S hm hV
  let R := profileSlabRemainder S n (0 : SpaceTime → SoundState) m V 0 (V n)
  let F (z : SpaceTime) := -averageOf p (fun θ => R (z,θ))
  have hUni : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hR : ContDiffOn ℝ ∞ R (S ×ˢ univ) :=
    profileSlabRemainder_contDiffOn hUni hn contDiffOn_const hm hV contDiffOn_const
      (hV n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩))
  have hF : ContDiffOn ℝ ∞ F S :=
    ((intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) hUni hp hR).const_smul p⁻¹).neg
  refine ⟨F,hF,?_⟩
  intro z hz
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSlice : (fun θ => R (z,θ)) = fun θ => profileKnownForce n (m z) V (z,θ)+
        ((⟪m z,(V n (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0) : SoundState) := by
    funext θ
    change profileSlabRemainder S n 0 m V 0 (V n) (z,θ) = _
    rw [profileSlabRemainder_eq (Filter.mem_of_superset (hO.mem_nhds hz) hOS)]
    simp only [profileLinearized,profileSlowJet,Pi.zero_apply,fderiv_zero,
      zero_comp,soundJetResidual,zero_apply,map_zero,add_zero,zero_add]
  change -averageOf p (fun θ => R (z,θ)) = _
  rw [hSlice]

set_option maxHeartbeats 12000000 in
theorem exists_closedProfileSlabRemainder {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {W U : SoundProfile} :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let F (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    ContDiffOn ℝ ∞ W (S ×ˢ univ) → ContDiffOn ℝ ∞ U (S ×ˢ univ) →
    (∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p ∧
      averageOf p (fun θ => F (z,θ)) = 0) →
    ∃ R : SoundProfile, ContDiffOn ℝ ∞ R (S ×ˢ univ) ∧ EqOn R F (O ×ˢ univ) ∧
      ∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0 := by
  intro O S F hZ hm hV hW hU hData
  let R := profileSlabRemainder S n Z m V W U
  have hUni : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hR := profileSlabRemainder_contDiffOn hUni hn hZ hm hV hW hU
  have hOS : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hEq : EqOn R F (O ×ˢ univ) := fun w hw =>
    profileSlabRemainder_eq (Filter.mem_of_superset (hO.mem_nhds hw.1) hOS)
  refine ⟨R,hR,hEq,closedProfileSlab_periodic_and_mean hT hp hR.continuousOn ?_⟩
  intro z hz
  have hz' : (fun θ => R (z,θ)) = fun θ => F (z,θ) :=
    funext fun θ => hEq (show (z,θ) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)
  rw [hz']
  exact hData z hz

theorem longitudinalPrimitive_contDiffOn {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {c : SpaceTime → ℝ} {m : SpaceTime → Space} {R : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, c z ≠ 0) → (∀ z ∈ S, m z ≠ 0) →
    ContDiffOn ℝ ∞ R (S ×ˢ univ) →
    ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ =>
      -phaseAcousticInverse (c w.1) (m w.1)
        (normalizedPrimitive p (fun θ => R (w.1,θ)) w.2)) (S ×ˢ univ) := by
  intro S hc hm hc₀ hm₀ hR
  let Ω := S ×ˢ (univ : Set ℝ)
  have hU := normalizedPrimitive_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
    ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hp hR
  have hC : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => c w.1) Ω :=
    hc.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hM : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => m w.1) Ω :=
    hm.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hD := hC.mul ((contDiff_norm_sq ℝ).comp_contDiffOn hM)
  have hDen (w : SpaceTime × ℝ) (hw : w ∈ Ω) : c w.1*‖m w.1‖^2 ≠ 0 :=
    mul_ne_zero (hc₀ _ hw.1) (pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ _ hw.1)))
  exact (((hU.snd.neg.div hD hDen).smul hM).prodMk
    ((hM.inner ℝ hU.fst).neg.div hD hDen)).neg


/-- The full integrand in the mean equation, read with the original
closed-slab derivatives at the two time faces. -/
def meanProfileIntegrandWithin (S : Set SpaceTime) (n : ℕ) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  let D (i : ℕ) := fderivWithin ℝ (V i) (S ×ˢ (univ : Set ℝ)) w
  (∑ ij ∈ profileLevelPairs 1 (n-1) n,
    soundSpaceOperator (V ij.1 w) ((D ij.2).comp (inl ℝ SpaceTime ℝ)))+
  (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
    profileFastProduct (m w.1) (V ij.1 w) (D ij.2 (0,1)))+
    (⟪m w.1,(V n w).fst⟫_ℝ • (D 1 (0,1)).fst,0)

theorem meanProfileIntegrandWithin_contDiffOn {S : Set SpaceTime} (hU : UniqueDiffOn ℝ S)
    {n : ℕ} (hn : 1 ≤ n) {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hm : ContDiffOn ℝ ∞ m S) (reg : ∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (meanProfileIntegrandWithin S n m V) (S ×ˢ univ) := by
  apply (profileSlabRemainder_contDiffOn (Z := (0:SpaceTime → SoundState)) (W := (0:SoundProfile))
    hU hn contDiffOn_const hm reg contDiffOn_const (reg n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩))).congr
  intro w _
  simp only [profileSlabRemainder,profileSlowWithin,profileJetWithin,Pi.zero_apply,fderivWithin_zero,
    zero_comp,soundJetResidual,zero_apply,map_zero,add_zero,zero_add]
  rfl

theorem meanProfileIntegrandWithin_eq_open {S : Set SpaceTime} {n : ℕ} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {w : SpaceTime × ℝ} (hw : S ∈ 𝓝 w.1) :
    meanProfileIntegrandWithin S n m V w = profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0) := by
  have hΩ : S ×ˢ (univ : Set ℝ) ∈ 𝓝 w := prod_mem_nhds hw Filter.univ_mem
  simp only [meanProfileIntegrandWithin,profileKnownForce,profileAngleDerivative,profileSlowJet,
    fderivWithin_of_mem_nhds hΩ]

/-- Identification for the force already chosen by the variational
construction, valid also at its two time endpoints. -/
theorem closedMeanSource_eq_integrand_average {p T : ℝ} (hp : 0 ≤ p) (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {m : SpaceTime → Space} {V : ℕ → SoundProfile} {F : SpaceTime → SoundState} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContinuousOn F S → ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    EqOn F (fun z => -averageOf p (fun β => profileKnownForce n (m z) V (z,β)+
      (⟪m z,(V n (z,β)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,β)).fst,0))) O →
    EqOn F (fun z => -averageOf p (fun β => meanProfileIntegrandWithin S n m V (z,β))) S := by
  intro S O hF hm reg eq
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have dense : S ⊆ closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have hG := meanProfileIntegrandWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hn hm reg
  have cont := ((intervalIntegral_continuousOn_product (isClosed_Icc.prod isClosed_univ) hp hG.continuousOn).const_smul p⁻¹).neg
  apply Set.EqOn.of_subset_closure (s := O) (t := S) _ hF cont os dense
  intro z hz
  have ht : S ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) os
  rw [eq hz]
  apply congrArg (fun q : ℝ → SoundState => -averageOf p q)
  funext β
  exact (meanProfileIntegrandWithin_eq_open (w := (z,β)) ht).symm

end ChaplyginBlowup.Acoustic
