import ChaplyginBlowup.SoundProfileForceRegularity
import ChaplyginBlowup.SoundProfileResidualJets

/-! A finite residual coefficient formed with the derivatives within
the closed slab. It agrees with the original coefficient throughout
the open time interval. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

def soundProfileCoefficientWithin (S : Set SpaceTime) (N k : ℕ)
    (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) :
    SoundState :=
  let D (j : ℕ) := fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) w
  let X (j : ℕ) := (D j).comp (inl ℝ SpaceTime ℝ)
  let Y (j : ℕ) := (fderivWithin ℝ φ S w.1).smulRight (D j (0,1))
  profileResidualCoefficient N k
    (fun j => soundJetResidual (Z w.1) (X j)+soundSpaceOperator (V j w) (fderivWithin ℝ Z S w.1))
    (fun j => Y j (1,0)+soundSpaceOperator (Z w.1) (Y j))
    (fun ij => soundSpaceOperator (V ij.1 w) (X ij.2))
    (fun ij => soundSpaceOperator (V ij.1 w) (Y ij.2))

theorem soundProfileCoefficientWithin_eqOn_open {S O : Set SpaceTime} (hO : IsOpen O)
    (hOS : O ⊆ S) (N k : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) :
    EqOn (soundProfileCoefficientWithin S N k Z φ V) (soundProfileCoefficient N k Z φ V)
      (O ×ˢ (univ : Set ℝ)) := by
  intro w hw
  have h₁ : S ∈ 𝓝 w.1 := Filter.mem_of_superset (hO.mem_nhds hw.1) hOS
  have h₂ : S ×ˢ (univ : Set ℝ) ∈ 𝓝 w := prod_mem_nhds h₁ Filter.univ_mem
  simp only [soundProfileCoefficientWithin,soundProfileCoefficient,profileLinearized,
    profileSlowJet,profileFastJet,fderivWithin_of_mem_nhds h₁,fderivWithin_of_mem_nhds h₂]

set_option maxHeartbeats 9300000 in
theorem soundProfileCoefficientWithin_contDiffOn {S : Set SpaceTime}
    (hS : UniqueDiffOn ℝ S) (N k : ℕ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (S ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (soundProfileCoefficientWithin S N k Z φ V) (S ×ˢ (univ : Set ℝ)) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  have hfst : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ hw => hw.1
  have hBase := hZ.comp contDiff_fst.contDiffOn hfst
  have hBaseJet := (hZ.fderivWithin hS (m := ∞) (by simp)).comp contDiff_fst.contDiffOn hfst
  have hPhase := (hφ.fderivWithin hS (m := ∞) (by simp)).comp contDiff_fst.contDiffOn hfst
  let D (j : ℕ) := fderivWithin ℝ (V j) Ω
  let X (j : ℕ) (w : SpaceTime × ℝ) := (D j w).comp (inl ℝ SpaceTime ℝ)
  let Y (j : ℕ) (w : SpaceTime × ℝ) := (fderivWithin ℝ φ S w.1).smulRight (D j w (0,1))
  have hD (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (D j) Ω :=
    (hV j hj).fderivWithin (hS.prod uniqueDiffOn_univ) (m := ∞) (by simp)
  have hX (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (X j) Ω :=
    (hD j hj).clm_comp contDiffOn_const
  have hY (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (Y j) Ω :=
    hPhase.smulRight ((hD j hj).clm_apply contDiffOn_const)
  have hPairs {n : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N n) :
      ij.1 ∈ Finset.Icc 1 N ∧ ij.2 ∈ Finset.Icc 1 N := mem_product.mp (mem_filter.mp hi).1
  have hSlow (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ContDiffOn ℝ ∞ (fun w => soundJetResidual (Z w.1) (X j w)+
        soundSpaceOperator (V j w) (fderivWithin ℝ Z S w.1)) Ω := by
    unfold soundJetResidual
    exact (((hX j hj).clm_apply contDiffOn_const).add (soundSpace_contDiffOn hBase (hX j hj))).add
      (soundSpace_contDiffOn (hV j hj) hBaseJet)
  have hFast (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ContDiffOn ℝ ∞ (fun w => Y j w (1,0)+soundSpaceOperator (Z w.1) (Y j w)) Ω :=
    ((hY j hj).clm_apply contDiffOn_const).add (soundSpace_contDiffOn hBase (hY j hj))
  unfold soundProfileCoefficientWithin profileResidualCoefficient
  exact (((ContDiffOn.sum (fun j hj => hSlow j (mem_filter.mp hj).1)).add
    (ContDiffOn.sum (fun j hj => hFast j (mem_filter.mp hj).1))).add
    (ContDiffOn.sum (fun ij hi => soundSpace_contDiffOn (hV ij.1 (hPairs hi).1) (hX ij.2 (hPairs hi).2)))).add
    (ContDiffOn.sum (fun ij hi => soundSpace_contDiffOn (hV ij.1 (hPairs hi).1) (hY ij.2 (hPairs hi).2)))

set_option maxHeartbeats 12000000 in
theorem soundProfileCoefficientWithin_eq_zero_outside {I : Set ℝ} {K : Set Space}
    (hK : IsClosed K) (N k : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile)
    (hOff : ∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0)
    {t : ℝ} (ht : t ∈ I) {x : Space} (hx : x ∉ K) (θ : ℝ) :
    soundProfileCoefficientWithin (I ×ˢ (univ : Set Space)) N k Z φ V ((t,x),θ) = 0 := by
  let S := I ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let w : SpaceTime × ℝ := ((t,x),θ)
  have hw : w ∈ Ω := ⟨⟨ht,mem_univ x⟩,mem_univ θ⟩
  let q (w : SpaceTime × ℝ) := w.1.2
  have hqc : Continuous q := continuous_snd.comp continuous_fst
  have hNear : ∀ᶠ v in 𝓝[Ω] w, q v ∉ K := mem_nhdsWithin_of_mem_nhds
    ((hqc.continuousAt (x := w)).preimage_mem_nhds (hK.isOpen_compl.mem_nhds (show q w ∉ K from hx)))
  have hV (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : V j w = 0 := hOff j hj t ht x hx θ
  have hD (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : fderivWithin ℝ (V j) Ω w = 0 := by
    have he : V j =ᶠ[𝓝[Ω] w] (0 : SoundProfile) := by
      filter_upwards [self_mem_nhdsWithin,hNear] with v hv hq
      exact hOff j hj v.1.1 hv.1.1 v.1.2 hq v.2
    rw [he.fderivWithin_eq_of_mem hw,fderivWithin_zero] <;> rfl
  have hZero : soundSpaceOperator (0 : SoundState) = 0 := map_zero soundSpaceOperator
  have hPair {n : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N n) :
      ij.1 ∈ Finset.Icc 1 N ∧ ij.2 ∈ Finset.Icc 1 N := mem_product.mp (mem_filter.mp hi).1
  change soundProfileCoefficientWithin S N k Z φ V w = 0
  unfold soundProfileCoefficientWithin profileResidualCoefficient
  dsimp only
  have hSlow (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      soundJetResidual (Z w.1) ((fderivWithin ℝ (V j) Ω w).comp (inl ℝ SpaceTime ℝ))+
        soundSpaceOperator (V j w) (fderivWithin ℝ Z S w.1) = 0 := by
    rw [hD j hj,hV j hj,hZero,zero_comp]
    simp only [soundJetResidual,zero_apply,LinearMap.zero_apply,map_zero,add_zero]
  have hFast (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ((fderivWithin ℝ φ S w.1).smulRight (fderivWithin ℝ (V j) Ω w (0,1))) (1,0)+
        soundSpaceOperator (Z w.1) ((fderivWithin ℝ φ S w.1).smulRight
          (fderivWithin ℝ (V j) Ω w (0,1))) = 0 := by
    rw [hD j hj,zero_apply,smulRight_zero,zero_apply,map_zero,add_zero]
  rw [Finset.sum_eq_zero (s := (Finset.Icc 1 N).filter (fun j => j = k))
      (fun j hj => hSlow j (mem_filter.mp hj).1),
    Finset.sum_eq_zero (s := (Finset.Icc 1 N).filter (fun j => j-1 = k))
      (fun j hj => hFast j (mem_filter.mp hj).1)]
  have hTerms (n : ℕ) (D : (ℕ × ℕ) → SoundJet) :
      (∑ ij ∈ profileLevelPairs 1 N n, soundSpaceOperator (V ij.1 w) (D ij)) = 0 := by
    apply Finset.sum_eq_zero
    intro ij hj
    rw [hV _ (hPair hj).1,hZero,LinearMap.zero_apply]
  rw [hTerms,hTerms]
  simp only [add_zero]

end ChaplyginBlowup.Acoustic
