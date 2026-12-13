import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight
import ChaplyginBlowup.SoundProfileLongitudinalityAfterTransverse

/-! Project the actual mean equation out of the acoustic part of the
pretransverse remainder. The additional interaction with the first
transverse profile drops out of both acoustic components. -/

noncomputable section

open Set Finset Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

/-- The two sums in the manuscript's `F_n`, with closed-slab derivatives. -/
def closedProfileKnownForcing (T : ℝ) (n : ℕ) (b : SpaceTime → Space)
    (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  closedProfileKnownSlow T n V w +
    ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), closedProfileFastProduct T b (V ij.1) (V ij.2) w

theorem closedProfileKnownForcing_eq_open {T : ℝ} (n : ℕ) (b : SpaceTime → Space)
    (V : ℕ → SoundProfile) (w : SpaceTime × ℝ)
    (hw : Icc (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 w.1) :
    closedProfileKnownForcing T n b V w = profileKnownForce n (b w.1) V w := by
  have h₁ := meanProfileIntegrandWithin_eq_open (n := n) (m := b) (V := V) (w := w) hw
  rw [meanProfileIntegrandWithin_eq_closedPhaseProducts] at h₁
  have hΩ : (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ) ∈ 𝓝 w :=
    prod_mem_nhds hw Filter.univ_mem
  rw [show closedProfileVelocityModulation T b (V n) (V 1) w =
      (⟪b w.1,(V n w).fst⟫ • (profileAngleDerivative (V 1) w).fst,0) from by
    dsimp only [closedProfileVelocityModulation,closedProfileAngleDerivative,profileAngleDerivative]
    rw [fderivWithin_of_mem_nhds hΩ]] at h₁
  exact add_right_cancel h₁

theorem closedProfileKnownForcing_contDiffOn {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    (b : SpaceTime → Space) (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ b S → (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) Ω) →
    ContDiffOn ℝ ∞ (closedProfileKnownForcing T n b V) Ω := by
  intro S Ω hb hV
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hi : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  have hn' : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hA : ContDiffOn ℝ ∞ (closedProfileAngleDerivative T (V 1)) Ω :=
    ((hV 1 hi).fderivWithin hΩ (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))
  have hB : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => b w.1) Ω :=
    hb.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hMod : ContDiffOn ℝ ∞ (closedProfileVelocityModulation T b (V n) (V 1)) Ω :=
    (((hB.inner ℝ (hV n hn').fst).smul hA.fst).prodMk (contDiffOn_const (c := (0:ℝ))))
  refine ((meanProfileIntegrandWithin_contDiffOn hS hn hb hV).sub hMod).congr ?_
  intro w _
  rw [meanProfileIntegrandWithin_eq_closedPhaseProducts,add_sub_cancel_right]
  rfl

/-- The linearization in the closed cylinder, independent of any smooth
extension outside that cylinder. -/
def closedProfileSlowLinearization (T : ℝ) (Z : SpaceTime → SoundState) (P : SoundProfile)
    (w : SpaceTime × ℝ) : SoundState :=
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let D := (fderivWithin ℝ P (S ×ˢ (univ : Set ℝ)) w).comp (inl ℝ SpaceTime ℝ)
  soundJetResidual (Z w.1) D+soundSpaceOperator (P w) (fderivWithin ℝ Z S w.1)

theorem closedProfileSlowLinearization_contDiffOn {T : ℝ} (hT : 0 < T)
    (Z : SpaceTime → SoundState) (P : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ P Ω →
    ContDiffOn ℝ ∞ (closedProfileSlowLinearization T Z P) Ω := by
  intro S Ω hZ hP
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hBase : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ h => h.1
  have hD : ContDiffOn ℝ ∞ (fun w => (fderivWithin ℝ P Ω w).comp (inl ℝ SpaceTime ℝ)) Ω :=
    (hP.fderivWithin (hS.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const
  unfold closedProfileSlowLinearization soundJetResidual
  exact ((hD.clm_apply contDiffOn_const).add (soundSpace_contDiffOn (hZ.comp contDiff_fst.contDiffOn hBase) hD)).add
    (soundSpace_contDiffOn hP ((hZ.fderivWithin hS (m := ∞) (by simp)).comp contDiff_fst.contDiffOn hBase))

private theorem firstAngleDerivative_inner_eq_zero {O : Set SpaceTime} (hO : IsOpen O)
    {b : SpaceTime → Space} {V : SoundProfile} (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) (hOrth : ∀ β, ⟪b z,(V (z,β)).fst⟫ = 0) (θ : ℝ) :
    ⟪b z,(profileAngleDerivative V (z,θ)).fst⟫ = 0 := by
  let L := (innerSL ℝ (b z)).comp (fst ℝ Space ℝ)
  have hD := ((hV.differentiableOn (by simp)) (z,θ) ⟨hz,mem_univ _⟩).differentiableAt
    ((hO.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩)
  have hA := L.hasFDerivAt.comp (z,θ) hD.hasFDerivAt
  have hB := (hA.comp θ (hasFDerivAt_prodMk_right z θ)).hasDerivAt
  change HasDerivAt (fun β => L (V (z,β))) (L (profileAngleDerivative V (z,θ))) θ at hB
  rw [show (fun β => L (V (z,β))) = fun _ => 0 from funext hOrth] at hB
  exact hB.unique (hasDerivAt_const θ 0)

set_option maxHeartbeats 11000000 in
theorem closedPretransverse_acoustic_components_of_mean {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) (Z M : SpaceTime → SoundState) (b : SpaceTime → Space)
    (V : ℕ → SoundProfile) (R : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V w
    let fast (U : SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
      (⟪b w.1,(U w).fst⟫ • (profileAngleDerivative (V 1) w).fst,0)
    let G := closedProfileKnownForcing T n b V
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (V n) w +
      (G w-averageOf p (fun β => G (w.1,β)))
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) Ω) → ContinuousOn R Ω →
    (∀ z ∈ O, ∀ θ, ⟪b z,(V 1 (z,θ)).fst⟫ = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F (z,θ)+fast (V n) (z,θ))) →
    EqOn R (fun w => profileLinearized Z W w+F w+fast W w) (O ×ˢ univ) →
    ∀ z ∈ S, ∀ θ, phaseLongitudinal (b z) (R (z,θ)).fst = phaseLongitudinal (b z) (read (z,θ)).fst ∧
      (R (z,θ)).snd = (read (z,θ)).snd := by
  intro S Ω O W F fast G read hZ hM hb hV hR hFirst hMean hRaw
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hOΩ : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  have hn₁ : 1 ≤ n := by omega
  have h₁ : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn₁⟩
  have hnI : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn₁,le_rfl⟩
  have hG := closedProfileKnownForcing_contDiffOn hT hn₁ b V hb hV
  have hL := closedProfileSlowLinearization_contDiffOn hT Z (V n) hZ (hV n hnI)
  have hAvg : ContinuousOn (fun z => averageOf p (fun β => G (z,β))) S :=
    (intervalIntegral_continuousOn_product (isClosed_Icc.prod isClosed_univ) hp.le hG.continuousOn).const_smul p⁻¹
  have hr : ContinuousOn read Ω := hL.continuousOn.add
    (hG.continuousOn.sub (hAvg.comp continuous_fst.continuousOn (fun _ h => h.1)))
  let proj (z : SpaceTime) : SoundState →L[ℝ] (ℝ × ℝ) :=
    (((innerSL ℝ (b z)).comp (fst ℝ Space ℝ))).prod (snd ℝ Space ℝ)
  have hInterior (z : SpaceTime) (hz : z ∈ O) (θ : ℝ) : proj z (R (z,θ)) = proj z (read (z,θ)) := by
    have hNear : S ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hOS
    have hw : (z,θ) ∈ O ×ˢ (univ : Set ℝ) := ⟨hz,mem_univ _⟩
    let C : SoundProfile := M ∘ Prod.fst
    have hCd : DifferentiableOn ℝ C (O ×ˢ (univ : Set ℝ)) :=
      ((hM.mono hOS).differentiableOn (by simp)).comp differentiable_fst.differentiableOn (fun _ h => h.1)
    have hB := ((hV n hnI).mono hOΩ).differentiableOn (by simp)
    have hSplit := eqOn_profileRemainder_increment_of_readouts hO Z C (V n) (fun w => F w+fast W w)
      (fun w => profileLinearized Z C w+(F w+fast W w)) R hCd hB
      (fun _ _ => rfl) (fun w hw => (hRaw hw).trans (add_assoc _ _ _)) hw
    have hCeq : profileLinearized Z C (z,θ) =
        soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) := by
      have hM' := ((hM.differentiableOn (by simp)) z (hOS hz)).differentiableAt hNear
      have hd := hM'.hasFDerivAt.comp (z,θ) (fst ℝ SpaceTime ℝ).hasFDerivAt
      have he : profileSlowJet C (z,θ) = fderiv ℝ M z := by
        rw [profileSlowJet,show fderiv ℝ C (z,θ) = _ from hd.fderiv]
        exact ContinuousLinearMap.ext (fun _ => rfl)
      rw [profileLinearized,he]
      rfl
    have hRead : R (z,θ) = (-(averageOf p (fun β => F (z,β)+fast (V n) (z,β)))+
        (F (z,θ)+fast W (z,θ)))+profileLinearized Z (V n) (z,θ) := by
      refine hSplit.trans ?_
      change profileLinearized Z C (z,θ) + (F (z,θ)+fast W (z,θ)) + profileLinearized Z (V n) (z,θ) = _
      rw [hCeq,hMean z hz]
    have hGread (β : ℝ) : G (z,β) = F (z,β) := closedProfileKnownForcing_eq_open n b V (z,β) hNear
    have hLread : closedProfileSlowLinearization T Z (V n) (z,θ) = profileLinearized Z (V n) (z,θ) := by
      have hNear' : Ω ∈ 𝓝 (z,θ) := prod_mem_nhds hNear Filter.univ_mem
      change soundJetResidual (Z z) ((fderivWithin ℝ (V n) Ω (z,θ)).comp (inl ℝ SpaceTime ℝ))+
        soundSpaceOperator (V n (z,θ)) (fderivWithin ℝ Z S z) = _
      rw [fderivWithin_of_mem_nhds hNear',fderivWithin_of_mem_nhds hNear]
      rfl
    have hKill (A : SoundProfile) (β : ℝ) : proj z (fast A (z,β)) = 0 := by
      ext <;> simp [proj,fast,
        firstAngleDerivative_inner_eq_zero hO ((hV 1 h₁).mono hOΩ) hz (hFirst z hz) β]
    have hSlice {g : SoundProfile} (hg : ContinuousOn g (O ×ˢ (univ : Set ℝ))) :
        Continuous (fun β => g (z,β)) := continuousOn_univ.mp
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun β _ => ⟨hz,mem_univ β⟩))
    have hGcont : Continuous (fun β => G (z,β)) := hSlice (hG.continuousOn.mono hOΩ)
    have hFcont : Continuous (fun β => F (z,β)) := (funext hGread) ▸ hGcont
    have hD : ContDiffOn ℝ ∞ (profileAngleDerivative (V 1)) (O ×ˢ (univ : Set ℝ)) :=
      (((hV 1 h₁).mono hOΩ).fderiv_of_isOpen (hO.prod isOpen_univ) (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hFastCont : Continuous (fun β => fast (V n) (z,β)) := by
      change Continuous (fun β => (⟪b z,(V n (z,β)).fst⟫ • (profileAngleDerivative (V 1) (z,β)).fst,(0:ℝ)))
      exact (((continuous_const (y := b z)).inner (𝕜 := ℝ) (hSlice ((hV n hnI).continuousOn.mono hOΩ)).fst).smul
        (hSlice hD.continuousOn).fst).prodMk (continuous_const (y := (0:ℝ)))
    have hMapAvg : proj z (averageOf p (fun β => F (z,β)+fast (V n) (z,β))) =
        proj z (averageOf p (fun β => G (z,β))) := by
      have hFC : Continuous (fun β => F (z,β)+fast (V n) (z,β)) := hFcont.add hFastCont
      unfold averageOf
      rw [map_smul,map_smul]
      apply congrArg (p⁻¹ • ·)
      calc
        _ = ∫ β in 0..p, proj z (F (z,β)+fast (V n) (z,β)) :=
          ((proj z).intervalIntegral_comp_comm (hFC.intervalIntegrable 0 p)).symm
        _ = ∫ β in 0..p, proj z (G (z,β)) := by
          apply intervalIntegral.integral_congr
          intro β _
          change proj z (F (z,β)+fast (V n) (z,β)) = proj z (G (z,β))
          rw [map_add,hKill,add_zero,hGread]
        _ = _ := (proj z).intervalIntegral_comp_comm (hGcont.intervalIntegrable 0 p)
    change _ = proj z (closedProfileSlowLinearization T Z (V n) (z,θ)+
      (G (z,θ)-averageOf p (fun β => G (z,β))))
    rw [hRead,hLread,map_add,map_add,map_add,map_neg,hMapAvg,hKill,add_zero,hGread,map_add,map_sub]
    abel
  intro z hz θ
  let A (x : SpaceTime) := proj x (R (x,θ))
  let B (x : SpaceTime) := proj x (read (x,θ))
  have hCont {Q : SoundProfile} (hQ : ContinuousOn Q Ω) : ContinuousOn (fun x => proj x (Q (x,θ))) S := by
    have hx : ContinuousOn (fun x => Q (x,θ)) S :=
      hQ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
    exact (hb.continuousOn.inner (𝕜 := ℝ) hx.fst).prodMk hx.snd
  have hClose : S ⊆ closure O := by
    simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have h := EqOn.of_subset_closure (s := O) (t := S) (f := A) (g := B)
    (fun x hx => hInterior x hx θ) (hCont hR) (hCont hr) hOS hClose hz
  have hInner : ⟪b z,(R (z,θ)).fst⟫ = ⟪b z,(read (z,θ)).fst⟫ := congrArg Prod.fst h
  exact ⟨by simp only [phaseLongitudinal_apply,hInner],congrArg (Prod.snd : ℝ × ℝ → ℝ) h⟩

end ChaplyginBlowup.Acoustic
