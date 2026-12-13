import ChaplyginBlowup.SeedProjectedMeanCancellation
import ChaplyginBlowup.SoundProfileSlabRemainder

/-! Scalar component of the raw remainder at any positive level. Substituting
the equation for the same mean removes every derivative of that mean. The
identity extends from the open interval to both faces of the physical slab. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem raw_sound_after_mean_equation {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {Z M F : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {Rt : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContinuousOn F S → ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω) → ContinuousOn Rt Ω →
    EqOn (soundJetLinearizationWithin S Z M) F S →
    EqOn Rt (fun e => let A (y : SpaceTime × ℝ) := M y.1+V n y
        profileLinearized Z A e+profileKnownForce n (m e.1) V e+
          (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)) (O ×ˢ (univ : Set ℝ)) →
    ∀ θ, EqOn (fun z => (Rt (z,θ)).snd)
      (fun z => (F z).snd+(soundJetLinearizationWithin S Z (fun y => V n (y,θ)) z).snd+
        (meanProfileIntegrandWithin S n m V (z,θ)).snd) S := by
  intro S O Ω sZ sM cF sm reg cRt mean raw θ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sn := reg n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have pmap : MapsTo (fun z : SpaceTime => (z,θ)) S Ω := fun _ hz => ⟨hz,mem_univ θ⟩
  let U (z : SpaceTime) := V n (z,θ)
  have su : ContDiffOn ℝ ∞ U S := sn.comp (contDiff_id.prodMk contDiff_const).contDiffOn pmap
  have lin := soundJetLinearizationWithin_continuousOn hs sZ su
  have incl : ContinuousOn (fun z : SpaceTime => (z,θ)) S := (continuous_id.prodMk continuous_const).continuousOn
  have rhs := (meanProfileIntegrandWithin_contDiffOn hs hn sm reg).continuousOn.comp incl pmap
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have dense : S ⊆ closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  refine Set.EqOn.of_subset_closure ?_ (cRt.comp incl pmap).snd ((cF.snd.add lin.snd).add rhs.snd) os dense
  intro z hz
  have near : S ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) os
  have nearθ : Ω ∈ 𝓝 (z,θ) := prod_mem_nhds near Filter.univ_mem
  have dp := (sn.contDiffAt nearθ).differentiableAt (by simp)
  have split := profileLinearized_mean_add_on_interior (θ := θ) near Z M (V n)
    ((sM.contDiffAt near).differentiableAt (by simp)) dp
  have unc := raw (show (z,θ) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ θ⟩)
  change Rt (z,θ) = profileLinearized Z (fun y => M y.1+V n y) (z,θ)+profileKnownForce n (m z) V (z,θ)+_ at unc
  rw [split,mean (os hz)] at unc
  have der := dp.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z θ)
  have slow : fderiv ℝ U z = profileSlowJet (V n) (z,θ) := der.fderiv
  change (Rt (z,θ)).snd = (F z).snd+(soundJetLinearizationWithin S Z U z).snd+
    (meanProfileIntegrandWithin S n m V (z,θ)).snd
  rw [unc,meanProfileIntegrandWithin_eq_open near]
  simp only [Prod.snd_add,add_zero,soundJetLinearizationWithin,fderivWithin_of_mem_nhds near,slow,profileLinearized,U]

end ChaplyginBlowup.Seed
