import ChaplyginBlowup.SeedPositiveProfileRemainderReflection
import ChaplyginBlowup.SoundProfileForceRegularity
import ChaplyginBlowup.SoundSlabCorrectionReflection

/-! The actual mean source acquires reflection by angular integration
of the original periodic coefficient. -/

noncomputable section

open Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic Angle

set_option maxHeartbeats 16500000 in
theorem seedProfileMeanSource_reflect_on_closedSlab {T p : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 2 ≤ n) {m : SpaceTime → Space} {V : ℕ → SoundProfile} {F : SpaceTime → SoundState} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let G (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
        (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ F S →
    (∀ z ∈ S, m (soundSpaceReflect z) = m z) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) ∧
      ∀ w ∈ Ω, V j (soundProfileInputReflect w) = soundStateReflect (V j w)) →
    EqOn F (fun z => -averageOf p (fun θ => G (z,θ))) O →
    EqOn (reflectSoundCorrection F) F S := by
  intro S O Ω G hm hF hMS hV hEq
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hR : MapsTo soundSpaceReflect O O := fun z hz => ⟨hz.1,mem_univ _⟩
  have hRS : MapsTo soundSpaceReflect S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hCl : S ⊆ closure O := by
    change _ ⊆ closure (Ioo (0:ℝ) T ×ˢ (univ : Set Space))
    rw [closure_prod_eq,closure_Ioo hT.ne,closure_univ]
  have hOV : ∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)) :=
    fun j hj => (hV j hj).1.mono (prod_mono hOS Subset.rfl)
  have hPer : ∀ j ∈ Finset.Icc 1 n, ∀ z ∈ O, Function.Periodic (fun θ => V j (z,θ)) p :=
    fun j hj z hz => (hV j hj).2.1 z (hOS hz)
  have hLast : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  let Z : SpaceTime → SoundState := 0
  have hZS : ContDiffOn ℝ ∞ Z O := contDiffOn_const
  have hL (w : SpaceTime × ℝ) : profileLinearized Z (0:SoundProfile) w = 0 := by
    have hS₀ : soundSpaceOperator (0:SoundState) = 0 := map_zero soundSpaceOperator
    simp only [profileLinearized,profileSlowJet,Z,Pi.zero_apply,fderiv_zero,soundJetResidual,hS₀,
      zero_comp,map_zero,zero_apply,add_zero]
  obtain ⟨hG,_,hGP⟩ := soundProfileOrderForcing_regular hO (p := p) (V := V) (S := V n) (by omega)
      hZS (hm.mono hOS) hOV hPer (hOV n hLast) (hPer n hLast)
  have hGP' (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => G (z,θ)) p := by
    intro θ
    have h := hGP z hz θ
    change profileLinearized Z (V n) (z,θ+p)+G (z,θ+p) =
      profileLinearized Z (V n) (z,θ)+G (z,θ) at h
    have he : profileLinearized Z (V n) (z,θ+p) = profileLinearized Z (V n) (z,θ) := by
      simp only [profileLinearized,profileSlowJet,fderiv_spacetimeAngle_periodic hO (hPer n hLast) hz θ, hPer n hLast z hz θ]
    rw [he] at h
    exact add_left_cancel h
  have hGsym (w : SpaceTime × ℝ) (hw : w ∈ O ×ˢ (univ : Set ℝ)) :
      G (soundProfileInputReflect w) = soundStateReflect (G w) := by
    have hz₀ (q : SpaceTime) : Z (soundSpaceReflect q) = soundStateReflect (Z q) := (map_zero soundStateReflect).symm
    have hw₀ (q : SpaceTime × ℝ) : (0:SoundProfile) (soundProfileInputReflect q) =
        soundStateReflect ((0:SoundProfile) q) := (map_zero soundStateReflect).symm
    have hh := soundProfileRemainder_reflect_positive hO hR hn (Z := Z) (V := V) (m := m)
      (W := 0) (U := V n) (hZS.differentiableOn (by simp))
      (fun j lo hi => (hOV j (Finset.mem_Icc.mpr ⟨lo,hi.le⟩)).differentiableOn (by simp))
      differentiableOn_zero (fun q _ => hz₀ q) (fun z hz => hMS z (hOS hz))
      (fun j lo hi e he => (hV j (Finset.mem_Icc.mpr ⟨lo,hi.le⟩)).2.2 e ⟨hOS he.1,he.2⟩)
      (fun q _ => hw₀ q) (fun w hw => (hV n hLast).2.2 w ⟨hOS hw.1,hw.2⟩) w hw
    simpa only [G,hL,zero_add] using hh
  have hFOn : EqOn (fun z => F (soundSpaceReflect z)) (soundStateReflect ∘ F) S := by
    apply EqOn.of_subset_closure _ (hF.continuousOn.comp soundSpaceReflect.continuous.continuousOn hRS)
      (soundStateReflect.continuous.comp_continuousOn hF.continuousOn) hOS hCl
    intro z hz
    have hAngular : Continuous (fun θ => G (z,θ)) :=
      continuousOn_univ.mp (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨hz,mem_univ θ⟩))
    have hh := angularMean_reflect (F := G) hAngular (hGP' z hz) (fun θ => hGsym (z,θ) ⟨hz,mem_univ θ⟩)
    change F (soundSpaceReflect z) = soundStateReflect (F z)
    rw [hEq (hR hz),hEq hz]
    change -averageOf p (fun θ => G (soundSpaceReflect z,θ)) =
      soundStateReflect (-averageOf p (fun θ => G (z,θ)))
    rw [hh,map_neg]
  intro z hz
  change soundStateReflect (F (soundSpaceReflect z)) = F z
  rw [show F (soundSpaceReflect z) = soundStateReflect (F z) from hFOn hz]
  simp only [soundStateReflect_apply,neg_neg,Prod.mk.eta]

end ChaplyginBlowup.Seed
