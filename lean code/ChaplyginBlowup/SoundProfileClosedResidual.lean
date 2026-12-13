import ChaplyginBlowup.SoundProfileClosedCoefficients
import ChaplyginBlowup.ProfileResidualMixedTime

/-! The normalized coefficient remainder gives the actual residual on
the entire closed slab, carrying the same periodic profiles and
their full spatial tails before evaluation on the phase graph. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

def normalizedProfileRemainderWithin (S : Set SpaceTime) (N : ℕ) (r : ℝ)
    (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) : SoundProfile :=
  fun w => ∑ k ∈ Finset.Icc N (2*N), r^(k-N) • soundProfileCoefficientWithin S N k Z φ V w

set_option maxHeartbeats 20000000 in
theorem closedSoundProfileResidual_eq_normalized_of_profiles {T p : ℝ} (hT : 0 < T) (N : ℕ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    ∀ {freq : ℝ}, freq ≠ 0 →
      let U (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      let Q := normalizedProfileRemainderWithin S N freq⁻¹ Z φ V
      ContDiffOn ℝ ∞ U S ∧ ContDiffOn ℝ ∞ Q Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) p) ∧
      EqOn (fun z => soundJetResidual (U z) (fderivWithin ℝ U S z)-
          soundJetResidual (Z z) (fderivWithin ℝ Z S z))
        (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S := by
  intro I S O Ω hZ hφ hV hCancel freq hfreq U Q
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  have hCl : S ⊆ closure O := by
    simp only [S,I,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have hGraph : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hGmap : MapsTo (phaseGraph freq φ) S Ω := fun _ hz => ⟨hz,mem_univ _⟩
  have hU : ContDiffOn ℝ ∞ U S := hZ.add (ContDiffOn.sum (fun j hj =>
    (((hV j hj).1.comp hGraph hGmap).const_smul ((freq⁻¹)^j))))
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hQ : ContDiffOn ℝ ∞ Q Ω := ContDiffOn.sum (fun k _ =>
    (soundProfileCoefficientWithin_contDiffOn hS N k hZ hφ (fun j hj => (hV j hj).1)).const_smul _)
  let Q₀ := normalizedProfileRemainder N freq⁻¹ Z φ V
  have hQopen : EqOn Q Q₀ (O ×ˢ (univ : Set ℝ)) := by
    intro w hw
    apply sum_congr rfl
    intro k _
    exact congrArg ((freq⁻¹)^(k-N) • ·)
      (soundProfileCoefficientWithin_eqOn_open hO hOS N k Z φ V hw)
  have hPer₀ (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => Q (z,θ)) p := by
    obtain ⟨_,hP⟩ := normalizedProfileRemainder_regular hO (p := p) N freq⁻¹
      (hZ.mono hOS) (hφ.mono hOS) (fun j hj => ((hV j hj).1).mono hSub)
      (fun j hj z hz => (hV j hj).2 z (hOS hz))
    intro θ
    change Q (z,θ+p) = Q (z,θ)
    exact (hQopen (show (z,θ+p) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)).trans
      ((hP z hz θ).trans (hQopen (show (z,θ) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)).symm)
  refine ⟨hU,hQ,?_,?_⟩
  · intro z hz θ
    have hSlice (θ : ℝ) : ContinuousOn (fun z => Q (z,θ)) S :=
      hQ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,mem_univ _⟩)
    exact EqOn.of_subset_closure (fun y hy => hPer₀ y hy θ) (hSlice (θ+p)) (hSlice θ) hOS hCl hz
  · have hResidual (A : SpaceTime → SoundState) (hA : ContDiffOn ℝ ∞ A S) :
        ContDiffOn ℝ ∞ (fun z => soundJetResidual (A z) (fderivWithin ℝ A S z)) S := by
      have hD := hA.fderivWithin hS (m := ∞) (by simp)
      exact (hD.clm_apply contDiffOn_const).add (soundSpace_contDiffOn hA hD)
    refine EqOn.of_subset_closure (s := O) (t := S) ?_
      ((hResidual U hU).sub (hResidual Z hZ)).continuousOn
      ((hQ.comp hGraph hGmap).const_smul _).continuousOn hOS hCl
    intro z hz
    have hNear : S ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hOS
    have hU₀ := ((hU.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hZ₀ := ((hZ.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hEq := soundResidual_eqOn_normalizedProfile hO N hfreq ((hZ.mono hOS).of_le (by simp))
      ((hφ.mono hOS).of_le (by simp)) (fun j hj => (((hV j hj).1).mono hSub).of_le (by simp)) hCancel hz
    change soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z -
      soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z =
      (freq⁻¹)^N • Q₀ (phaseGraph freq φ z) at hEq
    change soundJetResidual (U z) (fderivWithin ℝ U S z)-
      soundJetResidual (Z z) (fderivWithin ℝ Z S z) = (freq⁻¹)^N • Q (phaseGraph freq φ z)
    rw [fderivWithin_of_mem_nhds hNear,fderivWithin_of_mem_nhds hNear]
    have hUr : soundJetResidual (U z) (fderiv ℝ U z) =
        soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z :=
      soundJetResidual_eq_soundResidual hU₀.fst hU₀.snd
    have hZr : soundJetResidual (Z z) (fderiv ℝ Z z) =
        soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z :=
      soundJetResidual_eq_soundResidual hZ₀.fst hZ₀.snd
    rw [hUr,hZr,hQopen (show phaseGraph freq φ z ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)]
    exact hEq

theorem closedSoundProfileResidual_eq_normalized {T p : ℝ} (hT : 0 < T) (N : ℕ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile} {K : Set Space}
    (hK : IsClosed K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) ∧
      ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    ∀ {freq : ℝ}, freq ≠ 0 →
      let U (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      let Q := normalizedProfileRemainderWithin S N freq⁻¹ Z φ V
      ContDiffOn ℝ ∞ U S ∧ ContDiffOn ℝ ∞ Q Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) p) ∧
      (∀ t ∈ I, ∀ x ∉ K, ∀ θ, Q ((t,x),θ) = 0) ∧
      EqOn (fun z => soundJetResidual (U z) (fderivWithin ℝ U S z)-
          soundJetResidual (Z z) (fderivWithin ℝ Z S z))
        (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S := by
  intro I S O Ω hZ hφ hV hCancel freq hfreq U Q
  obtain ⟨hU,hQ,hPer,hEq⟩ := closedSoundProfileResidual_eq_normalized_of_profiles hT N hZ hφ
    (fun j hj => ⟨(hV j hj).1,(hV j hj).2.1⟩) hCancel hfreq
  refine ⟨hU,hQ,hPer,?_,hEq⟩
  intro t ht x hx θ
  apply Finset.sum_eq_zero
  intro k _
  rw [soundProfileCoefficientWithin_eq_zero_outside hK N k Z φ V
    (fun j hj => (hV j hj).2.2) ht hx θ,smul_zero]

end ChaplyginBlowup.Acoustic
