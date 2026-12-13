import ChaplyginBlowup.SeedForcedTransverseGevrey
import ChaplyginBlowup.SeedAngularMaterialJets

/-! Spatial Gevrey bounds for every angular derivative of a single
transverse profile. The constants in propagation do not depend on the
chosen angle, its derivative order, or the size of its forcing. -/
noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "E" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ E)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 15000000 in
theorem exists_forcedTransverse_angular_spatialGevrey {L M R P τ₀ : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) (hτ₀ : 0 ≤ τ₀) :
    ∃ C R₀ Q : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < Q ∧
      ∀ {T μ Rd G : ℝ} (hT : 0 < T), 0 ≤ μ → μ*T ≤ τ₀ → 0 ≤ G → R₀ ≤ Rd →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (Z : Word → Trace T Cᵇ) (v m : SpaceTime → Space) (k F : SpaceTime × ℝ → Space),
        (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
        (∀ l t x, HasFDerivAt (Z l t : Space → E)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ t : I, SpatialGevreySup (Z [] t : Space → E) (L*μ) R) →
        let Ω := S ×ˢ (univ : Set ℝ)
        ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ k Ω → ContDiffOn ℝ ∞ F Ω →
        (∀ t : I, SpatialGevreySup (fun x => m (t,x)) M R) →
        (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
        ∀ {K J : Set Space}, IsCompact K → IsCompact J →
        (∀ t ∈ I, ∀ x ∉ K, v (t,x) = 0) →
        (∀ t ∈ I, ∀ x ∉ J, ∀ θ, k ((t,x),θ) = 0 ∧ F ((t,x),θ) = 0) →
        (∀ x θ, k ((0,x),θ) = 0) →
        (∀ z ∈ S, ∀ θ, fderivWithin ℝ (fun y => k (y,θ)) S z (1,v z) =
          amplitudeRhs (velocityJacobian v z) (m z) (k (z,θ))+F (z,θ)) →
        ∀ (j : ℕ) (θ : ℝ),
          let l := List.replicate j ((0,1):SpaceTime × ℝ)
          let kθ (z : SpaceTime) := orderedDerivativeWithin Ω l k (z,θ)
          let Fθ (z : SpaceTime) := orderedDerivativeWithin Ω l F (z,θ)
          (∀ t : I, SpatialGevreyL2 (fun x => Fθ (t,x)) (G*μ^2) Rd) →
          ∀ t : I, SpatialGevreyL2 (fun x => kθ (t,x)) (C*(G*μ^2*(t:ℝ))) (Q*(1+12*Rd)) := by
  obtain ⟨C,R₀,Q,hC,hR₀,hQ,hEnergy⟩ := exists_forcedTransverse_slowTimeGevrey hL hM hR hP hτ₀
  refine ⟨C,R₀,Q,hC,hR₀,hQ,?_⟩
  intro T μ Rd G hT hμ hSlow hG hRd I S Z v m k F hvZ hSpace hZG Ω hv hm hk hF
    hMbd hRange K J hK hJ hvK hOff hInit hLaw j θ l kθ Fθ hFθ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hSlice : MapsTo (fun z : SpaceTime => (z,θ)) S Ω := fun z hz => ⟨hz,mem_univ θ⟩
  have hsmooth {U : SpaceTime × ℝ → Space} (hu : ContDiffOn ℝ ∞ U Ω) :
      ContDiffOn ℝ ∞ (fun z => orderedDerivativeWithin Ω l U (z,θ)) S :=
    (orderedDerivativeWithin_contDiffOn hΩ hu l).comp (contDiff_id.prodMk contDiff_const).contDiffOn hSlice
  have hzero {U : SpaceTime × ℝ → Space} (hu : ContDiffOn ℝ ∞ U Ω) {z : SpaceTime} (hz : z ∈ S)
      (h : ∀ s, U (z,s) = 0) : orderedDerivativeWithin Ω l U (z,θ) = 0 := by
    rw [closedProfile_angleJet_eq_iteratedDeriv hS hu j hz θ,
      show (fun s => U (z,s)) = (0 : ℝ → Space) from funext h,iteratedDeriv_const_zero]
  let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
  have hB (z : SpaceTime) (hz : z ∈ S) (s : ℝ) :
      fderivWithin ℝ (fun y => k (y,s)) S z (1,v z) = B z (k (z,s))+F (z,s) := by
    rw [hLaw z hz s,show B z (k (z,s)) = _ from rayAmplitudeCoefficient_apply _ _ _]
  have hEq := angularJets_material_equation_closed hT v B j hk hF hB
  apply hEnergy hT hμ hSlow hG hRd Z v m kθ Fθ hvZ hSpace hZG hv hm (hsmooth hk) (hsmooth hF)
    hMbd hRange hK hJ hvK _ _ _ hFθ
  · intro t ht x hx
    have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
    exact ⟨hzero hk hz (fun s => (hOff t ht x hx s).1),
      hzero hF hz (fun s => (hOff t ht x hx s).2)⟩
  · intro x
    exact hzero hk (z := (0,x)) ⟨⟨le_rfl,hT.le⟩,mem_univ x⟩ (hInit x)
  · intro z hz
    exact (hEq z hz θ).trans (congrArg (fun a => a+Fθ z)
      (rayAmplitudeCoefficient_apply _ _ (kθ z)))

end ChaplyginBlowup.Seed
