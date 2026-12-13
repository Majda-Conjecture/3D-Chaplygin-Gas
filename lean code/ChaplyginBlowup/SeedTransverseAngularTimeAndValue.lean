import ChaplyginBlowup.SeedTransverseAngularGevrey
import ChaplyginBlowup.SeedForcedAmplitudeTimeRate
/-! Recover the true Eulerian time derivative at every angle order on the
same closed slab, after using the zero initial data to integrate the forcing. -/
noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "E" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ E)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 15000000 in
theorem exists_forcedTransverse_angular_time_and_value {L M R P τ₀ : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) (hτ₀ : 0 ≤ τ₀) :
    ∃ C R₀ Q Ct Qt : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < Q ∧ 0 < Ct ∧ 0 < Qt ∧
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
          ∀ t : I,
            let Rv := Q*(1+12*Rd)
            SpatialGevreyL2 (fun x => kθ (t,x)) (C*(G*μ^2*(t:ℝ))) Rv ∧
            SpatialGevreyL2 (fun x => fderivWithin ℝ kθ S (t,x) (1,0))
              (((Ct*(1+Rv)*(C*τ₀)+1)*G)*μ^2) (max Rd (Qt*(1+Rv))) := by
  obtain ⟨C,R₀,Q,hC,hR₀,hQ,value⟩ := exists_forcedTransverse_angular_spatialGevrey hL hM hR hP hτ₀
  obtain ⟨Ct,Qt,hCt,hQt,time⟩ := exists_seedForcedAmplitude_rate_minus_source hL hM hR hP
  refine ⟨C,R₀,Q,Ct,Qt,hC,hR₀,hQ,hCt,hQt,?_⟩
  intro T μ Rd G hT hμ hSlow hG hRd I S Z v m k F hvZ hSpace hZG Ω hv hm hk hF
    hMbd hRange K J hK hJ hvK hOff hInit hLaw j θ l kθ Fθ hFθ t Rv
  have hVal := value hT hμ hSlow hG hRd Z v m k F hvZ hSpace hZG hv hm hk hF
    hMbd hRange hK hJ hvK hOff hInit hLaw j θ hFθ
  refine ⟨hVal t,?_⟩
  have hRd₀ := hR₀.le.trans hRd
  have hRv : 0 ≤ Rv := mul_nonneg hQ.le (by positivity)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have smooth {U : SpaceTime × ℝ → Space} (hu : ContDiffOn ℝ ∞ U Ω) :
      ContDiffOn ℝ ∞ (fun z => orderedDerivativeWithin Ω l U (z,θ)) S :=
    (orderedDerivativeWithin_contDiffOn hΩ hu l).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  have hks : ContDiffOn ℝ ∞ kθ S := smooth hk
  have hfs : ContDiffOn ℝ ∞ Fθ S := smooth hF
  let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
  have hB (z : SpaceTime) (hz : z ∈ S) (β : ℝ) :
      fderivWithin ℝ (fun q => k (q,β)) S z (1,v z) = B z (k (z,β))+F (z,β) := by
    rw [hLaw z hz β,show B z (k (z,β)) = _ from rayAmplitudeCoefficient_apply _ _ _]
  have hJet := angularJets_material_equation_closed hT v B j hk hF hB
  have law (z : SpaceTime) (hz : z ∈ S) : fderivWithin ℝ kθ S z (1,v z) =
      Ray.amplitudeRhs (velocityJacobian v z) (m z) (kθ z)+Fθ z := by
    rw [← rayAmplitudeCoefficient_apply]
    exact hJet z hz θ
  have hAmp (t : I) : SpatialGevreyL2 (fun x => kθ (t,x)) (((C*τ₀)*G)*μ) Rv := by
    have ht₀ := t.property.1
    apply spatialGevreyL2_mono (by positivity) hRv _ le_rfl (hVal t)
    calc
      _ = (C*G*μ)*(μ*(t:ℝ)) := by ring
      _ ≤ (C*G*μ)*τ₀ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left t.property.2 hμ).trans hSlow) (by positivity)
      _ = _ := by ring
  have hDiff := time hT hμ (show 0 ≤ (C*τ₀)*G by positivity) hRv Z v m kθ Fθ hvZ hSpace hZG
    hv hm hks hMbd hRange hK hvK law hAmp t
  have h₁ := spatialGevreyL2_mono (by positivity) (by positivity) le_rfl (le_max_right Rd _) hDiff
  have h₂ := spatialGevreyL2_mono (by positivity) hRd₀ le_rfl (le_max_left _ (Qt*(1+Rv))) (hFθ t)
  have sl {f : SpaceTime → Space} (hf : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have hd := sl ((hks.fderivWithin hS (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((1,0):SpaceTime))))
  have hSum := h₁.add (hd.sub (sl hfs)) (sl hfs) h₂
  simpa only [sub_add_cancel,show (Ct*(1+Rv)*((C*τ₀)*G))*μ^2+G*μ^2 =
      ((Ct*(1+Rv)*(C*τ₀)+1)*G)*μ^2 by ring] using hSum

end ChaplyginBlowup.Seed
