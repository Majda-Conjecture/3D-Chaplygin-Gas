import ChaplyginBlowup.SeedAmplitudeCoefficientTraces
import ChaplyginBlowup.SeedTransportSlowTimeGevrey

/-! The zero-initial-data transverse step of the seed recursion.
The source may carry a profile-dependent Gevrey radius, while the
growth estimate uses only the prepared background and its normal. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "E" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ E)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 15000000 in
theorem exists_forcedTransverse_slowTimeGevrey {L M R P τ₀ : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) (hτ₀ : 0 ≤ τ₀) :
    ∃ C R₀ Q : ℝ, 0 < C ∧ 0 < R₀ ∧ 0 < Q ∧
      ∀ {T μ Rd G : ℝ} (hT : 0 < T), 0 ≤ μ → μ*T ≤ τ₀ → 0 ≤ G → R₀ ≤ Rd →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (Z : Word → Trace T Cᵇ) (v m k F : SpaceTime → Space),
        (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
        (∀ l t x, HasFDerivAt (Z l t : Space → E)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ t : I, SpatialGevreySup (Z [] t : Space → E) (L*μ) R) →
        ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ k S → ContDiffOn ℝ ∞ F S →
        (∀ t : I, SpatialGevreySup (fun x => m (t,x)) M R) →
        (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
        ∀ {K J : Set Space}, IsCompact K → IsCompact J →
        (∀ t ∈ I, ∀ x ∉ K, v (t,x) = 0) →
        (∀ t ∈ I, ∀ x ∉ J, k (t,x) = 0 ∧ F (t,x) = 0) →
        (∀ x, k (0,x) = 0) →
        (∀ z ∈ S, fderivWithin ℝ k S z (1,v z) =
          amplitudeRhs (velocityJacobian v z) (m z) (k z)+F z) →
        (∀ t : I, SpatialGevreyL2 (fun x => F (t,x)) (G*μ^2) Rd) →
        ∀ t : I, SpatialGevreyL2 (fun x => k (t,x)) (C*(G*μ^2*(t:ℝ))) (Q*(1+12*Rd)) := by
  obtain ⟨C₁,R₁,hC₁,hR₁,hCoeff⟩ := exists_seedAmplitude_coefficientTraces hL hM hR hP
  obtain ⟨D,Q,hD,hQ,hEnergy⟩ := exists_seedTransport_fixedSlowTimeGevrey hC₁ hR₁ hτ₀
  let π := WithLp.sndL 2 ℝ ℝ Space
  let e := seedVectorStateEmbedding
  let C := 1+‖π‖*D*‖e‖
  refine ⟨C,R₁,Q,by dsimp only [C]; positivity,hR₁,hQ,?_⟩
  intro T μ Rd G hT hμ hSlow hG hRd I S Z v m k F hvZ hSpace hZG hv hm hk hF hMbd hRange K J hK hJ hvK hOff hInit hLaw hForcing
  obtain ⟨A,B,hAs,hBs,hAj,hBj,hAv,hASym,hBa,hABd,hBBd⟩ :=
    hCoeff hT hμ Z v m hvZ hSpace hZG hv hm hMbd hRange hK hvK
  let W := e ∘ k
  let H := e ∘ F
  have hW : ContDiffOn ℝ ∞ W S := e.contDiff.comp_contDiffOn hk
  have hH : ContDiffOn ℝ ∞ H S := e.contDiff.comp_contDiffOn hF
  have hAe (t : I) (x : Space) :
      fderivWithin ℝ W S (t,x) (1,v (t,x)) = B [] t x (W (t,x))+H (t,x) := by
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have h := (e.hasFDerivAt.comp_hasFDerivWithinAt ((t:ℝ),x)
      ((hk.differentiableOn (by simp)) (t,x) hz).hasFDerivWithinAt).fderivWithin
      (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hz)
    rw [show fderivWithin ℝ W S (t,x) = _ from h,comp_apply,hLaw _ hz,map_add,hBa]
    rfl
  have hSrc (t : I) : SpatialGevreyL2 (fun x => H (t,x)) (‖e‖*(G*μ^2)) Rd :=
    (hForcing t).postcomp (contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))) e
  have hZero : (fun x => W (0,x)) = fun _ => (0:E) := funext fun x =>
    (congrArg e (hInit x)).trans (map_zero e)
  have hWi : SpatialGevreyL2 (fun x => W (0,x)) 0 Rd := by
    rw [hZero]
    intro l
    have hz : orderedDerivative (l.map axis) (fun _ : Space => (0:E)) = 0 := by
      cases l with
      | nil => rfl
      | cons i l => rw [orderedDerivative_const_nonempty _ _ (by simp)]
    rw [hz]
    exact ⟨MeasureTheory.MemLp.zero,by simp⟩
  have hOut := hEnergy hRd hT hμ hSlow (show (0:ℝ) ≤ 0 from le_rfl)
    (show 0 ≤ ‖e‖*(G*μ^2) by positivity) A B hAs hBs hAj hBj hASym hABd hBBd hJ
    W H v hW hH (fun t ht x hx => (congrArg e (hOff t ht x hx).1).trans (map_zero e))
    (fun t ht x hx => (congrArg e (hOff t ht x hx).2).trans (map_zero e))
    (fun t i => hAv i t) hAe hWi hSrc
  intro t
  have hWs : ContDiff ℝ ∞ (fun x => W (t,x)) := contDiffOn_univ.mp
    (hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have hKout := (hOut t).postcomp hWs π
  rw [show (π : E → Space) ∘ (fun x => W (t,x)) = fun x => k (t,x) from rfl] at hKout
  have ht := t.property.1
  have h : ‖π‖*(D*(0+‖e‖*(G*μ^2)*(t:ℝ))) ≤ C*(G*μ^2*(t:ℝ)) := by
    rw [zero_add,show ‖π‖*(D*(‖e‖*(G*μ^2)*(t:ℝ))) = (‖π‖*D*‖e‖)*(G*μ^2*(t:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact spatialGevreyL2_mono (by positivity) (mul_nonneg hQ.le
    (by linarith only [hR₁.trans_le hRd])) h le_rfl hKout

end ChaplyginBlowup.Seed
