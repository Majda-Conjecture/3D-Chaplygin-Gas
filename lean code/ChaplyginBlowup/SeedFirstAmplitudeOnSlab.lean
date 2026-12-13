import ChaplyginBlowup.SeedAmplitudeCoefficientTraces
import ChaplyginBlowup.SeedInitialAmplitudeGevrey
import ChaplyginBlowup.SeedTransportSlowTimeGevrey

/-! Propagate the specified first seed amplitude in the exact ray
equation over the whole slow-time interval. The cutoff only decreases
the input Gevrey radius and never enters the growth exponent. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "E" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ E)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 23000000 in
theorem exists_seedFirstAmplitude_slowTimeGevrey {L M R P τ₀ : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) (hτ₀ : 0 ≤ τ₀) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T μ X₀ : ℝ} (hT : 0 < T),
      2 ≤ X₀ → 0 ≤ μ → μ*T ≤ τ₀ →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (Z : Word → Trace T Cᵇ) (v m a : SpaceTime → Space),
        (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
        (∀ l t x, HasFDerivAt (Z l t : Space → E)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ t : I, SpatialGevreySup (Z [] t : Space → E) (L*μ) R) →
        ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ a S →
        (∀ t : I, SpatialGevreySup (fun x => m (t,x)) M R) →
        (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
        ∀ {K J : Set Space}, IsCompact K → IsCompact J →
        (∀ t ∈ I, ∀ x ∉ K, v (t,x) = 0) →
        (∀ t ∈ I, ∀ x ∉ J, a (t,x) = 0) →
        (∀ x, a (0,x) = (μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1) →
        (∀ z ∈ S, fderivWithin ℝ a S z (1,v z) =
          Ray.amplitudeRhs (velocityJacobian v z) (m z) (a z)) →
        ∀ t : I, SpatialGevreyL2 (fun x => a (t,x)) (C*μ) (Q*X₀^1000) := by
  obtain ⟨C₁,R₁,hC₁,hR₁,hCoeff⟩ := exists_seedAmplitude_coefficientTraces hL hM hR hP
  obtain ⟨D,Q₀,hD,hQ₀,hEnergy⟩ := exists_seedTransport_fixedSlowTimeGevrey hC₁ hR₁ hτ₀
  obtain ⟨C₀,R₀,hC₀,hR₀,hData⟩ := exists_seedFirstAmplitudeInitial_gevrey
  let π := WithLp.sndL 2 ℝ ℝ Space
  let e := seedVectorStateEmbedding
  let C := 1+‖π‖*D*‖e‖*C₀
  let Q := Q₀*(1+12*(R₁+R₀))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T μ X₀ hT hX₀ hμ hSlow I S Z v m a hvZ hZ hZG hv hm ha hMbd hRange K J hK hJ hvK haJ hInit hMat
  obtain ⟨A,B,hAs,hBs,hAj,hBj,hAv,hASym,hBa,hABd,hBBd⟩ :=
    hCoeff hT hμ Z v m hvZ hZ hZG hv hm hMbd hRange hK hvK
  let W := e ∘ a
  let Rd := max R₁ (R₀*X₀^1000)
  have hRd : 0 < Rd := hR₁.trans_le (le_max_left _ _)
  have hX : 1 ≤ X₀ := (by norm_num : (1:ℝ) ≤ 2).trans hX₀
  have hXX : 1 ≤ X₀^1000 := one_le_pow₀ hX
  have hXpos : 0 ≤ X₀^1000 := zero_le_one.trans hXX
  have hW : ContDiffOn ℝ ∞ W S := e.contDiff.comp_contDiffOn ha
  have hWK (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ J) : W (t,x) = 0 :=
    (congrArg e (haJ t ht x hx)).trans (map_zero e)
  have hAe (t : I) (x : Space) :
      fderivWithin ℝ W S (t,x) (1,v (t,x)) = B [] t x (W (t,x))+(0:E) := by
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have h := (e.hasFDerivAt.comp_hasFDerivWithinAt ((t:ℝ),x)
      ((ha.differentiableOn (by simp)) (t,x) hz).hasFDerivWithinAt).fderivWithin
      (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hz)
    rw [show fderivWithin ℝ W S (t,x) = _ from h,comp_apply,hMat (t,x) hz,add_zero,hBa] <;> rfl
  have hGs (t : I) : SpatialGevreyL2 (fun _ : Space => (0:E)) 0 Rd := by
    intro l
    have hzero : orderedDerivative (l.map axis) (fun _ : Space => (0:E)) = 0 := by
      cases l with
      | nil => rfl
      | cons i l => rw [orderedDerivative_const_nonempty _ _ (by simp)]
    rw [hzero]
    exact ⟨MemLp.zero,by simp⟩
  have hWi : SpatialGevreyL2 (fun x => W (0,x)) (‖e‖*(C₀*μ)) Rd := by
    have hI₀ : (0:ℝ) ∈ I := ⟨le_rfl,hT.le⟩
    have hA₀ : ContDiff ℝ ∞ (fun x => a (0,x)) :=
      contDiffOn_univ.mp (ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨hI₀,mem_univ x⟩))
    have hDat : SpatialGevreyL2 (fun x => a (0,x)) (C₀*μ) (R₀*X₀^1000) := by
      rw [funext hInit]
      exact hData hX₀ hμ
    exact spatialGevreyL2_mono (by positivity) (mul_nonneg hR₀.le hXpos) le_rfl
      (le_max_right _ _) (hDat.postcomp hA₀ e)
  have hOut := hEnergy (Rd := Rd) (le_max_left _ _) hT hμ hSlow (by positivity : 0 ≤ ‖e‖*(C₀*μ))
    (show (0:ℝ) ≤ 0 from le_rfl) A B hAs hBs hAj hBj hASym hABd hBBd hJ
    W (fun _ => 0) v hW contDiffOn_const hWK (fun _ _ _ _ => rfl) (fun t i => hAv i t) hAe hWi hGs
  intro t
  have hWs : ContDiff ℝ ∞ (fun x => W (t,x)) :=
    contDiffOn_univ.mp (hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have hF := (hOut t).postcomp hWs π
  have hA : (π : E → Space) ∘ (fun x => W (t,x)) = fun x => a (t,x) := rfl
  rw [hA] at hF
  simp only [zero_mul,add_zero] at hF
  have hRlimit : 1+12*Rd ≤ (1+12*(R₁+R₀))*X₀^1000 := by
    have hRd' : Rd ≤ (R₁+R₀)*X₀^1000 := max_le
      ((le_mul_of_one_le_right hR₁.le hXX).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR₀.le) hXpos))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR₁.le) hXpos)
    calc
      _ ≤ X₀^1000+12*((R₁+R₀)*X₀^1000) := add_le_add hXX
        (mul_le_mul_of_nonneg_left hRd' (by norm_num))
      _ = _ := by ring
  refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ ?_ hF
  · calc
      _ = (‖π‖*D*‖e‖*C₀)*μ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hμ
  · exact (mul_le_mul_of_nonneg_left hRlimit hQ₀.le).trans_eq (by dsimp only [Q]; ring)

end ChaplyginBlowup.Seed
