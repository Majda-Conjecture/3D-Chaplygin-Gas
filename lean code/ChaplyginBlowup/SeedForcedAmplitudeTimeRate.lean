import ChaplyginBlowup.SeedAmplitudeCoefficientTraces
import ChaplyginBlowup.SeedTransportTimeDerivativeWithSource

/-! For a forced transverse amplitude, subtract its actual source before
estimating the two transport products in its Eulerian time derivative. The Gevrey derivative
shift only enlarges the polynomial dependence on the cutoff scale. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "Fibre" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ Fibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 23000000 in
set_option synthInstance.maxSize 256 in
theorem exists_seedForcedAmplitude_rate_minus_source {L M R P : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T μ A Rₐ : ℝ} (hT : 0 < T), 0 ≤ μ → 0 ≤ A → 0 ≤ Rₐ →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (Z : Word → Trace T Cᵇ) (v m a F : SpaceTime → Space),
        (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
        (∀ l t x, HasFDerivAt (Z l t : Space → Fibre)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ t : I, SpatialGevreySup (Z [] t : Space → Fibre) (L*μ) R) →
        ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ a S →
        (∀ t : I, SpatialGevreySup (fun x => m (t,x)) M R) →
        (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
        ∀ {K : Set Space}, IsCompact K → (∀ t ∈ I, ∀ x ∉ K, v (t,x) = 0) →
        (∀ z ∈ S, fderivWithin ℝ a S z (1,v z) =
          Ray.amplitudeRhs (velocityJacobian v z) (m z) (a z)+F z) →
        (∀ t : I, SpatialGevreyL2 (fun x => a (t,x)) (A*μ) Rₐ) →
        ∀ t : I, SpatialGevreyL2 (fun x => fderivWithin ℝ a S (t,x) (1,0)-F (t,x))
          ((C*(1+Rₐ)*A)*μ^2) (Q*(1+Rₐ)) := by
  obtain ⟨C₀,Q₀,hC₀,hQ₀,hCoeff⟩ := exists_seedAmplitude_coefficientTraces hL hM hR hP
  let π := WithLp.sndL 2 ℝ ℝ Space
  let e := seedVectorStateEmbedding
  let W := (compL ℝ Space Fibre Space π).comp ((compL ℝ Space Fibre Fibre).flip e)
  let C₁ := ‖W‖*C₀
  let D₁ := ‖π‖*L
  let L₁ := ‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*C₁
  let L₂ := (∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*D₁*4
  let Q₁ := 1+R+Q₀
  have hL₂ : 0 ≤ L₂ := by dsimp only [L₂,D₁]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁,C₁]; positivity
  have hQ₁ : 0 < Q₁ := by dsimp only [Q₁]; positivity
  let C := 1+L₁+L₂*Q₁
  refine ⟨C,8*Q₁,by dsimp only [C]; positivity,by positivity,?_⟩
  intro T μ A Rₐ hT hμ hA hRₐ I S Z v m a F hvZ hZ hG hv hm ha hMS hRange K hK hOff hMat hAmp
  obtain ⟨_,B,_,hBs,_,hBj,_,_,hBa,_,hBb⟩ :=
    hCoeff hT hμ Z v m hvZ hZ hG hv hm hMS hRange hK hOff
  let R₀ := max (max R Q₀) Rₐ
  have hR₀ : 0 ≤ R₀ := hR.le.trans ((le_max_left R Q₀).trans (le_max_left _ _))
  let Rb (z : SpaceTime) := W (B [] (projIcc 0 T hT.le z.1) z.2)
  intro t
  have hVₛ : ContDiff ℝ ∞ (fun x => v (t,x)) := contDiffOn_univ.mp
    (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have hEq : (fun x => v (t,x)) = π ∘ (Z [] t : Space → Fibre) := funext (hvZ t)
  have hVg₀ : SpatialGevreySup (fun x => v (t,x)) (D₁*μ) R := by
    rw [hEq]
    have h := (hG t).postcomp (soundSpatialJets_contDiff _ (fun l x => hZ l t x) []) π
    convert h using 1 <;> dsimp only [D₁] <;> ring
  have hVg := spatialGevreySup_mono (by dsimp only [D₁]; positivity) hR.le le_rfl
    ((le_max_left R Q₀).trans (le_max_left (max R Q₀) Rₐ)) hVg₀
  have hB₀ : (fun x => Rb (t,x)) = W ∘ (B [] t : Space → Fibre →L[ℝ] Fibre) := by
    funext x
    simp only [Rb,projIcc_of_mem hT.le t.property,Subtype.coe_eta,Function.comp_apply]
  have hBR : ContDiff ℝ ∞ (fun x => Rb (t,x)) := by rw [hB₀]; exact W.contDiff.comp (hBs t)
  have hG₀ : SpatialGevreySup (B [] t : Space → Fibre →L[ℝ] Fibre) (C₀*μ) Q₀ := by
    intro l x
    rw [← hBj (l.map axis) t x]
    exact ((B (l.map axis) t).norm_coe_le_norm x).trans (hBb l t)
  have hBg₀ : SpatialGevreySup (fun x => Rb (t,x)) (C₁*μ) Q₀ := by
    rw [hB₀]
    have h := hG₀.postcomp (hBs t) W
    have he : ‖W‖*(C₀*μ) = C₁*μ := by dsimp only [C₁]; ring
    rw [he] at h
    exact h
  have hBg := spatialGevreySup_mono (by dsimp only [C₁]; positivity) hQ₀.le le_rfl
    ((le_max_right R Q₀).trans (le_max_left (max R Q₀) Rₐ)) hBg₀
  have hMat' (x : Space) : fderivWithin ℝ a S (t,x) (1,v (t,x)) = Rb (t,x) (a (t,x))+F (t,x) := by
    rw [hMat (t,x) ⟨t.property,mem_univ x⟩,congrFun hB₀ x]
    apply congrArg (fun y : Space => y+F (t,x))
    change _ = π (B [] t x (e (a (t,x))))
    rw [hBa]
    rfl
  have hAmp' := spatialGevreyL2_mono (mul_nonneg hA hμ) hRₐ le_rfl
    (le_max_right (max R Q₀) Rₐ) (hAmp t)
  have h := seedTransport_timeDerivative_sub_source (G := fun x => F (t,x)) (T := T) hT t.property (v := v) (B := Rb)
    (mul_nonneg (by dsimp only [D₁]; positivity) hμ) (mul_nonneg hA hμ)
    (mul_nonneg (by dsimp only [C₁]; positivity) hμ) hR₀ ha hVₛ hBR hMat' hVg hBg hAmp'
  have hBd : R₀ ≤ Q₁*(1+Rₐ) := by
    have hQ' : max R Q₀ ≤ Q₁ := by dsimp only [Q₁]; exact max_le (by linarith [hQ₀.le]) (by linarith [hR.le])
    refine max_le (hQ'.trans ?_) ?_
    · exact le_mul_of_one_le_right hQ₁.le (by linarith)
    · have hQone : 1 ≤ Q₁ := by dsimp only [Q₁]; linarith [hR.le,hQ₀.le]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) hQone)
  apply spatialGevreyL2_mono (by positivity) (by positivity) ?_ ?_ h
  · have he :
        ‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*(C₁*μ)*(A*μ)+
          (∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp
            (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*((D₁*μ)*(4*R₀*(A*μ))) =
        (L₁+L₂*R₀)*A*μ^2 := by
      dsimp only [L₁,L₂]
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg μ)
    apply mul_le_mul_of_nonneg_right _ hA
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBd hL₂)).trans
    dsimp only [C]
    nlinarith only [hL₁,hRₐ]
  · exact (mul_le_mul_of_nonneg_left hBd (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

end ChaplyginBlowup.Seed
