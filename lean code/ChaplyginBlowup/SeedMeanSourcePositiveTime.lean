import ChaplyginBlowup.SeedMeanIntegrandPositiveTime
import ChaplyginBlowup.SeedClosedMeanAngularJets

/-! Read positive time orders of the already chosen physical mean force
from the angle average of its actual polynomial profile source. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem meanSource_positive_time (k n : ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    {H T p R μ : ℝ} (hH : 1 ≤ H) (hT : 0 < T) (hp : 0 < p) (hR : 0 ≤ R)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (t : Icc (0:ℝ) T) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) (F : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let d := List.replicate n ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ m S → (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
    EqOn F (fun z => -averageOf p (fun β => profileKnownForce k (m z) V (z,β)+
      (⟪m z,(V k (z,β)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,β)).fst,0))) O →
    (∀ θ ∈ Icc 0 p, MeanSourceTimeInputs T μ H R k n t m V θ) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (F z).fst) (t,x))
      (meanProfileTimeBudget k n H*μ^3) (2*(2*R)) ∧
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => (F z).snd) (t,x))
      (meanProfileTimeBudget k n H*μ^3) (2*(2*R)) := by
  intro S O d hF hm reg eq lo
  let G := meanProfileIntegrandWithin S k m V
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have os := closedMeanSource_eq_integrand_average hp.le hT (by omega : 1 ≤ k) hF.continuousOn hm reg eq
  have hG : ContDiffOn ℝ ∞ G (S ×ˢ univ) := meanProfileIntegrandWithin_contDiffOn hS (by omega) hm reg
  let B := meanProfileTimeBudget k n H*μ^3
  let ρ := 2*(2*R)
  have hB : 0 ≤ B := by
    have h := (profileFastProduct_positive_time n hn (zero_le_one.trans hH)).1
    dsimp only [B,meanProfileTimeBudget]; positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have g (θ : ℝ) (hθ : θ ∈ Icc 0 p) := meanProfileIntegrand_positive_time k n hk hn hH hT hR hμ hμ₁ t θ m V hm reg (lo θ hθ)
  have part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : SoundState →L[ℝ] E)
      (jets : ∀ θ ∈ Icc 0 p, SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => L (G (z,θ))) (t,x)) B ρ) :
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S d (fun z => L (F z)) (t,x)) B ρ := by
    let A (z : SpaceTime) := averageOf p (fun β => L (G (z,β)))
    let N := -ContinuousLinearMap.id ℝ E
    have hg := L.contDiff.comp_contDiffOn hG
    have ha : ContDiffOn ℝ ∞ A S := (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) hS hp.le hg).const_smul p⁻¹
    have form : EqOn (fun z => L (F z)) (N ∘ A) S := by
      intro z hz
      have co : Continuous (fun β : ℝ => G (z,β)) := continuousOn_univ.mp
        (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun β _ => ⟨hz,mem_univ β⟩))
      change L (F z) = -averageOf p (fun β => L (G (z,β)))
      rw [os hz,map_neg]
      change -(L (p⁻¹ • ∫ β in (0:ℝ)..p, G (z,β))) = -(p⁻¹ • ∫ β in (0:ℝ)..p, L (G (z,β)))
      rw [map_smul,L.intervalIntegral_comp_comm (co.intervalIntegrable 0 p)]
    have read (x : Space) : orderedDerivativeWithin S d (fun z => L (F z)) (t,x) = -orderedDerivativeWithin S d A (t,x) := by
      have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
      exact (orderedDerivativeWithin_congr_eqOn form d here).trans (orderedDerivativeWithin_map hS ha N d here)
    have smooth : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S d A (t,x)) :=
      contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hS ha d).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have av := closedWord_angleAverage_spatial_grade hT hp hB hρ d t hg jets
    simp_rw [read]
    exact av.neg smooth
  exact ⟨part (fst ℝ Space ℝ) (fun β h => (g β h).1),part (snd ℝ Space ℝ) (fun β h => (g β h).2)⟩

end ChaplyginBlowup.Seed
