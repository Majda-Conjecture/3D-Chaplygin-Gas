import ChaplyginBlowup.SeedNormalGevreyOnPreparedFlow
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! The uniform annulus and the supremum bounds apply to the very same
phase normal as the L² estimate, including both time endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 14000000 in
theorem exists_seedNormal_uniformBounds {L M R τ₀ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hR : 0 < R) (hτ₀ : 0 ≤ τ₀) :
    ∃ B Q P : ℝ, 0 ≤ B ∧ 0 < Q ∧ 1 ≤ P ∧
      ∀ {T μ Rₖ : ℝ} (hT : 0 < T), 0 ≤ μ → μ*T ≤ τ₀ →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (w : Flow) (Z : Word → Trace T Cᵇ) (X m : SpaceTime → Space),
          (∀ (t : I) x, w.v t x = (Z [] t x).snd) →
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ t : I, SpatialGevreySup (Z [] t : Space → AcousticFibre) (L*μ) R ∧
            SpatialGevreyL2 (Z [] t : Space → AcousticFibre) (M*μ) R) →
          ContDiffOn ℝ ∞ (Function.uncurry w.v) S → ContDiffOn ℝ ∞ m S →
          SeedNormalGeometry T w X m →
          (∀ t ∈ I, ∀ x, Rₖ < ‖x‖ → w.v t x = 0) →
          (∀ t : I, SpatialGevreySup (fun x => m (t,x)) B Q) ∧
          ∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P := by
  obtain ⟨C,D,hC,hD,hEstimate⟩ := exists_seedNormal_uniformGevrey hL hM hR hτ₀
  obtain ⟨E,hE,hSob⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let π := WithLp.sndL 2 ℝ ℝ Space
  let d := 12*R*(‖π‖*L)
  let q := Real.exp (d*τ₀)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hq : 1 ≤ q := Real.one_le_exp_iff.mpr (mul_nonneg hd hτ₀)
  let B := ‖axis (0:Fin 3)‖+E*(1+8*D+(4*D)^2*4)*C
  refine ⟨B,4*D,q^2,by dsimp only [B]; positivity,by positivity,one_le_pow₀ hq,?_⟩
  intro T μ Rₖ hT hμ hSlow I S w Z X m hwZ hZ hBud hv hm hGeo hOff
  have hG := hEstimate (Rₖ := Rₖ) hT hμ hSlow w Z X m hwZ hZ hBud hv hm hGeo hOff
  have hJ (z : SpaceTime) (hz : z ∈ S) : ‖fderiv ℝ (w.v z.1) z.2‖ ≤ d*μ := by
    let t : I := ⟨z.1,hz.1⟩
    have hEq : w.v z.1 = π ∘ (Z [] t : Space → AcousticFibre) := funext (hwZ t)
    have hZs := soundSpatialJets_contDiff _ (fun l x => hZ l t x) []
    have hs := π.contDiff.comp hZs
    have hS₀ := (hBud t).1.postcomp hZs π
    have h := (hS₀.of_fderiv hs (by positivity) hR.le) [] z.2
    rw [hEq]
    simp only [List.map_nil,orderedDerivative,List.length_nil,pow_zero,Nat.factorial_zero,
      Nat.cast_one,one_pow,mul_one] at h
    exact h.trans_eq (by dsimp only [d]; ring)
  constructor
  · intro t
    have hms : ContDiff ℝ ∞ (fun x => m (t,x)) :=
      contDiffOn_univ.mp (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have hmPert : ContDiff ℝ ∞ (fun x => m (t,x)-axis 0) := hms.sub contDiff_const
    have h := (hSob hC.le hD.le hmPert (hG t)).add_const hmPert (by positivity) (axis 0)
    have he : (fun x => axis 0+(m (t,x)-axis 0)) = fun x => m (t,x) := by
      funext x
      abel
    rw [he] at h
    exact h
  · intro z hz
    have hμt : μ*z.1 ≤ τ₀ := (mul_le_mul_of_nonneg_left hz.1.2 hμ).trans hSlow
    have hdt : d*μ*z.1 ≤ d*τ₀ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hμt hd
    obtain ⟨hLower,hUpper⟩ := hGeo.lengthLaw (B := d*μ) (mul_nonneg hd hμ) (fun t ht x => hJ (t,x) ⟨ht,mem_univ x⟩) z hz
    have hU : ‖m z‖ ≤ q := hUpper.trans (Real.exp_le_exp.mpr hdt)
    have hL : q⁻¹ ≤ ‖m z‖ := by
      rw [show q⁻¹ = Real.exp (-(d*τ₀)) from (Real.exp_neg _).symm]
      exact (Real.exp_le_exp.mpr (neg_le_neg hdt)).trans hLower
    exact ⟨by rw [← inv_pow]; exact pow_le_pow_left₀ (by dsimp only [q]; positivity) hL 2,
      pow_le_pow_left₀ (norm_nonneg _) hU 2⟩

end ChaplyginBlowup.Seed
