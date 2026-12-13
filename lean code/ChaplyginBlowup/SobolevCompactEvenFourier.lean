import ChaplyginBlowup.SobolevCompactEllipticPower
import ChaplyginBlowup.SobolevData
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! The Plancherel profile of the physical elliptic power has the exact
Sobolev weight used in Theorem 1.1, including the factor 2π. -/

noncomputable section

open MeasureTheory FourierTransform Laplacian
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Laplacian

namespace ChaplyginBlowup.Sobolev

open Acoustic

def schwartzEllipticPower : ℕ → 𝓢(Space,ℂ) → 𝓢(Space,ℂ)
  | 0,f => f
  | n+1,f => schwartzEllipticPower n f - Δ (schwartzEllipticPower n f)

private theorem fourier_sub_laplacian_at (f : 𝓢(Space,ℂ)) (ξ : Space) :
    (𝓕 (f-Δ f)) ξ = (1+‖(2*Real.pi) • ξ‖^2) • (𝓕 f) ξ := by
  have hf : (fun x : Space => ‖x‖^2).HasTemperateGrowth := by fun_prop
  have hG : (𝓕 (Δ f)) ξ = (-(2*Real.pi)^2 : ℝ) • (‖ξ‖^2 • (𝓕 f) ξ) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM,FourierTransform.fourier_smul,
      SchwartzMap.fourierMultiplierCLM_apply,FourierTransform.fourier_fourierInv_eq]
    change ((-(2*Real.pi)^2 : ℝ) : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : Space => ‖x‖^2) (𝓕 f) ξ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hf]
    rfl
  change (fourierCLM ℂ 𝓢(Space,ℂ) (f-Δ f)) ξ = _
  rw [map_sub,SchwartzMap.sub_apply]
  change (𝓕 f) ξ - (𝓕 (Δ f)) ξ = _
  rw [hG,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),mul_pow]
  module

theorem fourier_schwartzEllipticPower_at (n : ℕ) (f : 𝓢(Space,ℂ)) (ξ : Space) :
    (𝓕 (schwartzEllipticPower n f)) ξ = weight (2*(n:ℝ)) ξ • (𝓕 f) ξ := by
  have hW (k : ℕ) : weight (2*(k:ℝ)) ξ = (1+‖(2*Real.pi) • ξ‖^2)^k := by
    unfold weight
    rw [show (2*(k:ℝ))/2 = k by ring,Real.rpow_natCast]
  simp only [hW]
  induction n with
  | zero => simp [schwartzEllipticPower]
  | succ n hn =>
    rw [schwartzEllipticPower,fourier_sub_laplacian_at,hn,smul_smul,
      ← pow_succ' (1+‖(2*Real.pi) • ξ‖^2) n]

theorem schwartzEllipticPower_ae_weightedTransform (n : ℕ) (f : 𝓢(Space,ℂ)) :
    IsWeightedTransform (2*(n:ℝ)) (f.toLp 2 volume) (𝓕 ((schwartzEllipticPower n f).toLp 2 volume)) := by
  unfold IsWeightedTransform
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (schwartzEllipticPower n f)).coeFn_toLp 2 volume,
    (𝓕 f).coeFn_toLp 2 volume] with ξ hΦ hf
  rw [hΦ,hf]
  exact fourier_schwartzEllipticPower_at n f ξ

theorem schwartzEllipticPower_representation (n : ℕ)
    {f : SpaceTime → ℂ} (t : ℝ) {g : 𝓢(Space,ℂ)} (hg : ∀ x, g x = f (t,x)) :
    ∀ x, schwartzEllipticPower n g x = spatialEllipticPower n f (t,x) := by
  induction n with
  | zero => exact hg
  | succ n hn =>
    intro x
    have h : (schwartzEllipticPower n g : Space → ℂ) = fun y => spatialEllipticPower n f (t,y) := funext hn
    simp only [schwartzEllipticPower,spatialEllipticPower,SchwartzMap.sub_apply,
      SchwartzMap.laplacian_apply,spatialLaplacian,Pi.sub_apply,hn,h]

end ChaplyginBlowup.Sobolev
