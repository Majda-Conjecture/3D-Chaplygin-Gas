import ChaplyginBlowup.HomogeneousAgmonFourierSplit
import ChaplyginBlowup.HomogeneousFourierWordNorm
import ChaplyginBlowup.CompactSmoothL2Jets
import Mathlib.Analysis.Real.Pi.Bounds

/-! The physical homogeneous Agmon estimate for the actual compact smooth
field, from Fourier inversion and the two frequency integrals. -/

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped ContDiff Distributions SchwartzMap FourierTransform

namespace ChaplyginBlowup.Sobolev

private theorem compactSmooth_fourierInv_norm_le (f : 𝓢(Space, ℂ)) (x : Space) :
    ‖f x‖ ≤ ∫ ξ, ‖(𝓕 f) ξ‖ := by
  have he : f x = 𝓕⁻ ((𝓕 f : 𝓢(Space, ℂ)) : Space → ℂ) x := by
    rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  rw [he, Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Eventually.of_forall fun ξ => Circle.norm_smul _ _))

set_option maxHeartbeats 9000000 in
/-- The two factors are the physical first and second ordered spatial arrays.
The constant is independent of the support of the field. -/
theorem compactSmooth_homogeneousAgmon (f : SpatialTest ℂ) (x : Space) :
    ‖f x‖ ≤ 2 * Real.sqrt agmonSphereCost *
      Real.sqrt (Real.sqrt (∑ I : Fin 1 → Fin 3,
        ‖spatialTestL2 (spatialTestJet f (List.ofFn (fun j => axis (I j))))‖^2) *
        Real.sqrt (∑ I : Fin 2 → Fin 3,
          ‖spatialTestL2 (spatialTestJet f (List.ofFn (fun j => axis (I j))))‖^2)) := by
  let g : 𝓢(Space, ℂ) := f.hasCompactSupport.toSchwartzMap f.contDiff
  let U (l : List Space) := spatialTestL2 (spatialTestJet f l)
  let A (k : ℕ) := ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j)))‖^2
  let F : Space → ℂ := ((𝓕 g : 𝓢(Space, ℂ)) : Space → ℂ)
  have hL : U [] = g.toLp 2 volume := Lp.ext
    ((spatialTestL2_ae f).trans (g.coeFn_toLp 2 volume).symm)
  have hF : ((𝓕 (U []) : SpatialL2) : Space → ℂ) =ᵐ[volume] F := by
    rw [hL, SchwartzMap.toLp_fourier_eq]
    exact (𝓕 g).coeFn_toLp 2 volume
  have hK (k : ℕ) : MemLp (fun ξ => ‖ξ‖^k*‖F ξ‖) 2 volume ∧
      lpNorm (fun ξ => ‖ξ‖^k*‖F ξ‖) 2 volume ≤ Real.sqrt (A k) := by
    let m (ξ : Space) := ‖ξ‖^k*‖F ξ‖
    let q (ξ : Space) := ‖ξ‖^k*‖(𝓕 (U [])) ξ‖
    have hEq : q =ᵐ[volume] m :=
      hF.mono fun ξ hξ => congrArg (fun y : ℂ => ‖ξ‖^k*‖y‖) hξ
    obtain ⟨hq, he⟩ := fourier_homogeneous_wordNorm k U
      (fun l e _ => spatialTestJet_hasWeakDerivative f l e)
    have hm : MemLp m 2 volume := hq.ae_eq hEq
    have ha : 1 ≤ (2*Real.pi)^k := one_le_pow₀ (by linarith only [Real.pi_gt_three])
    have hN : 0 ≤ lpNorm q 2 volume := lpNorm_nonneg
    have hM : 0 ≤ (2*Real.pi)^k*lpNorm q 2 volume := mul_nonneg (zero_le_one.trans ha) hN
    have hs : (2*Real.pi)^k*lpNorm q 2 volume = Real.sqrt (A k) :=
      (Real.sqrt_sq hM).symm.trans (congrArg Real.sqrt he)
    refine ⟨hm, ?_⟩
    calc
      lpNorm m 2 volume = lpNorm q 2 volume := by
        rw [← toReal_eLpNorm hm.1,← toReal_eLpNorm hq.1,eLpNorm_congr_ae hEq]
      _ ≤ _ := hs ▸ (le_mul_of_one_le_left hN ha)
  obtain ⟨h1, hA⟩ := hK 1
  obtain ⟨h2, hB⟩ := hK 2
  simp only [pow_one] at h1 hA
  have hBound := (agmon_fourierSplit_optimized (𝓕 g).continuous.aestronglyMeasurable h1 h2).2
  change ‖g x‖ ≤ 2*Real.sqrt agmonSphereCost*Real.sqrt (Real.sqrt (A 1)*Real.sqrt (A 2))
  exact (compactSmooth_fourierInv_norm_le g x).trans (hBound.trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul hA hB lpNorm_nonneg (Real.sqrt_nonneg _)))
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))


theorem compactSmooth_real_homogeneousAgmon (f : SpatialTest ℝ) (x : Space) :
    ‖f x‖ ≤ 2 * Real.sqrt agmonSphereCost *
      Real.sqrt (Real.sqrt (∑ I : Fin 1 → Fin 3,
        ‖spatialTestL2 (spatialTestJet f (List.ofFn (fun j => axis (I j))))‖^2) *
        Real.sqrt (∑ I : Fin 2 → Fin 3,
          ‖spatialTestL2 (spatialTestJet f (List.ofFn (fun j => axis (I j))))‖^2)) := by
  let g : SpatialTest ℂ := TestFunction.postcompCLM Complex.ofRealCLM f
  have hJet (l : List Space) : orderedDerivative l (g : Space → ℂ) =
      Complex.ofRealCLM ∘ orderedDerivative l (f : Space → ℝ) := by
    funext y
    exact orderedDerivative_map isOpen_univ l Complex.ofRealCLM f.contDiff.contDiffOn (mem_univ y)
  have hNorm (l : List Space) : ‖spatialTestL2 (spatialTestJet g l)‖^2 =
      ‖spatialTestL2 (spatialTestJet f l)‖^2 := by
    rw [spatialTestJet_norm_sq, spatialTestJet_norm_sq, hJet]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  have he : ‖g x‖ = ‖f x‖ := Complex.norm_real (f x)
  simpa only [he,hNorm] using compactSmooth_homogeneousAgmon g x

end ChaplyginBlowup.Sobolev
