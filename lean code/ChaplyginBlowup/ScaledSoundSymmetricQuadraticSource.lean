import ChaplyginBlowup.WeightedSoundQuadraticProducts
import ChaplyginBlowup.ScaledSlabSobolevGraph

/-! The sum of the two ordered weighted products has exactly the
manuscript's symmetric quadratic source and its two-factor bound. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

/-- The actual ordered quadratic term with the log-weight correction. -/
def weightedSoundBilinearValue (a R : ℝ) (u v : Space → AcousticFibre) (x : Space) :
    AcousticFibre :=
  -(∑ i : Fin 3, (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (u x)
    (fderiv ℝ v x (axis i)-(conjugatingLogGradient a R x i) • v x))

set_option maxHeartbeats 3500000 in
theorem scaledSoundSource_add_of_weightedBilinear {T freq : ℝ} (hT : 0 ≤ T)
    (hf : 0 < freq) (a R : ℝ) (j : ℕ)
    (u v : Icc (0:ℝ) T → Space → AcousticFibre)
    (A B : ScaledSoundSourceSpace hT hf j)
    (hA : ∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT hf 1 j t A : Space → AcousticFibre) =ᵐ[volume]
      weightedSoundBilinearValue a R (u t) (v t))
    (hB : ∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT hf 1 j t B : Space → AcousticFibre) =ᵐ[volume]
      weightedSoundBilinearValue a R (v t) (u t))
    {D x y : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y) (hAl : ‖A‖ ≤ D*max x y) (hBl : ‖B‖ ≤ D*max y x) :
    ∃ S : ScaledSoundSourceSpace hT hf j,
      (∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT hf 1 j t S : Space → AcousticFibre) =ᵐ[volume]
        (fun z => weightedSoundBilinearValue a R (u t) (v t) z+
          weightedSoundBilinearValue a R (v t) (u t) z)) ∧
      ‖S‖ ≤ (2*D)*(x+y) := by
  refine ⟨A+B,?_,?_⟩
  · intro t
    rw [map_add]
    filter_upwards [Lp.coeFn_add
      (scaledSlabSobolevValue (K := AcousticFibre) hT hf 1 j t A)
      (scaledSlabSobolevValue (K := AcousticFibre) hT hf 1 j t B),hA t,hB t] with z hz hu hv
    exact hz.trans (congrArg₂ (·+·) hu hv)
  · rw [max_comm] at hBl
    have he : max x y ≤ x+y := max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx)
    calc
      ‖A+B‖ ≤ ‖A‖+‖B‖ := norm_add_le _ _
      _ ≤ D*max x y+D*max x y := add_le_add hAl hBl
      _ ≤ (2*D)*(x+y) := by
        rw [show D*max x y+D*max x y = (2*D)*max x y by ring]
        exact mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two hD)

theorem weightedSoundBilinearValue_self_eq_quadraticResidual (a R : ℝ)
    {w : SpaceTime → Space} {s : SpaceTime → ℝ} {p : SpaceTime}
    (hw : DifferentiableAt ℝ w p) (hs : DifferentiableAt ℝ s p) :
    let U (x : Space) := conjugatingWeight a R x • energyPairMap (s (p.1,x),w (p.1,x))
    let Q := soundQuadraticResidual w s p
    weightedSoundBilinearValue a R U U p.2 =
      conjugatingWeight a R p.2 • energyPairMap (Q.2,Q.1) := by
  intro U Q
  let H (z : SpaceTime) := conjugatingWeight a R z.2 • energyPairMap (s z,w z)
  have h : DifferentiableAt ℝ H p := by
    exact (((conjugatingWeight_contDiff a R).differentiable (by simp) p.2).comp p differentiableAt_snd).smul
      (energyPairMap.differentiableAt.comp p (hs.prodMk hw))
  have hDx (e : Space) : fderiv ℝ U p.2 e = fderiv ℝ H p (0,e) := by
    have hU := h.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact congrArg (fun L : Space →L[ℝ] AcousticFibre => L e) hU.fderiv
  rw [weightedSoundQuadraticResidual_eq_weightedProducts a R hw hs]
  unfold weightedSoundBilinearValue
  rw [Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hDx]

end ChaplyginBlowup.Acoustic
