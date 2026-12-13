import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.AcousticVelocityCoefficientNorms
import ChaplyginBlowup.AcousticFeedbackPerturbation
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.SmoothBilinearSobolev

/-! The three physical matrix coefficients multiplying fields in the equation for Dz. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

inductive CorrectedVelocityMatrix where
  | transposeJacobian
  | weightDrift
  | massResidual

def CorrectedVelocityMatrix.field (k : CorrectedVelocityMatrix) (a R : ℝ)
    (v : SpaceTime → Space) (γ : SpaceTime → ℝ) (y : SpaceTime) : Space →L[ℝ] Space :=
  match k with
  | .transposeJacobian => (velocityJacobian v y).adjoint
  | .weightDrift => velocityJacobian v y-⟪v y,conjugatingLogGradient a R y.2⟫ • 1
  | .massResidual => velocityJacobian v y-γ y • 1

private theorem coefficient_sub_scalar {F : Space → Space →L[ℝ] Space}
    {f : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hf : ContDiff ℝ ∞ f) (l : List Space)
    {D₀ D₁ : ℝ}
    (hM : MemLp (orderedDerivative l F) 2 (volume : Measure Space))
    (hD : lpNorm (orderedDerivative l F) 2 volume ≤ D₀)
    (hS : MemLp (orderedDerivative l f) 2 (volume : Measure Space))
    (hL : lpNorm (orderedDerivative l f) 2 volume ≤ D₁) :
    let S := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)
    let g (x : Space) := F x-S (f x)
    ContDiff ℝ ∞ g ∧ MemLp (orderedDerivative l g) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l g) 2 volume ≤ D₀+‖S‖*D₁ := by
  intro S g
  have hs := orderedDerivative_linearLp S hf l hS
  have he : orderedDerivative l g = orderedDerivative l F-orderedDerivative l (S ∘ f) :=
    funext fun x => orderedDerivative_sub isOpen_univ l hF.contDiffOn
      (S.contDiff.comp hf).contDiffOn (mem_univ x)
  refine ⟨hF.sub (S.contDiff.comp hf),?_⟩
  rw [he]
  exact ⟨hM.sub hs.1,(lpNorm_sub_le hM (by norm_num)).trans (add_le_add hD
    (hs.2.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))))⟩

set_option maxHeartbeats 3900000 in
/-- The matrix derivatives through order j have one high physical background norm. -/
theorem exists_correctedMaterial_matrix_word_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R : ℝ}, 0 < R → ∀ {T : ℝ} (j : ℕ)
    (v : SpaceTime → Space) (c γ : SpaceTime → ℝ)
    (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (j+2) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (j+1) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B := weightedInverseBackgroundSobolevNorm j U G E
    let w := |a| *(max 1 (R⁻¹))^(j+1)*(2:ℝ)^((j+1)^2)
    ∀ (t : Icc (0:ℝ) T) (k : CorrectedVelocityMatrix),
      let F (x : Space) := k.field a R v γ (t,x)
      ContDiff ℝ ∞ F ∧ ∀ i : List (Fin 3), i.length ≤ j →
        let h := orderedDerivative (i.map axis) (spatialOperatorEntries ∘ F)
        MemLp h 2 (volume : Measure Space) ∧ lpNorm h 2 volume ≤
          C*(1+(2:ℝ)^j*w)*((3:ℝ)^(j+1)*B) := by
  let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  let J : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let I := (innerSL ℝ (E := Space)).flip
  let C := 1+‖J‖+‖S‖+‖S‖*‖I‖
  let D := (1+‖spatialOperatorEntries‖)*C
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨D,by dsimp only [D]; positivity,?_⟩
  intro a R hR T j v c γ U G E hU hG hU₀ hG₀ hv hc hγ B w t k
  let N := (3:ℝ)^(j+1)*B
  let Z := (2:ℝ)^j*w
  have hbg := pressureBackground_derivative_norms_of_SobolevTrace j U G E hU hG hU₀ hG₀ hv hc hγ
  have hB : 0 ≤ B := zero_le_one.trans hbg.1
  have hN : 0 ≤ N := mul_nonneg (by positivity) hB
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  let A (x : Space) := velocityJacobian v (t,x)
  let V (x : Space) := v (t,x)
  let g := conjugatingLogGradient a R
  let d (x : Space) := I (g x) (V x)
  have hJc : ContDiff ℝ ∞ A := (hv t).fderiv_right (by simp)
  have hgc := conjugatingLogGradient_contDiff a hR
  have hdc : ContDiff ℝ ∞ d := (I.contDiff.comp hgc).clm_apply (hv t)
  have hF : ContDiff ℝ ∞ (fun x : Space => k.field a R v γ (t,x)) := by
    cases k with
    | transposeJacobian => exact J.contDiff.comp hJc
    | weightDrift => exact hJc.sub (S.contDiff.comp hdc)
    | massResidual => exact hJc.sub (S.contDiff.comp (hγ t))
  refine ⟨hF,?_⟩
  intro i hi h
  let l := i.map axis
  have hV (q : List (Fin 3)) (hq : q.length ≤ j) :
      MemLp (orderedDerivative (q.map axis) V) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (q.map axis) V) 2 volume ≤ N := by
    obtain ⟨hm,hn⟩ := (hbg.2 t).1 q.length (hq.trans (Nat.le_succ _))
    have hh := orderedCoordinate_norm_le_iterated (hv t) q hm
    exact ⟨hh.1,hh.2.trans hn⟩
  obtain ⟨hm,hn⟩ := (hbg.2 t).1 (i.length+1) (Nat.succ_le_succ hi)
  have hJac := lpNorm_velocityJacobian_coordinate_le (hv t) i hm
  have hJN : lpNorm (orderedDerivative l A) 2 volume ≤ N := hJac.2.trans hn
  let F (x : Space) := k.field a R v γ (t,x)
  have hRaw : MemLp (orderedDerivative l F) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l F) 2 volume ≤ C*(1+Z)*N := by
    have hC₁ : 1 ≤ C := by dsimp only [C]; linarith only [norm_nonneg J,norm_nonneg S,mul_nonneg (norm_nonneg S) (norm_nonneg I)]
    have hJle : ‖J‖ ≤ C := by dsimp only [C]; linarith only [norm_nonneg S,mul_nonneg (norm_nonneg S) (norm_nonneg I)]
    have hZ₁ : 1 ≤ 1+Z := le_add_of_nonneg_right hZ
    have hCZ := le_mul_of_one_le_right hC.le hZ₁
    cases k with
    | transposeJacobian =>
      have hj := orderedDerivative_linearLp J hJc l hJac.1
      exact ⟨hj.1,hj.2.trans (mul_le_mul (hJle.trans hCZ) hJN (lpNorm_nonneg) (by positivity))⟩
    | weightDrift =>
      have hD := orderedDerivative_boundedSmooth_product I hgc (hv t)
        (norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR (n := j)) hV i hi
      have hDr : lpNorm (orderedDerivative l d) 2 volume ≤ (Z*‖I‖)*N := hD.2.trans (by
        dsimp only [Z]
        have hx := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
        calc
          _ ≤ (2:ℝ)^j*(‖I‖*w)*N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
            (mul_nonneg (norm_nonneg I) hw)) hN
          _ = _ := by ring)
      have hh := coefficient_sub_scalar hJc hdc l hJac.1 hJN hD.1 hDr
      have hSC : ‖S‖*‖I‖ ≤ C := by dsimp only [C]; linarith only [norm_nonneg J,norm_nonneg S]
      refine ⟨hh.2.1,hh.2.2.trans ?_⟩
      change N+‖S‖*((Z*‖I‖)*N) ≤ C*(1+Z)*N
      calc
        _ = (1+(‖S‖*‖I‖)*Z)*N := by ring
        _ ≤ (C+C*Z)*N := mul_le_mul_of_nonneg_right
          (add_le_add hC₁ (mul_le_mul_of_nonneg_right hSC hZ)) hN
        _ = _ := by ring
    | massResidual =>
      obtain ⟨hg,hgn⟩ := (hbg.2 t).2.2 i.length hi
      have hres := orderedCoordinate_norm_le_iterated (hγ t) i hg
      have hr : lpNorm (orderedDerivative l (fun x => γ (t,x))) 2 volume ≤ N :=
        hres.2.trans (hgn.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) hB))
      have hh := coefficient_sub_scalar hJc (hγ t) l hJac.1 hJN hres.1 hr
      have hs : 1+‖S‖ ≤ C := by dsimp only [C]; linarith only [norm_nonneg J,mul_nonneg (norm_nonneg S) (norm_nonneg I)]
      exact ⟨hh.2.1,hh.2.2.trans ((by ring : N+‖S‖*N = (1+‖S‖)*N).le.trans
        (mul_le_mul_of_nonneg_right (hs.trans hCZ) hN))⟩
  have he := orderedDerivative_linearLp spatialOperatorEntries hF l hRaw.1
  refine ⟨he.1,he.2.trans ((mul_le_mul_of_nonneg_left hRaw.2 (norm_nonneg _)).trans ?_)⟩
  calc
    _ ≤ (1+‖spatialOperatorEntries‖)*(C*(1+Z)*N) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ = _ := by dsimp only [D,N,Z]; ring

end ChaplyginBlowup.Acoustic
