import ChaplyginBlowup.ManuscriptNewtonGeometryVariationBounds
import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope
import ChaplyginBlowup.AcousticFluxDerivatives

/-! Bound the change in all six radial quantities by the physical
correction and its actual first derivatives. -/

noncomputable section

open Set Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

private theorem norm_fderiv_spatialSlice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {z : SpaceTime} (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun y => f (z.1,y)) z.2‖ ≤ ‖fderiv ℝ f z‖ := by
  have hd : fderiv ℝ (fun y => f (z.1,y)) z.2 = (fderiv ℝ f z).comp (inr ℝ ℝ Space) :=
    (hf.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  rw [hd]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro w
  change ‖fderiv ℝ f z (0,w)‖ ≤ ‖fderiv ℝ f z‖*‖w‖
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg w)] using
    (fderiv ℝ f z).le_opNorm (0,w)

set_option maxHeartbeats 9000000 in
theorem weighted_relativeMassResidual_add_sub_le
    {c s : SpaceTime → ℝ} {v w : SpaceTime → Space} {z : SpaceTime} {a R d V K δ : ℝ}
    (hc : DifferentiableAt ℝ c z) (hs : DifferentiableAt ℝ s z)
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hd : 0 < d) (hBase : d ≤ c z) (hTrial : d ≤ (c+s) z)
    (hV : ‖v z‖ ≤ V) (hVtrial : ‖(v+w) z‖ ≤ V) (hK : ‖fderiv ℝ c z‖ ≤ K) (hδ : 0 ≤ δ) :
    let χ := conjugatingWeight a R z.2
    χ*|s z| ≤ δ → χ*‖w z‖ ≤ δ →
    χ*‖fderiv ℝ s z‖ ≤ δ → χ*‖fderiv ℝ w z‖ ≤ δ →
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
    let Γ := relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z
    χ*|Γ-γ| ≤ (3+(1+V+K)/d+K*(1+V)/d^2)*δ := by
  intro χ hS hW hDs hDw γ Γ
  have hχ : 0 < χ := conjugatingWeight_pos a R z.2
  have hV₀ := (norm_nonneg _).trans hV
  have hK₀ := (norm_nonneg _).trans hK
  have hDmat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SpaceTime →L[ℝ] E)
      (U : Space) (hU : ‖U‖ ≤ V) : ‖F (1,U)‖ ≤ ‖F‖*(1+V) := by
    exact (F.le_opNorm (1,U)).trans (mul_le_mul_of_nonneg_left (by
      rw [Prod.norm_def,norm_one]
      exact max_le (by linarith) (by linarith)) (norm_nonneg _))
  have hDiv : χ*|spatialDivergence w z| ≤ 3*δ := by
    have hD : |spatialDivergence w z| ≤ 3*‖fderiv ℝ w z‖ := by
      change ‖divergence (fun x => w (z.1,x)) z.2‖ ≤ _
      refine (divergence_spatial_bound hw).trans ?_
      calc
        _ ≤ ∑ _i : Fin 3, ‖fderiv ℝ w z‖ := Finset.sum_le_sum fun i _ => by
          have hAxis : ‖(axis i : Space)‖ = 1 := by simp [axis,PiLp.norm_single]
          simpa only [Prod.norm_def,norm_zero,hAxis,max_eq_right zero_le_one,mul_one] using
            (fderiv ℝ w z).le_opNorm (0,axis i)
        _ = _ := by simp [Finset.sum_const]
    calc
      _ ≤ χ*(3*‖fderiv ℝ w z‖) := mul_le_mul_of_nonneg_left hD hχ.le
      _ = 3*(χ*‖fderiv ℝ w z‖) := by ring
      _ ≤ _ := by gcongr
  let H := 3+(1+V+K)/d+K*(1+V)/d^2
  have hTerm₁ : χ*|materialDerivative (v+w) s z| ≤ (1+V)*δ := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ χ*(‖fderiv ℝ s z‖*(1+V)) :=
        mul_le_mul_of_nonneg_left (hDmat (fderiv ℝ s z) ((v+w) z) hVtrial) hχ.le
      _ = (1+V)*(χ*‖fderiv ℝ s z‖) := by ring
      _ ≤ _ := by gcongr
  have hTerm₂ : |materialDerivative v c z| ≤ K*(1+V) := by
    rw [← Real.norm_eq_abs]
    exact (hDmat (fderiv ℝ c z) (v z) hV).trans (by gcongr)
  have hγ : χ*|Γ-γ| ≤ H*δ := by
    calc
      _ ≤ χ*(|spatialDivergence w z|+
          (|materialDerivative (v+w) s z|+‖fderiv ℝ c z‖*‖w z‖)/d+
          |s z| * |materialDerivative v c z|/d^2) :=
        mul_le_mul_of_nonneg_left (abs_relativeMassResidual_invSound_add_sub_le hd hc hs hv hw hBase hTrial) hχ.le
      _ = χ*|spatialDivergence w z|+(χ*|materialDerivative (v+w) s z|+
          ‖fderiv ℝ c z‖*(χ*‖w z‖))/d+(χ*|s z|)*|materialDerivative v c z|/d^2 := by ring
      _ ≤ 3*δ+((1+V)*δ+K*δ)/d+δ*(K*(1+V))/d^2 := by
        gcongr
      _ = H*δ := by dsimp only [H]; ring
  exact hγ

set_option maxHeartbeats 13000000 in
theorem weighted_newtonFirstOrderCoefficients_add_sub_le
    {c s : SpaceTime → ℝ} {v w : SpaceTime → Space} {z : SpaceTime} {a R d V K δ : ℝ}
    (hc : DifferentiableAt ℝ c z) (hs : DifferentiableAt ℝ s z)
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hd : 0 < d) (hBase : d ≤ c z) (hTrial : d ≤ (c+s) z)
    (hV : ‖v z‖ ≤ V) (hVtrial : ‖(v+w) z‖ ≤ V) (hK : ‖fderiv ℝ c z‖ ≤ K) (hδ : 0 ≤ δ) :
    let χ := conjugatingWeight a R z.2
    χ*|s z| ≤ δ → χ*‖w z‖ ≤ δ →
    χ*‖fderiv ℝ s z‖ ≤ δ → χ*‖fderiv ℝ w z‖ ≤ δ →
    χ*‖newtonFirstOrderCoefficients (c+s) (v+w) z-newtonFirstOrderCoefficients c v z‖ ≤
      (5+(1+V+K)/d+K*(1+V)/d^2)*δ := by
  intro χ hS hW hDs hDw
  have hχ : 0 < χ := conjugatingWeight_pos a R z.2
  have hV₀ := (norm_nonneg _).trans hV
  have hK₀ := (norm_nonneg _).trans hK
  have hDt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SpaceTime →L[ℝ] E) :
      ‖F (1,0)‖ ≤ ‖F‖ := by simpa using F.le_opNorm (1,0)
  let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
  let Γ := relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z
  let H := 3+(1+V+K)/d+K*(1+V)/d^2
  have hγ : χ*|Γ-γ| ≤ H*δ :=
    weighted_relativeMassResidual_add_sub_le hc hs hv hw hd hBase hTrial
      hV hVtrial hK hδ hS hW hDs hDw
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let P := newtonFirstOrderCoefficients (c+s) (v+w) z-newtonFirstOrderCoefficients c v z
  have hCₜ : timePartial (c+s) z = timePartial c z+timePartial s z := by
    unfold timePartial
    rw [(hc.hasFDerivAt.add hs.hasFDerivAt).fderiv,add_apply]
  have hVₜ : fderiv ℝ (v+w) z (1,0) = fderiv ℝ v z (1,0)+fderiv ℝ w z (1,0) := by
    rw [(hv.hasFDerivAt.add hw.hasFDerivAt).fderiv,add_apply]
  have hCx : fderiv ℝ (fun y => (c+s) (z.1,y)) z.2 =
      fderiv ℝ (fun y => c (z.1,y)) z.2+fderiv ℝ (fun y => s (z.1,y)) z.2 := by
    exact ((hc.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).differentiableAt.hasFDerivAt.add
      ((hs.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).differentiableAt.hasFDerivAt)).fderiv
  have hVx : velocityJacobian (v+w) z = velocityJacobian v z+velocityJacobian w z := by
    exact ((hv.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).differentiableAt.hasFDerivAt.add
      ((hw.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).differentiableAt.hasFDerivAt)).fderiv
  have hAmp : 0 ≤ (2+H)*δ := by positivity
  have hBound₁ : δ ≤ (2+H)*δ := by nlinarith only [mul_nonneg hH hδ,hδ]
  have hBound₂ : H*δ ≤ (2+H)*δ := by nlinarith only [hδ]
  have hNormAdd {E : Type} [NormedAddCommGroup E] (x y : E) :
      |‖x+y‖-‖x‖| ≤ ‖y‖ := by simpa using abs_norm_sub_norm_le (x+y) x
  have h₀ : χ*|P 0| ≤ δ := by
    change χ * abs (abs (timePartial (c+s) z)-abs (timePartial c z)) ≤ δ
    rw [hCₜ]
    rw [← Real.norm_eq_abs (timePartial c z+timePartial s z),← Real.norm_eq_abs (timePartial c z)]
    exact (mul_le_mul_of_nonneg_left (hNormAdd _ _) hχ.le).trans
      ((mul_le_mul_of_nonneg_left (hDt (fderiv ℝ s z)) hχ.le).trans hDs)
  have h₁ : χ*|P 1| ≤ δ := by
    change χ*|‖fderiv ℝ (v+w) z (1,0)‖-‖fderiv ℝ v z (1,0)‖| ≤ δ
    rw [hVₜ]
    exact (mul_le_mul_of_nonneg_left (hNormAdd _ _) hχ.le).trans
      ((mul_le_mul_of_nonneg_left (hDt (fderiv ℝ w z)) hχ.le).trans hDw)
  have h₂ : χ*|P 2| ≤ δ := by
    change χ*|‖fderiv ℝ (fun y => (c+s) (z.1,y)) z.2‖-‖fderiv ℝ (fun y => c (z.1,y)) z.2‖| ≤ δ
    rw [hCx]
    exact (mul_le_mul_of_nonneg_left (hNormAdd _ _) hχ.le).trans
      ((mul_le_mul_of_nonneg_left (norm_fderiv_spatialSlice_le hs) hχ.le).trans hDs)
  have h₃ : χ*|P 3| ≤ δ := by
    change χ*|‖velocityJacobian (v+w) z‖-‖velocityJacobian v z‖| ≤ δ
    rw [hVx]
    exact (mul_le_mul_of_nonneg_left (hNormAdd _ _) hχ.le).trans
      ((mul_le_mul_of_nonneg_left (norm_fderiv_spatialSlice_le hw) hχ.le).trans hDw)
  have h₄ : χ*|P 4| ≤ H*δ := by
    change χ * abs (abs Γ-abs γ) ≤ H*δ
    have hh : abs (abs Γ-abs γ) ≤ |Γ-γ| := by
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le Γ γ
    exact (mul_le_mul_of_nonneg_left hh hχ.le).trans hγ
  have h₅ : χ*|P 5| ≤ (2+H)*δ := by
    have hh : P 5 = 2*P 3+P 4 := by simp [P,newtonFirstOrderCoefficients]; ring
    rw [hh]
    calc
      _ ≤ χ*(|2*P 3|+|P 4|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hχ.le
      _ = 2*(χ*|P 3|)+χ*|P 4| := by rw [abs_mul,abs_of_nonneg zero_le_two]; ring
      _ ≤ 2*δ+H*δ := add_le_add (by gcongr) h₄
      _ = _ := by ring
  have hPoint (i : Fin 6) : χ*|P i| ≤ (2+H)*δ := by
    fin_cases i
    · exact h₀.trans hBound₁
    · exact h₁.trans hBound₁
    · exact h₂.trans hBound₁
    · exact h₃.trans hBound₁
    · exact h₄.trans hBound₂
    · exact h₅
  have hP : ‖P‖ ≤ (2+H)*δ/χ :=
    (pi_norm_le_iff_of_nonneg (div_nonneg hAmp hχ.le)).mpr fun i => by
      rw [Real.norm_eq_abs,le_div_iff₀ hχ,mul_comm]
      exact hPoint i
  change χ*‖P‖ ≤ _
  calc
    _ ≤ χ*((2+H)*δ/χ) := mul_le_mul_of_nonneg_left hP hχ.le
    _ = (2+H)*δ := by field_simp
    _ = _ := by dsimp only [H]; ring

end ChaplyginBlowup.Acoustic
