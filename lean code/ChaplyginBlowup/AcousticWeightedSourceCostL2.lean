import ChaplyginBlowup.AcousticWeightedSourceCost

/-! Use the time-square-integrable bound on the scalar commutator
when estimating the ordinary source of the differentiated equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 13500000 in
theorem ordinary_weightedAcousticSourceCost_le_of_timeL2_commutator {T a R K X C P : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hX : 0 ≤ X) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (n : ℕ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U : List Space → Variables ℝ) (G : List Space → SpaceTime → ℝ) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let I := Ioo (0:ℝ) T
    let W := Fin (n+1) → Fin 3
    let w (i : W) := List.ofFn fun j => axis (i j)
    let H (i : W) (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
    let e (i : W) := ∑ d : Fin 3, vectorFluxDerivativeRemainder i d d c v U
    let S (i : W) := extendTime I (fun z => 2*γ z*(U (w i)).p z)
    let F (i : W) (z : SpaceTime) := conjugatingScalarSource (c z) ((U (w i)).p z) (v z)
      ((U (w i)).q z) (conjugatingLogGradient a R z.2)
    let r (i : W) := G (w i)+e i-S i-F i
    ∀ (A : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (D : W → ℝ → HilbertSpatialL2 ℝ)
      (d : W → TimeL2 T ℝ) (J : W → SpaceTime → Space),
    (∀ i, MemLp (H i) 2 μ ∧ lpNorm (H i) 2 μ ≤ 12*K) →
    (∀ i, MemLp (e i) 2 μ ∧ lpNorm (e i) 2 μ ≤ 6*K) →
    (∀ i, AEStronglyMeasurable (r i) μ) →
    (∀ i, MemLp (J i) 2 μ ∧ ordinaryNorm τ (J i) ≤ ENNReal.ofReal P) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      G (w i) (t,x) = A (w i) t x+
        weightedScalarOperator a R c γ v (t,x) ((U (w i)).p (t,x),(U (w i)).q (t,x))+
        D i t x) →
    (∀ i, ∀ᵐ t ∂τ, ‖D i t‖ ≤ ‖d i t‖) →
    (∀ i, ‖A (w i)‖ ≤ X) → (∀ i, ‖d i‖ ≤ C) →
    ordinaryNorm τ (componentNorm r)+ENNReal.ofReal massEstimateConstant*
        (ordinaryNorm τ (componentNorm J)+ordinaryNorm τ (componentNorm H)) ≤
      ENNReal.ofReal ((3:ℝ)^(n+1)*
        (Real.sqrt T*(X+6*K+C)+massEstimateConstant*(P+Real.sqrt T*(12*K)))) := by
  intro τ μ I W w H e S F r A D d J hH he hr hJ hG hD hA hd
  let L := Real.sqrt T*(X+6*K+C)
  let N := Real.sqrt T*(12*K)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hTime : ∀ᵐ t ∂τ, t ∈ I := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hR (i : W) : ordinaryNorm τ (r i) ≤ ENNReal.ofReal L := by
    let E := (he i).1.toLp (e i)
    let Q := productL2Slices (E := ℝ) (μ := τ) (ν := (volume : Measure Space))
    let y := Q E
    let Z := A (w i)+y
    have hy : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), e i (t,x) = y t x := by
      filter_upwards [Measure.ae_ae_of_ae_prod (he i).1.coeFn_toLp,productL2Slices_ae E]
        with t ht hs
      filter_upwards [ht,hs] with x hx hx'
      exact hx.symm.trans hx'.symm
    have hYn : ‖y‖ ≤ 6*K := by
      change ‖Q E‖ ≤ _
      rw [Q.norm_map,show E = (he i).1.toLp (e i) from rfl,Lp.norm_toLp,toReal_eLpNorm (he i).1.1]
      exact (he i).2
    have hSlice : ∀ᵐ t ∂τ, eLpNorm (fun x => r i (t,x)) 2 (volume : Measure Space) ≤
        ENNReal.ofReal (‖Z t‖+‖d i t‖+0) := by
      filter_upwards [hG i,hy,hD i,hTime,Lp.coeFn_add (A (w i)) y] with t ht hey hDt htI hZ
      have hEq : (fun x => r i (t,x)) =ᵐ[volume] (Z t+D i t : HilbertSpatialL2 ℝ) := by
        filter_upwards [ht,hey,Lp.coeFn_add (A (w i) t) (y t),Lp.coeFn_add (Z t) (D i t)]
          with x hx he₁ hSum hAdd
        have hS : S i (t,x) = 2*γ (t,x)*(U (w i)).p (t,x) := by
          change extendTime I (fun z => 2*γ z*(U (w i)).p z) (t,x) = _
          rw [extendTime,indicator_of_mem (show (t,x) ∈ Prod.fst ⁻¹' I from htI)]
        rw [weightedScalarOperator_apply] at hx
        change Z t = A (w i) t+y t at hZ
        change (A (w i) t+y t) x = A (w i) t x+y t x at hSum
        change (Z t+D i t) x = Z t x+D i t x at hAdd
        change G (w i) (t,x)+e i (t,x)-S i (t,x)-F i (t,x) = (Z t+D i t) x
        rw [hx,he₁,hS,hAdd,hZ,hSum]
        change A (w i) t x+(2*γ (t,x)*(U (w i)).p (t,x)+F i (t,x))+D i t x+y t x-
          2*γ (t,x)*(U (w i)).p (t,x)-F i (t,x) = _
        ring
      rw [eLpNorm_congr_ae hEq,← Lp.enorm_def,← ofReal_norm,add_zero]
      exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add le_rfl hDt))
    refine (ordinaryNorm_le_of_slice_norms (C := 0) hT le_rfl (r i) Z (d i) hSlice).trans ?_
    rw [mul_zero,add_zero]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add ((norm_add_le _ _).trans (add_le_add (hA i) hYn)) (hd i)) (Real.sqrt_nonneg _))
  have hFlux (i : W) : ordinaryNorm τ (H i) ≤ ENNReal.ofReal N :=
    (ordinaryNorm_le_sqrtTime_mul_lpNorm hT (hH i).1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hH i).2 (Real.sqrt_nonneg _)))
  exact ordinary_acousticCoordinateSourceCost_le (n+1) r J H hr
    (fun i => (hJ i).1.1) (fun i => (hH i).1.1) hL hP hN hR (fun i => (hJ i).2) hFlux

end ChaplyginBlowup.Acoustic
