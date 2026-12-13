import ChaplyginBlowup.AcousticScalarResidual
import ChaplyginBlowup.AcousticSpatialEnergy
import ChaplyginBlowup.AcousticFluxRemainderTimeBound

/-! Bound the ordinary costs of the actual differentiated acoustic
equations, excluding the terms already absorbed by the radial energy. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

theorem radial_acousticMoment_le_of_small_envelope {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (B : ℝ → ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
    let L := eLpNorm B 4 μ
    eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*L ≤ ENNReal.ofReal ε →
      L ≠ ⊤ ∧ T*L.toReal^(4/3:ℝ) ≤ ε^(4/3:ℝ) := by
  intro μ L hB
  let t := (ENNReal.ofReal T)^(3/4:ℝ)
  have h := (show t*L ≤ eLpNorm B 1 μ+t*L from le_add_of_nonneg_left (by positivity)).trans hB
  have ht : t ≠ 0 := by
    dsimp only [t]
    rw [ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num : 0 ≤ (3/4:ℝ))]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  have hFin : L ≠ ⊤ := by
    intro hL
    rw [hL,ENNReal.mul_top ht] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  change (t*L).toReal ≤ (ENNReal.ofReal ε).toReal at hr
  dsimp only [t] at hr
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hT.le,
    ENNReal.toReal_ofReal hε] at hr
  have hh := Real.rpow_le_rpow (by positivity) hr (by norm_num : 0 ≤ (4/3:ℝ))
  rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,← Real.rpow_mul hT.le,
    show (3/4:ℝ)*(4/3:ℝ) = 1 by norm_num,Real.rpow_one] at hh
  exact ⟨hFin,hh⟩

set_option maxHeartbeats 9500000 in
theorem ordinary_weightedAcousticSourceCost_le {T a R K X C P : ℝ}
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
    ∀ (A : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
      (D : W → ℝ → HilbertSpatialL2 ℝ) (J : W → SpaceTime → Space),
    (∀ i, MemLp (H i) 2 μ ∧ lpNorm (H i) 2 μ ≤ 12*K) →
    (∀ i, MemLp (e i) 2 μ ∧ lpNorm (e i) 2 μ ≤ 6*K) →
    (∀ i, AEStronglyMeasurable (r i) μ) →
    (∀ i, MemLp (J i) 2 μ ∧ ordinaryNorm τ (J i) ≤ ENNReal.ofReal P) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      G (w i) (t,x) = A (w i) t x+
        weightedScalarOperator a R c γ v (t,x) ((U (w i)).p (t,x),(U (w i)).q (t,x))+
        D i t x) →
    (∀ i, ∀ᵐ t ∂τ, ‖D i t‖ ≤ C) →
    (∀ i, ‖A (w i)‖ ≤ X) →
    ordinaryNorm τ (componentNorm r)+ENNReal.ofReal massEstimateConstant*
        (ordinaryNorm τ (componentNorm J)+ordinaryNorm τ (componentNorm H)) ≤
      ENNReal.ofReal ((3:ℝ)^(n+1)*
        (Real.sqrt T*(X+6*K)+T*C+massEstimateConstant*(P+Real.sqrt T*(12*K)))) := by
  intro τ μ I W w H e S F r A D J hH he hr hJ hG hD hA
  let L := Real.sqrt T*(X+6*K)+T*C
  let N := Real.sqrt T*(12*K)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hR (i : W) : ordinaryNorm τ (r i) ≤ ENNReal.ofReal L := by
    let E := (he i).1.toLp (e i)
    let Q := productL2Slices (E := ℝ) (μ := τ) (ν := (volume : Measure Space))
    let y := Q E
    have hy : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), e i (t,x) = y t x := by
      filter_upwards [Measure.ae_ae_of_ae_prod (he i).1.coeFn_toLp,productL2Slices_ae E]
        with t ht hs
      filter_upwards [ht,hs] with x hx hx'
      exact hx.symm.trans hx'.symm
    have hYn : ‖y‖ ≤ 6*K := by
      change ‖Q E‖ ≤ _
      rw [Q.norm_map,show E = (he i).1.toLp (e i) from rfl,Lp.norm_toLp,toReal_eLpNorm (he i).1.1]
      exact (he i).2
    refine (ordinaryScalarResidual_le hT hC (U (w i)) (A (w i)) y (D i)
      (hG i) hy (hD i)).trans ?_
    exact ENNReal.ofReal_le_ofReal (add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add (hA i) hYn) (Real.sqrt_nonneg _)) _)
  have hFlux (i : W) : ordinaryNorm τ (H i) ≤ ENNReal.ofReal N :=
    (ordinaryNorm_le_sqrtTime_mul_lpNorm hT (hH i).1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hH i).2 (Real.sqrt_nonneg _)))
  exact ordinary_acousticCoordinateSourceCost_le (n+1) r J H hr
    (fun i => (hJ i).1.1) (fun i => (hH i).1.1) hL hP hN hR (fun i => (hJ i).2) hFlux

end ChaplyginBlowup.Acoustic
