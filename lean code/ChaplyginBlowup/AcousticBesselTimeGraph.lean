import ChaplyginBlowup.AcousticBesselHessian
import ChaplyginBlowup.AcousticTemperedTensorTesting

/-! The physical Bessel gradient applied to the actual weak balance
has a Bochner H¹ time graph, with its derivative written using the
same forcing and flux. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap TemperedDistribution LineDeriv
open scoped ContDiff ENNReal Distributions SchwartzMap LineDeriv

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "L²c" => Sobolev.SpatialL2
local notation "L²v" => HilbertSpatialL2 Space

private theorem integral_weighted_compLpL {T : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (u : TimeL2 T E) {χ : ℝ → ℝ}
    (hχ : MemLp χ ⊤ (timeMeasure T)) :
    (∫ t, χ t • L.compLpL 2 (timeMeasure T) u t ∂timeMeasure T) =
      L (∫ t, χ t • u t ∂timeMeasure T) := by
  let τ := timeMeasure T
  let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
  have hu : Integrable (fun t => χ t • u t) τ :=
    ((Lp.memLp u).integrable (by norm_num)).smul_of_top_right hχ
  rw [← L.integral_comp_comm hu]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL u] with t ht
  rw [ht,map_smul]

set_option maxHeartbeats 13000000 in
theorem WeakBalanceOn.besselGradient_mem_timeGraph {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U B : TimeL2 T ScalarL2) (A : TimeL2 T L²v)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] A t)
    (hB : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] B t) (i : Fin 3) :
    let τ := timeMeasure T
    let S := (besselGradientL2 i).comp complexifySpatialL2
    let H (j : Fin 3) := ((besselHessianL2 i j).comp complexifySpatialL2).comp (spatialComponent j)
    let Z := S.compLpL 2 τ U
    let W := S.compLpL 2 τ B+∑ j : Fin 3, (H j).compLpL 2 τ A
    WithLp.toLp 2 (Z,W) ∈ H1 (E := L²c) T := by
  intro τ S H Z W
  apply mem_H1_of_weak_time_test hT Z W
  intro χ
  let d := deriv (χ : ℝ → ℝ)
  let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
  have hχ : MemLp (χ : ℝ → ℝ) ⊤ τ :=
    χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hd' : Continuous d :=
    (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  have hd : MemLp d ⊤ τ := hd'.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv
  let C := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
  let P := (lineDerivOpCLM ℂ Dist (axis i)).comp physicalBesselDist
  have hC : Function.Injective C := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure Space)) (p := 2))
  have hGrad (a : ScalarL2) : P (C (complexifySpatialL2 a)) = C (S a) :=
    physicalBesselGradientDist_of_L2 i (complexifySpatialL2 a)
  have hHess (j : Fin 3) (a : L²v) :
      P (∂_{axis j} (C (complexifySpatialL2 (spatialComponent j a)))) = C (H j a) :=
    physicalBesselHessianDist_of_L2 i j (complexifySpatialL2 (spatialComponent j a))
  have hInt (G : TimeL2 T L²c) : Integrable (fun t => χ t • G t) τ :=
    ((Lp.memLp G).integrable (by norm_num)).smul_of_top_right hχ
  let Y (j : Fin 3) := (H j).compLpL 2 τ A
  let B' := S.compLpL 2 τ B
  have hEq : (fun t => χ t • W t) =ᵐ[τ]
      fun t => χ t • B' t+∑ j : Fin 3, χ t • Y j t := by
    filter_upwards [Lp.coeFn_add B' (∑ j : Fin 3, Y j),
      Lp.coeFn_fun_finsetSum Finset.univ Y] with t ht hs
    change χ t • (B'+∑ j : Fin 3, Y j) t = _
    rw [ht,Pi.add_apply,hs,smul_add,Finset.smul_sum]
  have hW : (∫ t, χ t • W t ∂τ) =
      S (∫ t, χ t • B t ∂τ)+∑ j : Fin 3, H j (∫ t, χ t • A t ∂τ) := by
    have hSum : (∫ t, (∑ j : Fin 3, χ t • Y j t) ∂τ) =
        ∑ j : Fin 3, H j (∫ t, χ t • A t ∂τ) := by
      calc
        _ = ∑ j : Fin 3, (∫ t, χ t • Y j t ∂τ) :=
          integral_finsetSum Finset.univ fun j _ => hInt (Y j)
        _ = _ := Finset.sum_congr rfl fun j _ => integral_weighted_compLpL (H j) A hχ
    exact (integral_congr_ae hEq).trans
      ((integral_add (hInt B') (integrable_finsetSum Finset.univ fun j _ => hInt (Y j))).trans
        (congrArg₂ (·+·) (integral_weighted_compLpL S B hχ) hSum))
  have he := h.integrated_tempered_test U B A hU hV hB χ
  change C (complexifySpatialL2 ((∫ t, d t • U t ∂τ)+(∫ t, χ t • B t ∂τ)))+
    (∑ j : Fin 3, ∂_{axis j} (C (complexifySpatialL2 (spatialComponent j (∫ t, χ t • A t ∂τ))))) = 0 at he
  have hBalance := congrArg P he
  simp only [map_add,map_sum,map_zero,hGrad,hHess] at hBalance
  apply hC
  rw [map_zero]
  change C ((∫ t, d t • S.compLpL 2 τ U t ∂τ)+(∫ t, χ t • W t ∂τ)) = 0
  rw [integral_weighted_compLpL S U hd,hW]
  simp only [map_add,map_sum]
  rw [← add_assoc]
  exact hBalance


/-- The unsmoothed time rate in the balance law as a spatial distribution. -/
def acousticBalanceTimeRate (A : L²v) (B : ScalarL2) : Dist :=
  (complexifySpatialL2 B : Dist)+
    ∑ j : Fin 3, ∂_{axis j} (complexifySpatialL2 (spatialComponent j A) : Dist)

theorem acousticBalanceTimeRate_axis (i : Fin 3) (V B : ScalarL2) :
    acousticBalanceTimeRate (spatialAxisInsert i V) B =
      (complexifySpatialL2 B : Dist)+∂_{axis i} (complexifySpatialL2 V : Dist) := by
  have hComponent (j : Fin 3) :
      spatialComponent j (spatialAxisInsert i V) = if j = i then V else 0 := by
    apply Lp.ext
    filter_upwards [spatialComponent_ae j (spatialAxisInsert i V),spatialAxisInsert_ae i V,
      Lp.coeFn_zero ℝ 2 (volume : Measure Space)] with x hj hV h₀
    rw [hj,hV]
    by_cases h : j=i
    · subst j
      simp [axis,PiLp.smul_apply]
    · simp only [if_neg h,h₀,PiLp.smul_apply,axis]
      simp [h]
  unfold acousticBalanceTimeRate
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hComponent,if_pos rfl]
  · intro j _ hj
    rw [hComponent,if_neg hj]
    change ∂_{axis j} (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
      (complexifySpatialL2 0)) = 0
    rw [map_zero,map_zero,lineDerivOp_zero]
  · simp

theorem acousticBalanceTimeRate_axis_timeSlice {T : ℝ} (i : Fin 3)
    (V B : TimeL2 T ScalarL2) :
    ∀ᵐ t ∂timeMeasure T,
      acousticBalanceTimeRate (((spatialAxisInsert i).compLpL 2 (timeMeasure T) V) t) (B t) =
        (complexifySpatialL2 (B t) : Dist)+∂_{axis i} (complexifySpatialL2 (V t) : Dist) := by
  filter_upwards [(spatialAxisInsert i).coeFn_compLpL V] with t ht
  rw [ht,acousticBalanceTimeRate_axis]

set_option maxHeartbeats 6000000 in
/-- Read the derivative of the constructed Bessel graph against arbitrary
spatial Schwartz tests, using the actual flux and source of the weak balance. -/
theorem besselGradient_timeGraph_derivative_slice {T : ℝ}
    (B : TimeL2 T ScalarL2) (A : TimeL2 T L²v) (i : Fin 3) :
    let τ := timeMeasure T
    let S := (besselGradientL2 i).comp complexifySpatialL2
    let H (j : Fin 3) := ((besselHessianL2 i j).comp complexifySpatialL2).comp (spatialComponent j)
    let W := S.compLpL 2 τ B+∑ j : Fin 3, (H j).compLpL 2 τ A
    ∀ᵐ t ∂τ, (W t : Dist) = ∂_{axis i} (physicalBesselDist (acousticBalanceTimeRate (A t) (B t))) := by
  intro τ S H W
  let Y (j : Fin 3) := (H j).compLpL 2 τ A
  let B' := S.compLpL 2 τ B
  have hVal (j : Fin 3) : ∀ᵐ t ∂τ, Y j t = H j (A t) := (H j).coeFn_compLpL A
  filter_upwards [Lp.coeFn_add B' (∑ j : Fin 3, Y j),Lp.coeFn_fun_finsetSum Finset.univ Y,
    S.coeFn_compLpL B,ae_all_iff.mpr hVal] with t ht hs hb hA
  rw [show W t = B' t+(∑ j : Fin 3, Y j) t from ht,hs,show B' t = S (B t) from hb]
  let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
  let P := (lineDerivOpCLM ℂ Dist (axis i)).comp physicalBesselDist
  change L (S (B t)+∑ j : Fin 3, Y j t) =
    P (L (complexifySpatialL2 (B t))+
      ∑ j : Fin 3, ∂_{axis j} (L (complexifySpatialL2 (spatialComponent j (A t)))))
  rw [map_add,map_add,map_sum,map_sum]
  refine congrArg₂ (·+·) (physicalBesselGradientDist_of_L2 i _).symm ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j]
  exact (physicalBesselHessianDist_of_L2 i j _).symm

end ChaplyginBlowup.Acoustic
