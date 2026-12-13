import ChaplyginBlowup.TimeOperatorH1Bounds
import ChaplyginBlowup.RayHistoryH1Form

/-! Transfer the actual history coercivity to a fixed path carrier, using
the physical map A=F R_perp and its actual left inverse. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Ray
open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quantitative coercivity of the pulled-back history action. All path
values and derivatives are those of the original H¹ graphs. -/
theorem historyForm_fixedCarrier_norm_sq_le {T C D : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A : ℝ → E →L[ℝ] Space) (R : ℝ → Space →L[ℝ] E)
    (M H : ℝ → Space →L[ℝ] Space)
    (hM : ContinuousOn M (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hR : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ C) (hDM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ D)
    (hLeft : ∀ t ∈ Icc 0 T, ∀ z, R t (A t z) = z)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    (u : H1 (E := E) T) (w : H1 (E := Space) T)
    (hu₀ : trace hT u (leftEndpoint hT.le) = 0)
    (hw₀ : trace hT w (leftEndpoint hT.le) = 0)
    (hwValue : ((w : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
      fun t => A t ((u : Graph T E).fst t))
    (hwDeriv : ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
      fun t => M t (A t ((u : Graph T E).fst t))+A t ((u : Graph T E).snd t)) :
    ‖u‖^2 ≤ (2*(1+T^2)*(C*(1+D*T))^2)*historyForm hT hH w w := by
  have hReverse := H1_derivative_norm_le_of_timeOperator_leftInverse hT hC hD
    A R M hM hR hDM hLeft u w hw₀ hwValue hwDeriv
  have hSq := (sq_le_sq₀ (norm_nonneg (u : Graph T E).snd)
    (mul_nonneg (mul_nonneg hC (by positivity)) (norm_nonneg (w : Graph T Space).snd))).mpr hReverse
  have hAction : ‖(w : Graph T Space).snd‖^2 ≤ 2*historyForm hT hH w w := by
    linarith only [hCoercive w hw₀]
  calc
    _ ≤ (1+T^2)*‖(u : Graph T E).snd‖^2 := H1_norm_sq_le_derivative_sq hT u hu₀
    _ ≤ (1+T^2)*((C*(1+D*T))^2*‖(w : Graph T Space).snd‖^2) :=
      mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using hSq) (by positivity)
    _ ≤ (1+T^2)*((C*(1+D*T))^2*(2*historyForm hT hH w w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAction (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Construct the same physical H¹ map for every fixed-carrier path,
including zero-endpoint variations and the transferred coercivity. -/
theorem exists_historyFixedCarrierMap {T C D : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D)
    (A : ℝ → E →L[ℝ] Space) (R : ℝ → Space →L[ℝ] E)
    (M H : ℝ → Space →L[ℝ] Space)
    (hA : ContinuousOn A (Icc 0 T)) (hM : ContinuousOn M (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hAderiv : ∀ t ∈ Ioo 0 T, HasDerivAt A ((M t).comp (A t)) t)
    (hR : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ C) (hDM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ D)
    (hLeft : ∀ t ∈ Icc 0 T, ∀ z, R t (A t z) = z)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w) :
    let K := 2*(1+T^2)*(C*(1+D*T))^2
    ∃ L : H1 (E := E) T →L[ℝ] H1 (E := Space) T,
      ∀ u : H1 (E := E) T,
        (∀ t : Icc (0:ℝ) T, trace hT (L u) t = A t (trace hT u t)) ∧
        (((L u : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => A t ((u : Graph T E).fst t)) ∧
        (((L u : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => M t (A t ((u : Graph T E).fst t))+A t ((u : Graph T E).snd t)) ∧
        ((u : Graph T E) ∈ H10 (E := E) T → (L u : Graph T Space) ∈ H10 (E := Space) T) ∧
        (trace hT u (leftEndpoint hT.le) = 0 → K⁻¹*‖u‖^2 ≤ historyForm hT hH (L u) (L u)) := by
  intro K
  obtain ⟨L,hL⟩ := exists_H1_timeOperator_map hT A (fun t => (M t).comp (A t))
    hA (hM.clm_comp hA) hAderiv
  refine ⟨L,fun u => ⟨(hL u).1,(hL u).2.1,(hL u).2.2.1,(hL u).2.2.2,?_⟩⟩
  intro hu
  have hw : trace hT (L u) (leftEndpoint hT.le) = 0 := by rw [(hL u).1,hu,map_zero]
  have hBound := historyForm_fixedCarrier_norm_sq_le hT hC.le hD A R M H hM hH hR hDM hLeft
    hCoercive u (L u) hu hw (hL u).2.1 (hL u).2.2.1
  have hK : 0 < K := by dsimp [K]; positivity
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hK).mpr (by simpa only [K,mul_comm] using hBound)

end ChaplyginBlowup.Ray
