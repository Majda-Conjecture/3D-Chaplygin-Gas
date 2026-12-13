import ChaplyginBlowup.AcousticMassRawLeibniz
import ChaplyginBlowup.ShiftedSpatialProductTime
import ChaplyginBlowup.SpatialL2ListSum
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier

/-! Estimate the actual Eulerian rate Dξ using the normalized rate
(D+γ)ξ and the same displacement field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 19000000 in
theorem exists_materialRate_timeWords_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T) (b m : ℕ), 5 ≤ b → b ≤ m →
    ∀ (γ : Icc (0:ℝ) T → Space → ℝ) (hγ : ∀ t, ContDiff ℝ ∞ (γ t))
      (U W V : List Space → TimeL2 T (HilbertSpatialL2 Space)),
    HasTimeL2SpatialWeakDerivativesTo m U → HasTimeL2SpatialWeakDerivativesTo m W →
    HasTimeL2SpatialWeakDerivativesTo m V →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      V [] t x = W [] t x-γ (projIcc 0 T hT t) x • U [] t x) →
    let K (t : Icc (0:ℝ) T) (x : Space) := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space) (γ t x)
    ∀ (d : List Space → ℝ),
    (∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ d l) →
    (∀ l : List Space, l.length ≤ m → ∀ s, ∀ ε > 0, ∃ δ > 0, ∀ t, dist t s < δ →
      ∀ᵐ x ∂(volume : Measure Space),
      ‖orderedDerivative l (K t) x-orderedDerivative l (K s) x‖ ≤ ε) →
    ∀ (A : ℝ → List Space → HilbertSpatialL2 ℝ) {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    (∀ᵐ t ∂timeMeasure T,
      (∀ l : List Space, l.length ≤ m → (A t l : Space → ℝ) =ᵐ[volume]
        orderedDerivative l (γ (projIcc 0 T hT t))) ∧
      HasSpatialWeakDerivativesTo m (A t) ∧
      (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
      (∀ k ≤ m, spatialWordMaximum (A t) k ≤ A₁)) →
    ∀ I : List (Fin 3), I.length ≤ m →
      ‖V (I.map axis)‖ ≤ ‖W (I.map axis)‖+(2:ℝ)^I.length*C*
        (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U m‖) := by
  obtain ⟨C,hC,hTame⟩ := exists_shiftedSpatialProduct_timeL2_bound (K := ℝ) (L := Space) (E := Space)
  let P := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)
  refine ⟨C*(‖P‖+1),by positivity,?_⟩
  intro T hT b m hb hbm γ hγ U W V hU hW hV hBase K d hbK hLK A A₀ A₁ hA₀ hA₁ hA
  have hK (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (K t) := P.contDiff.comp (hγ t)
  obtain ⟨Q,hQ,hQs,hQ₀⟩ := exists_timeL2_spatialJets_of_continuousMultiplier hT m K hK d hbK
    (fun l hl => continuous_spatialOrderedMultiplier_of_spatialModulus K hK d hbK l (hLK l hl)) U hU
  have hV₀ : V [] = (W-Q) [] := by
    apply Lp.ext
    filter_upwards [hBase,hQ₀,Lp.coeFn_sub (W []) (Q [])] with t ht hQt hs
    change V [] t = (W []-Q []) t
    rw [show (W []-Q []) t = W [] t-Q [] t from hs]
    apply Lp.ext
    filter_upwards [ht,hQt,Lp.coeFn_sub (W [] t) (Q [] t)] with x hx hqx hx'
    change V [] t x = (W [] t-Q [] t) x
    change Q [] t x = γ (projIcc 0 T hT t) x • U [] t x at hqx
    rw [show (W [] t-Q [] t) x = W [] t x-Q [] t x from hx',hqx,hx]
  let a (t : ℝ) (l : List Space) := orderedDerivative l (γ (projIcc 0 T hT t))
  have hA' : ∀ᵐ t ∂timeMeasure T,
      (∀ l, ContDiff ℝ ∞ (a t l)) ∧
      (∀ l (i : Fin 3) x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) ∧
      (∀ l : List Space, l.length ≤ m → (A t l : Space → ℝ) =ᵐ[volume] a t l) ∧
      HasSpatialWeakDerivativesTo m (A t) ∧
      (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
      (∀ k ≤ m, spatialWordMaximum (A t) k ≤ A₁) := by
    filter_upwards [hA] with t ht
    exact ⟨fun l => contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hγ (projIcc 0 T hT t)).contDiffOn),
      fun _ _ _ => rfl,ht⟩
  intro I hI
  have hLeibniz : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      Q (I.map axis) t x = ((derivativePartitions I).map (fun J y =>
        P (a t ((J.1++([] : List (Fin 3))).map axis) y) (U (J.2.map axis) t y))).sum x := by
    filter_upwards [hQs (I.map axis) (by simpa only [List.length_map] using hI)] with t ht
    let s := projIcc 0 T hT t
    let M := spatialOrderedMultiplier (hK s) d (hbK s)
    change Q (I.map axis) t = orderedJetProduct M (fun l => U l t) (I.map axis) at ht
    rw [ht,orderedJetProduct,derivativePartitions_map,List.map_map]
    apply spatialL2_coe_listSum
    intro J _
    have he (x : Space) : orderedDerivative (J.1.map axis) (K s) x = P (a t (J.1.map axis) x) :=
      orderedDerivative_map isOpen_univ (J.1.map axis) P (hγ s).contDiffOn (mem_univ x)
    have hSmooth : ContDiff ℝ ∞ (orderedDerivative (J.1.map axis) (K s)) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ (hK s).contDiffOn)
    have hMem : MemLp (orderedDerivative (J.1.map axis) (K s)) ⊤ (volume : Measure Space) :=
      memLp_top_of_bound hSmooth.continuous.aestronglyMeasurable (d (J.1.map axis))
        (Eventually.of_forall (hbK s (J.1.map axis)))
    change (M (J.1.map axis) (U (J.2.map axis) t) : Space → Space) =ᵐ[volume] fun x =>
      P (a t ((J.1++([] : List (Fin 3))).map axis) x) (U (J.2.map axis) t x)
    change (spatialCoefficientL2 hMem (U (J.2.map axis) t) : Space → Space) =ᵐ[volume] _
    filter_upwards [spatialCoefficientL2_ae hMem (U (J.2.map axis) t)] with x hx
    rw [List.append_nil]
    exact hx.trans (congrArg (fun L : Space →L[ℝ] Space => L (U (J.2.map axis) t x)) (he x))
  have hQNorm := hTame a A U P I [] b m m hb hbm le_rfl hI
    (by simp only [List.length_nil,add_zero]; omega) (by simpa only [List.length_nil,add_zero] using hI)
    hU hA₀ hA₁ hA' (Q (I.map axis)) hLeibniz
  have hQNorm' : ‖Q (I.map axis)‖ ≤ (2:ℝ)^I.length*(C*(‖P‖+1))*
      (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U m‖) :=
    hQNorm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC.le) (by positivity))
      (by positivity))
  have hEqual := hV.eq_of_base (hW.sub hQ) hV₀ (I.map axis)
    (by simpa only [List.length_map] using hI) (by simpa only [List.length_map] using hI)
  rw [hEqual]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hQNorm')

end ChaplyginBlowup.Acoustic
