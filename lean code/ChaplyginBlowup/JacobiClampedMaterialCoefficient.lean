import ChaplyginBlowup.ClampedCoefficientTime
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.PhysicalMassProjection

/-! The coefficients in the material decomposition are only estimated on
the physical time interval. Their spatial multipliers admit constant
continuation in time. The coefficient of the time derivative on the
interior is obtained by subtracting spatial advection from the material
coefficient, with both terms evaluated at the same time. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev

private theorem coefficient_zero_order_iff {f : Space → ℂ} :
    boundedSobolevCoefficient 0 f ↔ f.HasTemperateGrowth ∧ MemLp f ⊤ volume := by
  constructor
  · intro h
    exact h [] (by simp)
  · intro h l hl
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact h

set_option maxRecDepth 3200 in
set_option maxHeartbeats 4800000 in
theorem clampedMaterialCoefficient_bounds {T : ℝ} (hT : 0 < T)
    (f : SpaceTime → ℝ) (v : SpaceTime → Space) :
    let I := Ioo (0:ℝ) T
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let f' := f ∘ clampTime hT.le
    let A (t : ℝ) (x : Space) := (f' (t,x) : ℂ)
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (clampTime hT.le (t,x)) i : ℂ)
    let adv (t : ℝ) (x : Space) := ∑ i : Fin 3, partialCoeff (axis i) (A t) x*V t i x
    let dA (t : ℝ) (x : Space) := Complex.ofReal (directional (1,0) f' (t,x))
    let DA (t : ℝ) (x : Space) := dA t x+adv t x
    let raw (t : ℝ) (x : Space) := Complex.ofReal (directional (1,0) f (t,x))+
      ∑ i : Fin 3, partialCoeff (axis i) (fun y => (f (t,y):ℂ)) x*(v (t,x) i:ℂ)
    let M (t : ℝ) : Space → ℂ := if t ∈ I then raw t else 0
    (∀ t, ContDiff ℝ ∞ (A t)) →
    ∀ (s : List Space → ℝ), (∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ s l) →
    AEStronglyMeasurable (Function.uncurry A) μ →
    (∀ t i, boundedSobolevCoefficient 0 (V t i)) →
    ∀ (sV : Fin 3 → ℝ), (∀ t i x, ‖V t i x‖ ≤ sV i) →
    (∀ t, boundedSobolevCoefficient 0 (M t)) →
    ∀ sM : ℝ, (∀ t x, ‖M t x‖ ≤ sM) → AEStronglyMeasurable (Function.uncurry M) μ →
    (∀ t, boundedSobolevCoefficient 1 (A t) ∧ boundedSobolevCoefficient 0 (dA t) ∧
      boundedSobolevCoefficient 0 (DA t)) ∧
    MemLp (Function.uncurry A) ⊤ μ ∧ MemLp (Function.uncurry DA) ⊤ μ ∧
    (∀ t ∈ I, ∀ x, DA t x = raw t x) ∧
    ∀ t ∈ I, ∀ x, ‖dA t x‖ ≤ sM+∑ i : Fin 3, s [axis i]*sV i := by
  intro I μ f' A V adv dA DA raw M hSmooth s hs hAMeas hV sV hsV hM sM hsM hMMeas
  have hA (t : ℝ) : boundedSobolevCoefficient 1 (A t) := by
    apply boundedSobolevCoefficient_of_uniform_derivatives (hSmooth t) _ 1
    intro n
    refine ⟨∑ w : Fin n → Fin 3, s ((List.ofFn w).map axis),fun x => ?_⟩
    exact (norm_iteratedFDeriv_le_sum_coordinateWord n (hSmooth t) x).trans
      (Finset.sum_le_sum fun w _ => hs t _ x)
  have hPart (t : ℝ) (i : Fin 3) := hA t [i] (by simp)
  have hAdv (t : ℝ) : boundedSobolevCoefficient 0 (adv t) := by
    apply coefficient_zero_order_iff.mpr
    refine ⟨Function.HasTemperateGrowth.sum fun i _ => ?_,memLp_finsetSum _ fun i _ => ?_⟩
    · exact (hPart t i).1.mul ((hV t i) [] (by simp)).1
    · exact ((hV t i) [] (by simp)).2.mul' (hPart t i).2
  have hOriginal (t : ℝ) (ht : t ∈ I) : DA t = raw t := by
    have hSame (x : Space) := clampTime_eq_of_mem hT.le (z := (t,x)) (Ioo_subset_Icc_self ht)
    have ha : A t = fun x => (f (t,x):ℂ) := funext fun x => by
      change (f (clampTime hT.le (t,x)):ℂ) = (f (t,x):ℂ)
      rw [hSame x]
    funext x
    dsimp only [DA,adv,raw,dA,f']
    rw [directional_clampedTime_eq_of_mem hT.le f (z := (t,x)) ht,ha]
    simp only [V,hSame x]
  have hDC (t : ℝ) : boundedSobolevCoefficient 0 (DA t) := by
    by_cases ht : t ∈ I
    · rw [hOriginal t ht]
      simpa only [M,if_pos ht] using hM t
    · have hd (x : Space) : dA t x = 0 := by
        change Complex.ofReal (directional (1,0) (f ∘ clampTime hT.le) (t,x)) = 0
        rw [directional_clampedTime_zero_of_not_mem hT.le f (z := (t,x)) ht,Complex.ofReal_zero]
      rw [show DA t = adv t from funext fun x => by simp only [DA,hd,zero_add]]
      exact hAdv t
  have hTime (t : ℝ) : dA t = DA t-adv t := funext fun x => (add_sub_cancel_right _ _).symm
  have hdA (t : ℝ) : boundedSobolevCoefficient 0 (dA t) := by
    rw [hTime t]
    have hD := coefficient_zero_order_iff.mp (hDC t)
    have hB := coefficient_zero_order_iff.mp (hAdv t)
    exact coefficient_zero_order_iff.mpr ⟨hD.1.sub hB.1,hD.2.sub hB.2⟩
  have hAe : Function.uncurry M =ᵐ[μ] Function.uncurry DA := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)] with z hz
    change z.1 ∈ I at hz
    change M z.1 z.2 = DA z.1 z.2
    rw [hOriginal z.1 hz]
    simp only [M,if_pos hz]
  refine ⟨fun t => ⟨hA t,hdA t,hDC t⟩,memLp_top_of_bound hAMeas (s []) ?_,
    (memLp_top_of_bound hMMeas sM (Eventually.of_forall fun z => hsM z.1 z.2)).ae_eq hAe,
    fun t ht x => congrFun (hOriginal t ht) x,?_⟩
  · exact Eventually.of_forall fun z => hs z.1 [] z.2
  · intro t ht x
    have hMat : ‖DA t x‖ ≤ sM := by simpa only [hOriginal t ht,M,if_pos ht] using hsM t x
    have hTr : ‖adv t x‖ ≤ ∑ i : Fin 3, s [axis i]*sV i := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hs t [axis i] x) (hsV t i x) (norm_nonneg _) ((norm_nonneg _).trans (hs t [axis i] x))
    rw [hTime t,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add hMat hTr)

end ChaplyginBlowup.Acoustic
