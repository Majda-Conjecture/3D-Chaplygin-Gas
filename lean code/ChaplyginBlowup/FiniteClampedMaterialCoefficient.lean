import ChaplyginBlowup.JacobiClampedMaterialCoefficient

/-! A measurable spatial multiplier requires only the bounded finite
spatial derivatives used by the material decomposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxRecDepth 3200 in
set_option maxHeartbeats 4800000 in
theorem finite_clampedMaterialCoefficient_bounds {T : ℝ} (hT : 0 < T)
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
    ∀ (s : List Space → ℝ), (∀ t l, l.length ≤ 1 → ∀ x, ‖orderedDerivative l (A t) x‖ ≤ s l) →
    AEStronglyMeasurable (Function.uncurry A) μ →
    (∀ t i, MemLp (V t i) ⊤ (volume : Measure Space)) →
    ∀ (sV : Fin 3 → ℝ), (∀ t i x, ‖V t i x‖ ≤ sV i) →
    (∀ t, MemLp (M t) ⊤ (volume : Measure Space)) →
    ∀ sM : ℝ, (∀ t x, ‖M t x‖ ≤ sM) → AEStronglyMeasurable (Function.uncurry M) μ →
    (∀ t, MemLp (A t) ⊤ (volume : Measure Space) ∧
      (∀ j, MemLp (partialCoeff (axis j) (A t)) ⊤ (volume : Measure Space)) ∧
      MemLp (dA t) ⊤ (volume : Measure Space) ∧ MemLp (DA t) ⊤ (volume : Measure Space)) ∧
    MemLp (Function.uncurry A) ⊤ μ ∧ MemLp (Function.uncurry DA) ⊤ μ ∧
    (∀ t ∈ I, ∀ x, DA t x = raw t x) ∧
    ∀ t ∈ I, ∀ x, ‖dA t x‖ ≤ sM+∑ i : Fin 3, s [axis i]*sV i := by
  intro I μ f' A V adv dA DA raw M hSmooth s hs hAMeas hV sV hsV hM sM hsM hMMeas
  have hA (t : ℝ) : MemLp (A t) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound (hSmooth t).continuous.aestronglyMeasurable (s [])
      (Eventually.of_forall fun x => hs t [] (by simp) x)
  have hPart (t : ℝ) (i : Fin 3) :
      MemLp (partialCoeff (axis i) (A t)) ⊤ (volume : Measure Space) := by
    have hf : ContDiff ℝ ∞ (partialCoeff (axis i) (A t)) :=
      ((hSmooth t).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact memLp_top_of_bound hf.continuous.aestronglyMeasurable (s [axis i])
      (Eventually.of_forall fun x => hs t [axis i] (by simp) x)
  have hAdv (t : ℝ) : MemLp (adv t) ⊤ (volume : Measure Space) :=
    memLp_finsetSum _ fun i _ => (hV t i).mul' (hPart t i)
  have hOriginal (t : ℝ) (ht : t ∈ I) : DA t = raw t := by
    have hSame (x : Space) := clampTime_eq_of_mem hT.le (z := (t,x)) (Ioo_subset_Icc_self ht)
    have ha : A t = fun x => (f (t,x):ℂ) := funext fun x => by
      change (f (clampTime hT.le (t,x)):ℂ) = (f (t,x):ℂ)
      rw [hSame x]
    funext x
    dsimp only [DA,adv,raw,dA,f']
    rw [directional_clampedTime_eq_of_mem hT.le f (z := (t,x)) ht,ha]
    simp only [V,hSame x]
  have hDC (t : ℝ) : MemLp (DA t) ⊤ (volume : Measure Space) := by
    by_cases ht : t ∈ I
    · rw [hOriginal t ht]
      simpa only [M,if_pos ht] using hM t
    · have hd (x : Space) : dA t x = 0 := by
        change Complex.ofReal (directional (1,0) (f ∘ clampTime hT.le) (t,x)) = 0
        rw [directional_clampedTime_zero_of_not_mem hT.le f (z := (t,x)) ht,Complex.ofReal_zero]
      rw [show DA t = adv t from funext fun x => by simp only [DA,hd,zero_add]]
      exact hAdv t
  have hTime (t : ℝ) : dA t = DA t-adv t := funext fun x => (add_sub_cancel_right _ _).symm
  have hdA (t : ℝ) : MemLp (dA t) ⊤ (volume : Measure Space) := by
    rw [hTime t]
    exact (hDC t).sub (hAdv t)
  have hAe : Function.uncurry M =ᵐ[μ] Function.uncurry DA := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)] with z hz
    change z.1 ∈ I at hz
    change M z.1 z.2 = DA z.1 z.2
    rw [hOriginal z.1 hz]
    simp only [M,if_pos hz]
  refine ⟨fun t => ⟨hA t,hPart t,hdA t,hDC t⟩,memLp_top_of_bound hAMeas (s []) ?_,
    (memLp_top_of_bound hMMeas sM (Eventually.of_forall fun z => hsM z.1 z.2)).ae_eq hAe,
    fun t ht x => congrFun (hOriginal t ht) x,?_⟩
  · exact Eventually.of_forall fun z => hs z.1 [] (by simp) z.2
  · intro t ht x
    have hMat : ‖DA t x‖ ≤ sM := by simpa only [hOriginal t ht,M,if_pos ht] using hsM t x
    have hTr : ‖adv t x‖ ≤ ∑ i : Fin 3, s [axis i]*sV i := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hs t [axis i] (by simp) x) (hsV t i x) (norm_nonneg _) ((norm_nonneg _).trans (hs t [axis i] (by simp) x))
    rw [hTime t,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add hMat hTr)

end ChaplyginBlowup.Acoustic
