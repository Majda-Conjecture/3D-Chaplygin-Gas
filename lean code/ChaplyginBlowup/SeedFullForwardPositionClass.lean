import ChaplyginBlowup.SeedWeightedCompositionOnClosedParent
import ChaplyginBlowup.SeedParentMapUniformSpatialClass
import ChaplyginBlowup.SeedParentAccelerationSpatialClass
import ChaplyginBlowup.SeedClosedTimeSpatialJacobianCommutation

/-! All three time layers of X-id in eq:physical-flow-class.
The first time layer composes the actual velocity with the flow.
The second composes the material acceleration with the same flow. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

private theorem forward_weight_mono (m : ℕ) {A A' : ℝ} (h : A ≤ A') :
    weight m A 1 ≤ weight m A' 1 := by
  unfold weight
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (by positivity))) (by positivity)

set_option maxHeartbeats 11000000 in
theorem exists_forward_position_class_on_closed_parent :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {T a R B Bflow speed : ℝ} {f : Flow},
    0 < T → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f T a R B → HasSeedFlowDistortion f T Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => Φ z.1 z.2) (Icc 0 T ×ˢ (univ : Set Space)) →
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let radius := (1+speed*T/R)^a
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ H A : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ Real.log H+A ≤ C₀*(1+C) ∧
      ∀ (i : Fin 3) (t : I) (m : ℕ),
        let X (x : Space) := iteratedDerivWithin i.val (fun s => Φ s x) I (t:ℝ) - (if i.val = 0 then x else 0)
        let J := iteratedFDeriv ℝ m X
        let budget := H*weight m A 1
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ budget ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ budget := by
  obtain ⟨c₀,hc₀,disp⟩ := exists_parent_displacement_uniform_weighted_class
  obtain ⟨c₁,hc₁,compBound⟩ := exists_weighted_composition_class_on_closed_parent
  obtain ⟨c₂,hc₂,acceleration⟩ := exists_parent_acceleration_spatial_class
  obtain ⟨c₃,hc₃,pointwise⟩ := exists_closed_slices_weighted_pointwise_class (E := Space)
  refine ⟨c₀+42*c₁+c₃*(1+c₂),by positivity,?_⟩
  intro T a R B Bflow speed f hT ha hu hR sp state geom smooth cap Φ initial ode smoothX I ν D radius C
  have sv (t : I) : ContDiff ℝ ∞ (f.v t) := smooth.fst.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  let aField (t : I) (x : Space) := derivWithin (derivWithin (fun s => Φ s x) I) I (t:ℝ)
  have sa (t : I) : ContDiff ℝ ∞ (aField t) :=
    (closed_slab_first_two_time_derivatives hT smoothX).2.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  obtain ⟨H₀,A₀,hH₀,hA₀,price₀,bound₀⟩ :=
    disp hT le_rfl ha hu hR sp state geom smooth cap Φ initial ode
  obtain ⟨V,Lv,Fv,hV,hLv,hFv,vPrice,vFields⟩ := state.velocity_spatial_jets smooth
  have paidV : Real.log V+Real.log Lv+Fv ≤ 1*(1+B) := by linarith only [vPrice]
  obtain ⟨H₁,A₁,hH₁,hA₁,price₁,bound₁⟩ := compBound hT ha hu hR sp state geom smooth cap Φ initial ode
    hV hLv hFv zero_lt_one paidV (fun t => f.v t) sv (fun t m => by simpa only [weight,mul_assoc] using vFields m t)
  obtain ⟨Va,Fa,hVa,hFa,aPrice,aFields⟩ := acceleration hT ha hu hR sp state geom smooth cap Φ initial ode
  obtain ⟨H₂,hH₂,price₂,bound₂⟩ := pointwise ha hu hR hVa (show (1:ℝ) ≤ 1 from le_rfl) hFa aField sa aFields
  let A₂ := Fa+(1+Fa)
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have C₀ : 0 ≤ C := by
    have d₀ : 0 ≤ speed*T/R := div_nonneg (mul_nonneg sp hT.le) (zero_le_one.trans hR)
    have d₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have hRad : 0 ≤ Real.log radius := Real.log_nonneg (Real.one_le_rpow (le_add_of_nonneg_right d₀) ha)
    have hTime := Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)
    dsimp only [C]
    linarith only [Real.log_nonneg d₁,le_max_left (0:ℝ) B,le_max_left (0:ℝ) Bflow,hTime,hRad]
  have price₂' : Real.log H₂+A₂ ≤ c₃*(1+c₂)*(1+C) := by
    simp only [Real.log_one,add_zero] at price₂
    have paid : 1+Real.log Va+Fa ≤ (1+c₂)*(1+C) := by linarith only [aPrice,C₀]
    exact price₂.trans ((mul_le_mul_of_nonneg_left paid hc₃.le).trans_eq (by ring))
  let H := H₀*H₁*H₂
  let A := A₀+A₁+A₂
  have H_one : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH₀ hH₁) hH₂
  have A_non : 0 ≤ A := by dsimp only [A]; positivity
  have hp₀ := zero_lt_one.trans_le hH₀
  have hp₁ := zero_lt_one.trans_le hH₁
  have hp₂ := zero_lt_one.trans_le hH₂
  have budget : Real.log H+A ≤ (c₀+42*c₁+c₃*(1+c₂))*(1+C) := by
    dsimp only [H,A]
    rw [Real.log_mul (mul_pos hp₀ hp₁).ne' hp₂.ne',Real.log_mul hp₀.ne' hp₁.ne']
    linarith only [price₀,price₁,price₂']
  have amp₀ : H₀ ≤ H :=
    (le_mul_of_one_le_right hp₀.le hH₁).trans (le_mul_of_one_le_right (mul_nonneg hp₀.le hp₁.le) hH₂)
  have amp₁ : H₁ ≤ H :=
    (le_mul_of_one_le_left hp₁.le hH₀).trans (le_mul_of_one_le_right (mul_nonneg hp₀.le hp₁.le) hH₂)
  have amp₂ : H₂ ≤ H := le_mul_of_one_le_left hp₂.le (one_le_mul_of_one_le_of_one_le hH₀ hH₁)
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  have initInv (x : Space) : (Φ 0).symm x = x :=
    (initial ((Φ 0).symm x)).symm.trans ((Φ 0).apply_symm_apply x)
  refine ⟨H,A,H_one,A_non,budget,?_⟩
  intro i t m X J W
  have widen {M F : ℝ} {g : Space → Space} (mp : 0 ≤ M) (amplitude : M ≤ H) (exponent : F ≤ A) :
      let Jg := iteratedFDeriv ℝ m g
      (MemLp Jg 2 ν ∧ lpNorm Jg 2 ν ≤ M*weight m F 1 ∧ ∀ x, conjugatingWeight a R x*‖Jg x‖ ≤ M*weight m F 1) →
      MemLp Jg 2 ν ∧ lpNorm Jg 2 ν ≤ W ∧ ∀ x, conjugatingWeight a R x*‖Jg x‖ ≤ W := by
    intro Jg estimate
    have bound := mul_le_mul amplitude (forward_weight_mono m exponent)
      (by unfold weight; positivity) (mp.trans amplitude)
    exact ⟨estimate.1,estimate.2.1.trans bound,fun x => (estimate.2.2 x).trans bound⟩
  change MemLp (iteratedFDeriv ℝ m X) 2 ν ∧ lpNorm (iteratedFDeriv ℝ m X) 2 ν ≤ W ∧
    ∀ x, conjugatingWeight a R x*‖iteratedFDeriv ℝ m X x‖ ≤ W
  fin_cases i
  · have read : X = fun x => Φ t x-x := by
      rfl
    rw [read]
    apply widen hp₀.le amp₀ (show A₀ ≤ A by dsimp only [A]; linarith only [hA₁,hA₂])
    simpa only [t₀,initInv] using bound₀ t₀ t m
  · have read : X = f.v t ∘ (Φ t : Space → Space) := by
      funext x
      change iteratedDerivWithin 1 (fun s => Φ s x) I (t:ℝ)-0 = f.v t (Φ t x)
      simpa only [iteratedDerivWithin_one,sub_zero] using
        (ode t x).derivWithin (uniqueDiffOn_Icc hT t t.property)
    rw [read]
    exact widen hp₁.le amp₁ (by dsimp only [A]; linarith only [hA₀,hA₂]) (bound₁ t m)
  · have read : X = aField t := by
      funext x
      change iteratedDerivWithin 2 (fun s => Φ s x) I (t:ℝ)-0 = aField t x
      simp only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,sub_zero,aField]
    rw [read]
    exact widen hp₂.le amp₂ (by dsimp only [A]; linarith only [hA₀,hA₁]) (bound₂ t m)

end ChaplyginBlowup.Seed
