import ChaplyginBlowup.SeedPhysicalAdvectionClass
import ChaplyginBlowup.SeedClosedInversePositionRates

/-! In the second line of `eq:flow-time-chain` the undifferentiated
physical velocity carries the weight. Apply the actual inverse spatial
Jacobian to that velocity, including the minus sign in the time equation. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

/-- A spatial Leibniz estimate with the second factor carrying the weight. -/
theorem weighted_bilinear_spatial_product_jets {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F →L[ℝ] G) (hA : ‖A‖ ≤ 1)
    {L : Space → E} {v : Space → F} (sL : ContDiff ℝ ∞ L) (sv : ContDiff ℝ ∞ v)
    {a R H C A₀ r s : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (ha : 0 ≤ A₀)
    (cl : ∀ j x, ‖iteratedFDeriv ℝ j L x‖ ≤ C*weight j A₀ s) :
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    (∀ j, let f := iteratedFDeriv ℝ j v
      MemLp f 2 ν ∧ lpNorm f 2 ν ≤ H*weight j A₀ r ∧
        ∀ x, conjugatingWeight a R x*‖f x‖ ≤ H*weight j A₀ r) →
    ∀ m, let f := iteratedFDeriv ℝ m (fun x => A (L x) (v x))
      let cap := 3*C*H*weight m A₀ (max s r)
      MemLp f 2 ν ∧ lpNorm f 2 ν ≤ cap ∧ ∀ x, conjugatingWeight a R x*‖f x‖ ≤ cap := by
  intro ν data m f cap
  have cu (j : ℕ) (x : Space) (_ : x ∈ (univ : Set Space)) :
      ‖iteratedFDerivWithin ℝ j L univ x‖ ≤ C*weight j A₀ s := by
    simpa only [iteratedFDerivWithin_univ] using cl j x
  have mm (j : ℕ) : AEStronglyMeasurable (fun x : Space => (1:ℝ) • iteratedFDerivWithin ℝ j v univ x) ν := by
    simpa only [one_smul,iteratedFDerivWithin_univ] using (data j).1.1
  have mn (j : ℕ) : eLpNorm (fun x : Space => (1:ℝ) • iteratedFDerivWithin ℝ j v univ x) 2 ν ≤
      ENNReal.ofReal (H*weight j A₀ r) := by
    simp only [one_smul,iteratedFDerivWithin_univ,← ofReal_lpNorm (data j).1]
    exact ENNReal.ofReal_le_ofReal (data j).2.1
  have raw := eLpNorm_iteratedFDerivWithin_bilinear_le_weight A uniqueDiffOn_univ sL.contDiffOn sv.contDiffOn
    ν (Eventually.of_forall fun x => mem_univ x) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun _ => 1) ha hs hr hC hH cu mm mn m
  have radius : 0 ≤ max s r := hs.trans (le_max_left _ _)
  have w₀ : 0 ≤ weight m A₀ (max s r) := by dsimp only [weight]; positivity
  have lim : 3*‖A‖*C*H*weight m A₀ (max s r) ≤ cap := by
    dsimp only [cap]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 3)) hC) hH) w₀).trans_eq (by ring)
  have norm : eLpNorm f 2 ν ≤ ENNReal.ofReal cap := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal lim)
    simpa only [f,one_smul,iteratedFDerivWithin_univ] using raw
  have meas : AEStronglyMeasurable f ν :=
    (contDiff_infty.mp ((A.contDiff.comp sL).clm_apply sv) m).continuous_iteratedFDeriv'.aestronglyMeasurable
  refine ⟨⟨meas,norm.trans_lt ENNReal.ofReal_lt_top⟩,?_,?_⟩
  · rw [← toReal_eLpNorm meas]
    exact ENNReal.toReal_le_of_le_ofReal (by dsimp only [cap]; positivity) norm
  intro x
  let χ := conjugatingWeight a R x
  have positive : 0 < χ := conjugatingWeight_pos a R x
  have pt (j : ℕ) : ‖iteratedFDerivWithin ℝ j v univ x‖ ≤ (H/χ)*weight j A₀ r := by
    rw [iteratedFDerivWithin_univ,div_mul_eq_mul_div,le_div_iff₀ positive,mul_comm _ χ]
    exact (data j).2.2 x
  have value := norm_iteratedFDerivWithin_bilinear_le_weight A hA (mem_univ x) uniqueDiffOn_univ
    sL.contDiffOn sv.contDiffOn ha hs hr hC (div_nonneg hH positive.le)
    (fun j => cu j x (mem_univ x)) pt m
  have read : ‖f x‖ ≤ 3*C*(H/χ)*weight m A₀ (max s r) := by
    simpa only [f,iteratedFDerivWithin_univ] using value
  exact (mul_le_mul_of_nonneg_left read positive.le).trans_eq (by
    change χ*(3*C*(H/χ)*weight m A₀ (max s r)) = 3*C*H*weight m A₀ (max s r)
    field_simp)

set_option maxHeartbeats 4500000 in
theorem inverse_velocity_product_on_actual_map {T a R B : ℝ} {f : Flow}
    (ht : 0 < T) (state : WeightedSeedStateClass f T a R B) (Φ : ℝ → Space ≃ₜ Space)
    {H C A r s : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hs : 0 ≤ s) (hr : 0 ≤ r) (hA : 0 ≤ A) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    (∀ (t : I) x, HasDerivWithinAt (fun q => X (q,x)) (f.v t (X (t,x))) I (t:ℝ)) →
    ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ (Function.uncurry f.v) S →
    ∀ t : I,
    (∀ j x, ‖iteratedFDeriv ℝ j (fderiv ℝ ((Φ t).symm : Space → Space)) x‖ ≤ C*weight j A s) →
    (∀ j, let v := iteratedFDeriv ℝ j (f.v t)
      MemLp v 2 ν ∧ lpNorm v 2 ν ≤ H*weight j A r ∧ ∀ x, conjugatingWeight a R x*‖v x‖ ≤ H*weight j A r) →
    ∀ m, let F := iteratedFDeriv ℝ m (fun x => derivWithin (fun q => (Φ q).symm x) I (t:ℝ))
      let cap := 3*C*H*weight m A (max s r)
      MemLp F 2 ν ∧ lpNorm F 2 ν ≤ cap ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ cap := by
  intro I S X Y ν rate sy sv t matrix data
  have sY : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) := sy.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sV : ContDiff ℝ ∞ (f.v t) := sv.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  let act := -(ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
  have contract : ‖act‖ ≤ 1 := by
    change ‖-(ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))‖ ≤ 1
    rw [ContinuousLinearMap.opNorm_neg]
    exact ContinuousLinearMap.norm_id_le
  have same : (fun x => derivWithin (fun q => (Φ q).symm x) I (t:ℝ)) =
      fun x => act (fderiv ℝ ((Φ t).symm : Space → Space) x) (f.v t x) := funext fun x =>
    ((state.inverse_position_derivatives_of_ode ht Φ rate sy t x).1).derivWithin (uniqueDiffOn_Icc ht t t.property)
  intro m F cap
  dsimp only [F]
  rw [same]
  exact weighted_bilinear_spatial_product_jets act contract
    (sY.fderiv_right (m := ∞) (by simp)) sV hH hC hs hr hA matrix data m

set_option maxHeartbeats 6500000 in
/-- At fixed physical position the second inverse time derivative is
the sum of two products. In each product the physical velocity factor,
or its first time derivative, carries the spatial weight. -/
theorem inverse_acceleration_products_on_actual_map {T a R B : ℝ} {f : Flow}
    (ht : 0 < T) (state : WeightedSeedStateClass f T a R B) (Φ : ℝ → Space ≃ₜ Space)
    {H C C₁ A r s : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hA : 0 ≤ A) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    (∀ (t : I) x, HasDerivWithinAt (fun q => X (q,x)) (f.v t (X (t,x))) I (t:ℝ)) →
    ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ (Function.uncurry f.v) S →
    ∀ t : I,
      let Vₜ (x : Space) := derivWithin (fun q => f.v q x) I (t:ℝ)
      let Yₜ (x : Space) := derivWithin (fun q => (Φ q).symm x) I (t:ℝ)
      (∀ j x, ‖iteratedFDeriv ℝ j (fderiv ℝ ((Φ t).symm : Space → Space)) x‖ ≤ C*weight j A s) →
      (∀ j x, ‖iteratedFDeriv ℝ j (fderiv ℝ Yₜ) x‖ ≤ C₁*weight j A s) →
      (∀ j, let v := iteratedFDeriv ℝ j (f.v t)
        MemLp v 2 ν ∧ lpNorm v 2 ν ≤ H*weight j A r ∧ ∀ x, conjugatingWeight a R x*‖v x‖ ≤ H*weight j A r) →
      (∀ j, let v := iteratedFDeriv ℝ j Vₜ
        MemLp v 2 ν ∧ lpNorm v 2 ν ≤ H*weight j A r ∧ ∀ x, conjugatingWeight a R x*‖v x‖ ≤ H*weight j A r) →
      ∀ m, let F := iteratedFDeriv ℝ m (fun x =>
          derivWithin (derivWithin (fun q => (Φ q).symm x) I) I (t:ℝ))
        let cap := 3*(C₁+C)*H*weight m A (max s r)
        MemLp F 2 ν ∧ lpNorm F 2 ν ≤ cap ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ cap := by
  intro I S X Y ν rate sy sv t Vₜ Yₜ matrix matrix₁ vData vtData
  have diff : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have sY : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) := sy.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sV : ContDiff ℝ ∞ (f.v t) := sv.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  let P (z : SpaceTime) := velocityJacobian Y z
  let g (z : SpaceTime) := -(P z (f.v z.1 z.2))
  let dV (z : SpaceTime) := fderivWithin ℝ (Function.uncurry f.v) S z (1,0)
  have ident (u : I) (x : Space) : derivWithin (fun q => (Φ q).symm x) I (u:ℝ) = g (u,x) :=
    ((state.inverse_position_derivatives_of_ode ht Φ rate sy u x).1).derivWithin
      (uniqueDiffOn_Icc ht u u.property)
  have gSmooth : ContDiffOn ℝ ∞ g S :=
    (((closedSlab_spatialJacobian_time_derivative ht sy).1).clm_apply sv).neg
  have sYₜ : ContDiff ℝ ∞ Yₜ := by
    change ContDiff ℝ ∞ (fun x => derivWithin (fun q => (Φ q).symm x) I (t:ℝ))
    simp_rw [ident t]
    exact gSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
  have dvRead (x : Space) : Vₜ x = dV (t,x) := by
    let slice (u : ℝ) : SpaceTime := (u,x)
    have dslice : HasDerivWithinAt slice (1,0) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have maps : MapsTo slice I S := fun _ hu => ⟨hu,mem_univ x⟩
    have d := (sv.differentiableOn (by simp) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    exact (d.comp_hasDerivWithinAt (t:ℝ) dslice maps).derivWithin
      (uniqueDiffOn_Icc ht t t.property)
  have sVₜ : ContDiff ℝ ∞ Vₜ := by
    have sj : ContDiffOn ℝ ∞ dV S := (sv.fderivWithin diff (m := ∞) (by simp)).clm_apply contDiffOn_const
    rw [show Vₜ = fun x => dV (t,x) from funext dvRead]
    exact sj.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  let act := -(ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
  have contract : ‖act‖ ≤ 1 := by
    change ‖-(ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))‖ ≤ 1
    rw [ContinuousLinearMap.opNorm_neg]
    exact ContinuousLinearMap.norm_id_le
  let A₀ (x : Space) := act (fderiv ℝ Yₜ x) (f.v t x)
  let A₁ (x : Space) := act (fderiv ℝ ((Φ t).symm : Space → Space) x) (Vₜ x)
  have actual : (fun x => derivWithin (derivWithin (fun q => (Φ q).symm x) I) I (t:ℝ)) = A₀+A₁ := by
    funext x
    have formula := ((state.inverse_position_derivatives_of_ode ht Φ rate sy t x).2).derivWithin
      (uniqueDiffOn_Icc ht t t.property)
    have gSlice : (fun y => g (t,y)) = Yₜ := funext (fun y => (ident t y).symm)
    change derivWithin (derivWithin (fun q => (Φ q).symm x) I) I (t:ℝ) =
      -(fderiv ℝ Yₜ x (f.v t x)) + -(fderiv ℝ ((Φ t).symm : Space → Space) x (Vₜ x))
    change _ = -(fderiv ℝ (fun y => g (t,y)) x (f.v t x)) - P (t,x) (Vₜ x) at formula
    rw [gSlice,sub_eq_add_neg] at formula
    exact formula
  have sj₀ := sYₜ.fderiv_right (m := ∞) (by simp)
  have sj₁ := sY.fderiv_right (m := ∞) (by simp)
  have sA₀ : ContDiff ℝ ∞ A₀ := (act.contDiff.comp sj₀).clm_apply sV
  have sA₁ : ContDiff ℝ ∞ A₁ := (act.contDiff.comp sj₁).clm_apply sVₜ
  intro m F cap
  obtain ⟨pMem,pMass,pPoint⟩ := weighted_bilinear_spatial_product_jets act contract
    sj₀ sV hH hC₁ hs hr hA matrix₁ vData m
  obtain ⟨qMem,qMass,qPoint⟩ := weighted_bilinear_spatial_product_jets act contract
    sj₁ sVₜ hH hC hs hr hA matrix vtData m
  have read : F = iteratedFDeriv ℝ m A₀+iteratedFDeriv ℝ m A₁ := by
    dsimp only [F]
    rw [actual,iteratedFDeriv_add (contDiff_infty.mp sA₀ m) (contDiff_infty.mp sA₁ m)]
  have pay : 3*C₁*H*weight m A (max s r)+3*C*H*weight m A (max s r) = cap := by
    dsimp only [cap]
    ring
  rw [read]
  refine ⟨pMem.add qMem,(lpNorm_add_le pMem (by norm_num)).trans
    ((add_le_add pMass qMass).trans_eq pay),?_⟩
  intro x
  have χ := (conjugatingWeight_pos a R x).le
  calc
    _ ≤ conjugatingWeight a R x*(‖iteratedFDeriv ℝ m A₀ x‖+‖iteratedFDeriv ℝ m A₁ x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) χ
    _ ≤ cap := by rw [mul_add]; exact (add_le_add (pPoint x) (qPoint x)).trans_eq pay

end ChaplyginBlowup.Seed
