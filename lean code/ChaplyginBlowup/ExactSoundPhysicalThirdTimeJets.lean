import ChaplyginBlowup.ExactSoundPhysicalThirdTimeRate
import ChaplyginBlowup.SeedWeightedSpatialJets
import ChaplyginBlowup.SeedWeightedSpatialGradientJets
import ChaplyginBlowup.SeedInversePositionProductJets

/-! Recover the additional physical state time grade from the exact
equation. This is the last-paragraph recursion of Lemma 5.5 used before
supplying the strong highest time traces of a finite phase graph. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

private theorem spatialJets_contract {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a R A r B : ℝ} {U : Space → E} (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (smooth : ContDiff ℝ ∞ U) (h : WeightedSpatialJets a R A r B U) :
    WeightedSpatialJets a R A r B (L ∘ U) := by
  intro m
  let V := iteratedFDeriv ℝ m U
  let W := iteratedFDeriv ℝ m (L ∘ U)
  let ν := densityMeasure fun x => conjugatingWeight a R x^2
  obtain ⟨hm,hn,hp⟩ := h m
  have hW : AEStronglyMeasurable W ν :=
    (contDiff_infty.mp (L.contDiff.comp smooth) m).continuous_iteratedFDeriv'.aestronglyMeasurable
  have bound (x : Space) : ‖W x‖ ≤ ‖V x‖ :=
    (L.norm_iteratedFDeriv_comp_left smooth.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  refine ⟨hm.of_le hW (Eventually.of_forall bound),?_,?_⟩
  · exact ((lpNorm_mono_real hm.norm bound).trans_eq (lpNorm_norm hm.1 2)).trans hn
  · intro x
    exact (mul_le_mul_of_nonneg_left (bound x) (conjugatingWeight_pos a R x).le).trans (hp x)

private theorem spatialJets_add {a R A r B C : ℝ} {U V : Space → AcousticFibre}
    (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V)
    (u : WeightedSpatialJets a R A r B U) (v : WeightedSpatialJets a R A r C V) :
    WeightedSpatialJets a R A r (B+C) (U+V) := by
  intro m
  rw [iteratedFDeriv_add (contDiff_infty.mp su m) (contDiff_infty.mp sv m)]
  obtain ⟨um,un,up⟩ := u m
  obtain ⟨vm,vn,vp⟩ := v m
  refine ⟨um.add vm,(lpNorm_add_le um (by norm_num)).trans
    ((add_le_add un vn).trans_eq (add_mul _ _ _).symm),?_⟩
  intro x
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (conjugatingWeight_pos a R x).le).trans
    ((mul_add _ _ _).le.trans ((add_le_add (up x) (vp x)).trans_eq (add_mul _ _ _).symm))

private theorem spatialJets_double {a R A r B : ℝ} {U : Space → AcousticFibre}
    (sm : ContDiff ℝ ∞ U) (u : WeightedSpatialJets a R A r B U) :
    WeightedSpatialJets a R A r (2*B) ((2:ℝ) • U) := by
  intro m
  have h : iteratedFDeriv ℝ m ((2:ℝ) • U) = (2:ℝ) • iteratedFDeriv ℝ m U :=
    funext fun x => iteratedFDeriv_const_smul_apply ((contDiff_infty.mp sm m).contDiffAt (x := x))
  rw [h]
  obtain ⟨um,un,up⟩ := u m
  refine ⟨um.const_smul _,?_,?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left un (by norm_num)).trans_eq (by ring)
  · intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = 2*(conjugatingWeight a R x*‖iteratedFDeriv ℝ m U x‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (up x) (by norm_num)).trans_eq (by ring)

set_option maxHeartbeats 13000000 in
theorem exists_weighted_third_time_jets_of_exact_sound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R H A r : ℝ} {f : Flow},
    0 ≤ a → 1 ≤ H → 0 ≤ A → 1 ≤ r → SolvesOn f T →
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Z := flowSoundField f
    let D (j : Fin 3) (t : I) (x : Space) := iteratedDerivWithin j.val (fun s => Z (s,x)) I (t:ℝ)
    let M := 72*(H+‖soundRest‖)*(H*r*Real.exp (C*(1+A)*(2:ℝ)^16))
    let A' := A+(1+A)
    ContDiffOn ℝ ∞ Z S →
    (∀ (j : Fin 3) (t : I), WeightedSpatialJets a R A r H (D j t)) →
    ∀ t : I, WeightedSpatialJets a R A' r M
      (fun x => iteratedDerivWithin 3 (fun s => Z (s,x)) I (t:ℝ)) := by
  obtain ⟨C,hC,shift⟩ := exists_spatial_gradient_shift_cost
  refine ⟨C,hC,?_⟩
  intro T a R H A r f ha hH hA hr solution I S Z D M A' smooth data t
  let H₁ := H*r*Real.exp (C*(1+A)*(2:ℝ)^16)
  let H₂ := 2*(H+‖soundRest‖)
  have hH₀ := zero_le_one.trans hH
  have hr₀ := zero_le_one.trans hr
  have exp₀ : 0 ≤ A' := by dsimp only [A']; positivity
  obtain ⟨s₁,s₂⟩ := closed_slab_first_two_time_derivatives solution.positiveTime smooth
  have slice {U : SpaceTime → AcousticFibre} (hU : ContDiffOn ℝ ∞ U S) :
      ContDiff ℝ ∞ (fun x => U (t,x)) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sD (j : Fin 3) : ContDiff ℝ ∞ (D j t) := by
    fin_cases j
    · exact slice smooth
    · change ContDiff ℝ ∞ (fun x => iteratedDerivWithin 1 (fun s => Z (s,x)) I (t:ℝ))
      simpa only [iteratedDerivWithin_one] using slice s₁
    · change ContDiff ℝ ∞ (fun x => iteratedDerivWithin 2 (fun s => Z (s,x)) I (t:ℝ))
      simpa only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one] using slice s₂
  have weightOne (m : ℕ) : 1 ≤ weight m A' r := by
    unfold weight
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
       (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos m)))
      (Real.one_le_exp (by positivity))
  have point (j : Fin 3) (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m (D j t) x‖ ≤ H*weight m A' r := by
    have hω : 1 ≤ conjugatingWeight a R x :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have promote := (data j t).mono (A' := A') (r' := r) (M' := H)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1+A)) hr₀ le_rfl hH₀ le_rfl
    exact (le_mul_of_one_le_left (norm_nonneg _) hω).trans ((promote m).2.2 x)
  let V (j : Fin 3) := if j = 0 then (fun x => soundRest + D j t x) else D j t
  have sV (j : Fin 3) : ContDiff ℝ ∞ (V j) := by
    dsimp only [V]
    split
    · exact contDiff_const.add (sD _)
    · exact sD _
  have vCap (j : Fin 3) (m : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ m (V j) x‖ ≤ (H+‖soundRest‖)*weight m A' r := by
    have cmp : H*weight m A' r ≤ (H+‖soundRest‖)*weight m A' r :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (zero_le_one.trans (weightOne m))
    dsimp only [V]
    split
    · change ‖iteratedFDeriv ℝ m ((fun _ : Space => soundRest)+D j t) x‖ ≤ _
      rw [iteratedFDeriv_add contDiff_const (contDiff_infty.mp (sD j) m),Pi.add_apply]
      have hRest : ‖iteratedFDeriv ℝ m (fun _ : Space => soundRest) x‖ ≤ ‖soundRest‖ := by
        cases m
        · rw [norm_iteratedFDeriv_zero]
        · simpa only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero] using (norm_nonneg soundRest)
      exact (norm_add_le _ _).trans
        ((add_le_add ((hRest.trans (le_mul_of_one_le_right (norm_nonneg _) (weightOne m)))) (point j m x)).trans_eq (by ring))
    · exact (point j m x).trans cmp
  let J (i j : Fin 3) (x : Space) := fderiv ℝ (D j t) x (axis i)
  have sJ (i j : Fin 3) : ContDiff ℝ ∞ (J i j) :=
    (ContinuousLinearMap.apply ℝ AcousticFibre (axis i)).contDiff.comp ((sD j).fderiv_right (m := ∞) (by simp))
  have wJ (i j : Fin 3) : WeightedSpatialJets a R A' r H₁ (J i j) := by
    let eval := ContinuousLinearMap.apply ℝ AcousticFibre (axis i)
    have hn : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
    have cap : ‖eval‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro L
      change ‖L (axis i)‖ ≤ 1*‖L‖
      exact (L.le_opNorm _).trans_eq (by rw [hn,mul_one,one_mul])
    have grad : WeightedSpatialJets a R A' r H₁ (fderiv ℝ (D j t)) := by
      intro m
      obtain ⟨mem,size,bound⟩ := weighted_spatial_gradient_jet (sD j) m (data j t (m+1))
      have pay : H*weight (m+1) A r ≤ H₁*weight m A' r :=
        (mul_le_mul_of_nonneg_left (shift A r hA hr m) hH₀).trans_eq (by dsimp only [H₁]; ring)
      exact ⟨mem,size.trans pay,fun x => (bound x).trans pay⟩
    exact spatialJets_contract eval cap ((sD j).fderiv_right (m := ∞) (by simp)) grad
  let F (i j k : Fin 3) (x : Space) := (soundPrincipal (axis i) (V j x)) (J i k x)
  have sF (i j k : Fin 3) : ContDiff ℝ ∞ (F i j k) :=
    (((soundPrincipal (axis i)).contDiff).comp (sV j)).clm_apply (sJ i k)
  have capF (i j k : Fin 3) : WeightedSpatialJets a R A' r (3*H₂*H₁) (F i j k) := by
    let L := soundPrincipal (axis i)
    let w := L ∘ V j
    have sw : ContDiff ℝ ∞ w := L.contDiff.comp (sV j)
    have normL : ‖L‖ ≤ 2 := (soundPrincipal_norm_le (axis i)).trans_eq (by simp [axis,PiLp.norm_single])
    have W (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m w x‖ ≤ H₂*weight m A' r := calc
      _ ≤ ‖L‖*‖iteratedFDeriv ℝ m (V j) x‖ := L.norm_iteratedFDeriv_comp_left
        (sV j).contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
      _ ≤ (2:ℝ)*((H+‖soundRest‖)*weight m A' r) :=
        mul_le_mul normL (vCap j m x) (norm_nonneg _) (by norm_num)
      _ = _ := by dsimp only [H₂]; ring
    intro m
    simpa only [F,w,L,max_self,ContinuousLinearMap.id_apply,Function.comp_apply] using
      weighted_bilinear_spatial_product_jets (ContinuousLinearMap.id ℝ (AcousticFibre →L[ℝ] AcousticFibre))
        ContinuousLinearMap.norm_id_le sw (sJ i k) (show 0 ≤ H₁ by positivity)
        (show 0 ≤ H₂ by positivity) hr₀ hr₀ exp₀ W (wJ i k) m
  let U (i : Fin 3) := F i 2 0+(2:ℝ) • F i 1 1+F i 0 2
  have smoothU (i : Fin 3) : ContDiff ℝ ∞ (U i) :=
    ((sF i 2 0).add ((sF i 1 1).const_smul (2:ℝ))).add (sF i 0 2)
  let c := 3*H₂*H₁
  have boundU (i : Fin 3) : WeightedSpatialJets a R A' r (c+2*c+c) (U i) :=
    spatialJets_add ((sF i 2 0).add ((sF i 1 1).const_smul (2:ℝ))) (sF i 0 2)
      (spatialJets_add (sF i 2 0) ((sF i 1 1).const_smul (2:ℝ)) (capF i 2 0) (spatialJets_double (sF i 1 1) (capF i 1 1)))
      (capF i 0 2)
  have hAll : WeightedSpatialJets a R A' r M (U 0+U 1+U 2) := by
    have eq : M = (c+2*c+c)+(c+2*c+c)+(c+2*c+c) := by dsimp only [M,c,H₂,H₁]; ring
    rw [eq]
    exact spatialJets_add ((smoothU 0).add (smoothU 1)) (smoothU 2)
      (spatialJets_add (smoothU 0) (smoothU 1) (boundU 0) (boundU 1)) (boundU 2)
  have rate (x : Space) := flowSoundField_third_time_rate solution smooth t x
  have read : (fun x => iteratedDerivWithin 3 (fun q => Z (q,x)) I (t:ℝ)) = U 0+U 1+U 2 := by
    funext x
    rw [iteratedDerivWithin_succ (n := 2),iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one]
    have exactRate := (rate x).derivWithin (uniqueDiffOn_Icc solution.positiveTime t t.property)
    change _ = _
    rw [exactRate,Fin.sum_univ_three]
    simp only [U,Pi.add_apply,Pi.smul_apply,F,V,J,D,Z,I,
      if_neg (show (2:Fin 3) ≠ 0 by decide),if_neg (show (1:Fin 3) ≠ 0 by decide),if_true,
      show (0:Fin 3).val = 0 from rfl,show (1:Fin 3).val = 1 from rfl,show (2:Fin 3).val = 2 from rfl,
      iteratedDerivWithin_zero,iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one]
  rw [read]
  exact hAll

end ChaplyginBlowup.Seed
