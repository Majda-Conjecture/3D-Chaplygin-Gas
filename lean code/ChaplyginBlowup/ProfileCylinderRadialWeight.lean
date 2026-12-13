import ChaplyginBlowup.ConjugatingOrderedWordL2
import ChaplyginBlowup.ProfileCylinderTensorReadout
import ChaplyginBlowup.CoordinateJetNorm

/-! Put the original radial weight inside the physical profile before
phase evaluation. The angular variable adds no derivative to that
weight and no spatial support is required. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight
open Sobolev (norm_iteratedFDeriv_le_sum_coordinateJets coordinateJet)

set_option maxHeartbeats 7000000 in
theorem norm_cylinder_radialWeight_wordJet_le_relative
    {a R A r : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 33 ≤ A) (hr : 1 ≤ r)
    (m : ℕ) (z : Space × ℝ) :
    let χ (y : Space × ℝ) := conjugatingWeight a R y.1
    ‖orderedWordJet transverseLabelAngleAxis χ z m‖ ≤ χ z*weight m A (6*r) := by
  intro χ
  let w := conjugatingWeight a R
  let L := fst ℝ Space ℝ
  have hw : ContDiff ℝ ∞ w := conjugatingWeight_contDiff a R
  have hχ : ContDiff ℝ ∞ χ := hw.comp L.contDiff
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    change ‖v.1‖ ≤ 1*‖v‖
    simpa only [one_mul] using norm_fst_le v
  have hTensor : ‖iteratedFDeriv ℝ m χ z‖ ≤ ‖iteratedFDeriv ℝ m w z.1‖ := by
    change ‖iteratedFDeriv ℝ m (w ∘ L) z‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hw z
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by
        simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          pow_le_one₀ (norm_nonneg L) hL (n := m)))
  have hCoord (i : Fin m → Fin 3) :
      ‖coordinateJet w (List.ofFn i) z.1‖ ≤ ‖orderedWordJet axis w z.1 m‖ := by
    rw [coordinateJet,List.map_ofFn]
    exact PiLp.norm_apply_le (orderedWordJet axis w z.1 m) i
  have hSum : ‖iteratedFDeriv ℝ m w z.1‖ ≤ (3:ℝ)^m*‖orderedWordJet axis w z.1 m‖ := by
    refine (norm_iteratedFDeriv_le_sum_coordinateJets hw m z.1).trans
      ((sum_le_sum fun i _ => hCoord i).trans_eq ?_)
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hWord := norm_orderedWordJet_conjugatingWeight_le_relativeWeight ha hR hA hr m z.1
  refine (norm_labelAngle_jet_le_iteratedFDeriv hχ z m).trans
    ((mul_le_mul_of_nonneg_left
      (hTensor.trans (hSum.trans (mul_le_mul_of_nonneg_left hWord (by positivity)))) (by positivity)).trans_eq ?_)
  change (2:ℝ)^m*((3:ℝ)^m*(w z.1*weight m A r)) = w z.1*weight m A (6*r)
  rw [show (6:ℝ) = 2*3 by norm_num]
  simp only [weight,mul_pow]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 13500000 in
/-- The mixed words of the actual radially weighted cylinder, measured
with ordinary product measure. Relative derivatives keep the same
physical radius and spend only fixed derivative-class factors. -/
theorem profileCylinder_radialWeight_mixedWord_le
    {T a R A r H : ℝ} (hT : 0 < T) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hH : 0 ≤ H)
    (F : ℝ × (Space × ℝ) → E) (t : Icc (0:ℝ) T) (m k o : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let χ (x : Space × ℝ) := conjugatingWeight a R x.1
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
    ContDiffOn ℝ ∞ F S →
    (∀ i ≤ m, let U := profileSlabTimeWordJet d 1 F k t i
      MemLp U 2 (profileCylinderMeasure a R) ∧ lpNorm U 2 (profileCylinderMeasure a R) ≤ H*weight (i+k+o) A r) →
    let W := profileSlabTimeWordJet d 1 (fun z => χ z.2 • F z) k t m
    MemLp W 2 ν ∧ lpNorm W 2 ν ≤ 3*H*weight (m+k+o) (max A 33) (6*r) := by
  intro I S d χ ν hF hInput W
  let A' := max A 33
  let r' := 6*r
  let u := profileSlabTimeSlice T F k t
  let X (i : ℕ) (x : Space × ℝ) := orderedWordJet d u x i
  let Y (i : ℕ) (x : Space × ℝ) := χ x • X i x
  let b (i : ℕ) := weight i A' r'
  let L : ℝ →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E)
  let B := L ∘ χ
  have hu : ContDiff ℝ ∞ u := profileSlabTimeSlice_contDiff hT hF k t
  have hχ : ContDiff ℝ ∞ χ := (conjugatingWeight_contDiff a R).comp contDiff_fst
  have hχ₀ (x : Space × ℝ) : 0 ≤ χ x := (conjugatingWeight_pos a R x.1).le
  have hB : ContDiff ℝ ∞ B := L.contDiff.comp hχ
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖x • ContinuousLinearMap.id ℝ E‖ ≤ _
    rw [norm_smul,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have hB₀ (x : Space × ℝ) : ‖B x‖ ≤ χ x := by
    refine (L.le_opNorm (χ x)).trans ?_
    rw [Real.norm_of_nonneg (hχ₀ x)]
    exact mul_le_of_le_one_left (hχ₀ x) hL
  have hBJet (i : ℕ) (x : Space × ℝ) : ‖orderedWordJet d B x i‖ ≤ χ x*b i :=
    (norm_orderedWordJet_map_le d L hχ i x).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (norm_cylinder_radialWeight_wordJet_le_relative ha hR (le_max_right _ _) hr i x))
  have hSub : r ≤ r' := by dsimp only [r']; linarith
  have hr' : 0 ≤ r' := (zero_le_one.trans hr).trans hSub
  have hA' : 0 ≤ A' := hA.trans (le_max_left _ _)
  have hb (i : ℕ) : 0 ≤ b i := by dsimp only [b,weight]; positivity
  have hCarry (i : ℕ) (hi : i ≤ m) : MemLp (Y i) 2 ν ∧
      lpNorm (Y i) 2 ν ≤ H*weight (i+k+o) A' r' := by
    have hc : Continuous (X i) := by
      simpa only [one_smul] using continuous_orderedWordJet_smul d 1 hu i
    have hInput' : MemLp (X i) 2 (profileCylinderMeasure a R) ∧
        lpNorm (X i) 2 (profileCylinderMeasure a R) ≤ H*weight (i+k+o) A r := by
      have he : profileSlabTimeWordJet d 1 F k t i = X i := by
        funext x
        exact one_smul ℝ (X i x)
      rw [← he]
      exact hInput i hi
    obtain ⟨hm,he⟩ := profileCylinder_memLp_weight_smul_two hc hInput'.1
    refine ⟨hm,he.trans_le (hInput'.2.trans (mul_le_mul_of_nonneg_left ?_ hH))⟩
    unfold weight
    gcongr
    exact le_max_left _ _
  have hSlice : profileSlabTimeSlice T (fun z => χ z.2 • F z) k t = fun x => χ x • u x := by
    funext x
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,mem_univ _⟩
    exact iteratedDerivWithin_fun_const_smul t.property (uniqueDiffOn_Icc hT) (χ x)
      (contDiffOn_infty.mp (hF.comp hPath.contDiffOn hMap) k _ t.property)
  have heW : W = fun x => orderedWordJet d (fun y => χ y • u y) x m := by
    change (fun x => 1 • orderedWordJet d (profileSlabTimeSlice T (fun z => χ z.2 • F z) k t) x m) = _
    simp only [hSlice,one_smul]
  have hW : AEStronglyMeasurable W ν := by
    rw [heW]
    have hχu : ContDiff ℝ ∞ (fun y => χ y • u y) := hχ.smul hu
    simpa only [one_smul] using (continuous_orderedWordJet_smul d 1 hχu m).aestronglyMeasurable
  have hPoint (x : Space × ℝ) : ‖W x‖ ≤ ‖Y m x‖ + ∑ i ∈ range m,
      ((m.choose (i+1):ℝ)*b (i+1))*‖Y (m-(i+1)) x‖ := by
    rw [heW]
    have hs := norm_smul_orderedWordJet_clm_apply_le isOpen_univ (mem_univ x)
      d B u hB.contDiffOn hu.contDiffOn 1 m
    rw [show (fun y => B y (u y)) = fun y => χ y • u y from rfl,one_smul] at hs
    refine hs.trans (add_le_add ?_ (sum_le_sum fun i _ => ?_))
    · simpa only [Y,norm_smul,Real.norm_of_nonneg (hχ₀ x),one_smul] using
        mul_le_mul_of_nonneg_right (hB₀ x) (norm_nonneg (X m x))
    · calc
        _ ≤ ((m.choose (i+1):ℝ)*(χ x*b (i+1)))*‖X (m-(i+1)) x‖ := by
          simpa only [one_smul] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hBJet (i+1) x) (Nat.cast_nonneg _))
            (norm_nonneg (X (m-(i+1)) x))
        _ = _ := by simp only [Y,norm_smul,Real.norm_of_nonneg (hχ₀ x)]; ring
  obtain ⟨hMem,hBound⟩ := memLp_and_lpNorm_le_of_orderedLeibniz (by norm_num : (1:ℝ≥0∞) ≤ 2)
    m W (Y m) Y b hW (hCarry m le_rfl).1 (fun i hi => (hCarry i hi.le).1) hb hPoint
  refine ⟨hMem,hBound.trans ?_⟩
  let term (i : ℕ) := (m.choose i:ℝ)*b i*(H*weight (m-i+k+o) A' r')
  have hTerms : lpNorm (Y m) 2 ν + ∑ i ∈ range m,
      ((m.choose (i+1):ℝ)*b (i+1))*lpNorm (Y (m-(i+1))) 2 ν ≤ ∑ i ∈ range (m+1), term i := by
    rw [sum_range_succ']
    have hZero : term 0 = H*weight (m+k+o) A' r' := by simp [term,b,weight]
    rw [hZero]
    refine (add_le_add (hCarry m le_rfl).2 (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hCarry _ (Nat.sub_le _ _)).2
        (mul_nonneg (Nat.cast_nonneg _) (hb _)))).trans_eq (add_comm _ _)
  refine hTerms.trans ?_
  have hSplit := sum_mixedLeibniz_split_weights_le hA' hr' m k 0 0 o (Nat.zero_le _)
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,add_zero,Nat.sub_zero] at hSplit
  calc
    _ = H * ∑ i ∈ range (m+1), (m.choose i:ℝ)*weight i A' r'*weight (m-i+k+o) A' r' := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by dsimp only [term,b]; ring
    _ ≤ H * (3 * weight (m+k+o) A' r') := mul_le_mul_of_nonneg_left hSplit hH
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
