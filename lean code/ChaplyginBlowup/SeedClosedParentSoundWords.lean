import ChaplyginBlowup.OuterSeedFirstPacketVelocityWords
import ChaplyginBlowup.SeedClosedVelocityTensorGrades
import ChaplyginBlowup.ProfileTotalJetProduct

/-! The actual parent sound speed and its full sound state supply the
closed time grades used by the first longitudinal source. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

set_option maxHeartbeats 10500000 in
/-- The same parent state's weighted traces give both the sound speed
tensors and the full pointwise space-angle arrays through time grade two. -/
theorem WeightedSeedStateClass.closed_parent_sound_words {T aw R B : ℝ} {f : Flow}
    (hT : 0 < T) (haw : 0 ≤ aw) (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let c (z : SpaceTime) := (f.ρ z.1 z.2)⁻¹
    let W (z : SpaceTime) : SoundState := (f.v z.1 z.2,c z)
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ B+2*Real.log 2 ∧
      ProfileTotalJetBound T c 2 0 A r (fun _ => H) ∧
      ∀ (t : I) j, j ≤ 2 → ∀ m x,
        ‖orderedWordJet transverseLabelAngleAxis
          (profileSlabTimeSlice T (profileSoundFibre (W ∘ Prod.fst)) j t) x m‖ ≤ H*weight (m+j) A r := by
  intro I c W
  let S := I ×ˢ (univ : Set Space)
  let F := flowSoundField f
  let U := soundFibreEquiv ∘ W
  have hU : ContDiffOn ℝ ∞ U S := soundFibreEquiv.contDiff.comp_contDiffOn smooth
  have hF : ContDiffOn ℝ ∞ F S :=
    energyPairMap.contDiff.comp_contDiffOn ((smooth.snd.sub contDiffOn_const).prodMk smooth.fst)
  have hRaw : U = fun z => soundRest+F z := by
    funext z
    change energyPairMap (c z,f.v z.1 z.2) = energyPairMap (1,0)+energyPairMap (c z-1,f.v z.1 z.2)
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hRest : ‖soundRest‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(1:ℝ)‖^2+‖(0:Space)‖^2) = 1
    norm_num
  have h := state.closed_time_representatives hT smooth
  rcases h with ⟨ζ,H,r,A,_,_,_,read,hH,hr,hA,hLog,est⟩
  have hSlice (i : Fin 3) (t : I) : profileSlabTimeSlice T F i.val t = ζ i t := by
    funext x
    change iteratedDerivWithin i.val (fun s => F (s,x)) I t = ζ i t x
    rw [← orderedDerivativeWithin_slab_timeSlice hT hF]
    have he := read t x
    fin_cases i
    · exact he.1.symm
    · exact he.2.1.symm
    · exact he.2.2.symm
  have hCap (i : Fin 3) (t : I) (m : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ m (profileSlabTimeSlice T F i.val t) x‖ ≤ H*weight m A r := by
    rw [hSlice]
    have hWeight : 1 ≤ conjugatingWeight aw R x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact (le_mul_of_one_le_left (norm_nonneg _) hWeight).trans
      (by simpa only [weight,mul_assoc] using (est i m t).2.2 x)
  have hCapU (t : I) (j : ℕ) (hj : j ≤ 2) (m : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ m (profileSlabTimeSlice T U j t) x‖ ≤ (H+1)*weight m A r := by
    let i : Fin 3 := ⟨j,by omega⟩
    have budget := hCap i t m x
    have hW : 0 ≤ weight m A r := by unfold weight; positivity
    by_cases hj₀ : j = 0
    · subst j
      have hId : profileSlabTimeSlice T U 0 t = fun y => soundRest+profileSlabTimeSlice T F 0 t y := by
        funext y
        exact congrFun hRaw (t,y)
      rw [hId]
      by_cases hm : m = 0
      · subst m
        rw [norm_iteratedFDeriv_zero]
        have hB : ‖profileSlabTimeSlice T F 0 t x‖ ≤ H := by
          have h := hCap (0 : Fin 3) t 0 x
          simpa [norm_iteratedFDeriv_zero,weight] using h
        have hNorm := (norm_add_le soundRest (profileSlabTimeSlice T F 0 t x)).trans (add_le_add hRest.le hB)
        simpa [weight,add_comm] using hNorm
      · let G := profileSlabTimeSlice T F 0 t
        have hG := profileSlabTimeSlice_contDiff hT hF 0 t
        have hSmooth := (hG.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffAt (x := x)
        change ‖iteratedFDeriv ℝ m ((fun _ => soundRest) + G) x‖ ≤ _
        rw [iteratedFDeriv_add_apply contDiffAt_const hSmooth,iteratedFDeriv_const_of_ne hm,Pi.zero_apply,zero_add]
        exact budget.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW)
    · have hId : profileSlabTimeSlice T U j t = profileSlabTimeSlice T F j t := by
        funext y
        rw [hRaw]
        change iteratedDerivWithin j (fun s => soundRest+F (s,y)) I t = _
        exact iteratedDerivWithin_const_add (Nat.pos_of_ne_zero hj₀) soundRest
      rw [hId]
      exact budget.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW)
  have hr₂ : 1 ≤ 2*r := by linarith only [hr]
  have hH₂ : 1 ≤ H+1 := by linarith only [hH]
  have hLogH : Real.log (H+1) ≤ Real.log 2+Real.log H := by
    rw [← Real.log_mul (by norm_num) (zero_lt_one.trans_le hH).ne']
    exact Real.log_le_log (zero_lt_one.trans_le hH₂) (by linarith only [hH])
  have hLogr : Real.log (2*r) = Real.log 2+Real.log r :=
    Real.log_mul (by norm_num) (zero_lt_one.trans_le hr).ne'
  have hB : Real.log (H+1)+Real.log (2*r)+A ≤ B+2*Real.log 2 := by
    rw [hLogr]
    linarith only [hLog,hLogH]
  have hH₀ : 0 ≤ H+1 := zero_le_one.trans hH₂
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hRadius : r ≤ 2*r := by linarith only [hr]
  refine ⟨H+1,2*r,A,hH₂,hr₂,hA,hB,?_,?_⟩
  · intro t j hj x m
    let L := WithLp.fstL 2 ℝ ℝ Space
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
      change ‖y.fst‖ ≤ 1*‖y‖
      simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y
    have hc : c = L ∘ U := rfl
    have hcSlice := profileSlabTimeSlice_map hT L hU j t
    have hs := profileSlabTimeSlice_contDiff hT hU j t
    rw [hc,hcSlice,L.iteratedFDeriv_comp_left hs.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
    have hOrder := weight_mono_order hA hr (Nat.le_add_right m j)
    have hR : weight (m+j) A r ≤ weight (m+j) A (2*r) := by unfold weight; gcongr
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
        ((hCapU t j hj m x).trans (mul_le_mul_of_nonneg_left (hOrder.trans hR) hH₀)))
  · intro t j hj m x
    let Fst := ContinuousLinearMap.fst ℝ Space ℝ
    let f₀ := profileSlabTimeSlice T U j t
    have hSmooth : ContDiff ℝ ∞ f₀ := profileSlabTimeSlice_contDiff hT hU j t
    change ‖orderedWordJet transverseLabelAngleAxis (f₀ ∘ Fst) x m‖ ≤ _
    have hOp : ‖Fst‖ ≤ 1 := norm_fst_le ℝ Space ℝ
    have hFD : ‖iteratedFDeriv ℝ m (f₀ ∘ Fst) x‖ ≤ ‖iteratedFDeriv ℝ m f₀ (Fst x)‖ := by
      rw [Fst.iteratedFDeriv_comp_right hSmooth x (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
      refine ((iteratedFDeriv ℝ m f₀ (Fst x)).norm_compContinuousLinearMap_le (fun _ => Fst)).trans ?_
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hOp)
    have hJets := norm_labelAngle_jet_le_iteratedFDeriv (hSmooth.comp Fst.contDiff) x m
    have h2 : (2:ℝ)^m*‖iteratedFDeriv ℝ m (f₀ ∘ Fst) x‖ ≤ (2:ℝ)^m*((H+1)*weight m A r) :=
      mul_le_mul_of_nonneg_left (hFD.trans (hCapU t j hj m (Fst x))) (by positivity)
    have hPaid : (2:ℝ)^m*((H+1)*weight m A r) = (H+1)*weight m A (2*r) := by
      simp only [weight,mul_pow]
      ring
    exact (hJets.trans (h2.trans_eq hPaid)).trans
      (mul_le_mul_of_nonneg_left (weight_mono_order hA hr₂ (Nat.le_add_right m j)) hH₀)

end ChaplyginBlowup.Seed
