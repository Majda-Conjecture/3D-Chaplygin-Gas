import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual
import ChaplyginBlowup.SoundProfileInductivePointwise
import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! Recover finite time grades of the same exact parent's weighted spatial
arrays from the closed sound equation. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 9500000 in
/-- The next closed time slice of the parent perturbation is the negative
of its slow spatial product with the full parent state. -/
theorem closedParentSound_timeSlice_succ {T : ℝ} (hT : 0 < T) (W : SpaceTime → SoundState) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let M (z : SpaceTime) := W z-((0,1):SoundState)
    ContDiffOn ℝ ∞ W S →
    EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S →
    ∀ (t : I) j,
      profileSlabTimeSlice T (profileSoundFibre (M ∘ Prod.fst)) (j+1) t =
        -(profileSlabTimeSlice T (profileSoundFibre
          (closedProfileSpatialProduct T (W ∘ Prod.fst) (M ∘ Prod.fst))) j t) := by
  intro I S M hW hEq t j
  let Ω := S ×ˢ (univ : Set ℝ)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hM : ContDiffOn ℝ ∞ M S := hW.sub contDiffOn_const
  funext x
  have hRate (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun u => profileSoundFibre (M ∘ Prod.fst) (u,x))
        (-(profileSoundFibre (closedProfileSpatialProduct T (W ∘ Prod.fst) (M ∘ Prod.fst)) (s,x))) I s := by
    let w : SpaceTime := (s,x.1)
    have hw : w ∈ S := ⟨hs,mem_univ _⟩
    have hMder : fderivWithin ℝ M S w = fderivWithin ℝ W S w := fderivWithin_sub_const _
    have hLift : (fderivWithin ℝ (M ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime)) Ω (w,x.2)).comp
        (inl ℝ SpaceTime ℝ) = fderivWithin ℝ W S w := by
      have hFst : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ hz => hz.1
      have hd := ((hM.differentiableOn (by simp)) w hw).hasFDerivWithinAt.comp (w,x.2)
        (fst ℝ SpaceTime ℝ).hasFDerivAt.hasFDerivWithinAt hFst
      rw [show fderivWithin ℝ (M ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime)) Ω (w,x.2) =
        (fderivWithin ℝ M S w).comp (fst ℝ SpaceTime ℝ) from hd.fderivWithin (hΩ _ ⟨hw,mem_univ _⟩)]
      rw [hMder]
      rfl
    have hResidual := hEq hw
    change fderivWithin ℝ W S w (1,0)+soundSpaceOperator (W w) (fderivWithin ℝ W S w) = 0 at hResidual
    have hTime : fderivWithin ℝ M S w (1,0) =
        -closedProfileSpatialProduct T (W ∘ Prod.fst) (M ∘ Prod.fst) (w,x.2) := by
      rw [hMder,closedProfileSpatialProduct,hLift]
      exact eq_neg_of_add_eq_zero_left hResidual
    have hPath : HasDerivWithinAt (fun u : ℝ => (u,x.1)) ((1,0):SpaceTime) I s :=
      (hasDerivAt_id s).hasDerivWithinAt.prodMk (hasDerivWithinAt_const s I x.1)
    have hMaps : MapsTo (fun u : ℝ => (u,x.1)) I S := fun u hu => ⟨hu,mem_univ _⟩
    have hD := ((hM.differentiableOn (by simp)) w hw).hasFDerivWithinAt.comp_hasDerivWithinAt s hPath hMaps
    have hOut : HasDerivWithinAt (fun u => profileSoundFibre (M ∘ Prod.fst) (u,x))
        (soundFibreEquiv (fderivWithin ℝ M S w (1,0))) I s :=
      soundFibreEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hD
    rw [hTime, map_neg] at hOut
    exact hOut
  change iteratedDerivWithin (j+1) (fun u => profileSoundFibre (M ∘ Prod.fst) (u,x)) I t =
    -iteratedDerivWithin j (fun u => profileSoundFibre
      (closedProfileSpatialProduct T (W ∘ Prod.fst) (M ∘ Prod.fst)) (u,x)) I t
  rw [iteratedDerivWithin_succ', ← iteratedDerivWithin_neg]
  exact iteratedDerivWithin_congr (fun u hu => (hRate u hu).derivWithin (uniqueDiffOn_Icc hT u hu))
    t.property

set_option maxHeartbeats 14500000 in
private theorem closedParentSound_word_le_of_perturbation {T R A r H : ℝ}
    (hT : 0 < T) (hr : 1 ≤ r) (W : SpaceTime → SoundState)
    (hW : ContDiffOn ℝ ∞ W (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) (j m : ℕ) :
    let M (z : SpaceTime) := W z-((0,1):SoundState)
    let L := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (M ∘ Prod.fst)) j t m
    MemLp L ∞ (profileCylinderMeasure 0 R) → lpNorm L ∞ (profileCylinderMeasure 0 R) ≤ H*weight (m+j) A r →
    ∀ x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (W ∘ Prod.fst)) j t) x m‖ ≤ (H+1)*weight (m+j) A r := by
  intro M L hMem hCap x
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let F := profileSoundFibre (M ∘ Prod.fst)
  let U := profileSoundFibre (W ∘ Prod.fst)
  let d := transverseLabelAngleAxis
  have hMf : ContDiffOn ℝ ∞ (M ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime)) Ω :=
    (hW.sub contDiffOn_const).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hF := profileSoundFibre_contDiffOn hMf
  have hPoint := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT F hF
    (fun _ _ _ => rfl) t j m 1 hMem hCap x
  change ‖(1:ℝ) • orderedWordJet d (profileSlabTimeSlice T F j t) x m‖ ≤ _ at hPoint
  rw [one_smul] at hPoint
  have hRaw : U = fun z => soundRest + F z := by
    funext z
    change soundFibreEquiv (W (z.1,z.2.1)) =
      soundFibreEquiv ((0,1):SoundState) + soundFibreEquiv (W (z.1,z.2.1) - ((0,1):SoundState))
    rw [← map_add,add_sub_cancel]
  have hwt : 0 ≤ weight (m+j) A r := by unfold weight; positivity
  change ‖orderedWordJet d (profileSlabTimeSlice T U j t) x m‖ ≤ _
  by_cases hj : j = 0
  · subst j
    let f := profileSlabTimeSlice T F 0 t
    have hf := profileSlabTimeSlice_contDiff hT hF 0 t
    have hSlice : profileSlabTimeSlice T U 0 t = fun y => soundRest + f y :=
      funext fun y => congrFun hRaw (t,y)
    rw [hSlice]
    have hArray : orderedWordJet d (fun y => soundRest + f y) x m =
        orderedWordJet d (fun _ => soundRest) x m + orderedWordJet d f x m := by
      ext w
      exact orderedDerivative_add isOpen_univ _ contDiffOn_const hf.contDiffOn (mem_univ x)
    rw [hArray]
    have hConst : ‖orderedWordJet d (fun _ => soundRest) x m‖ ≤ weight (m+0) A r := by
      have hRest : ‖soundRest‖ = 1 := by
        rw [WithLp.prod_norm_eq_of_L2]
        change Real.sqrt (‖(1:ℝ)‖^2+‖(0:Space)‖^2) = 1
        norm_num
      have hD := norm_labelAngle_jet_le_iteratedFDeriv (u := fun _ => soundRest) contDiff_const x m
      by_cases hm : m = 0
      · subst m
        simpa [norm_iteratedFDeriv_zero,hRest,weight] using hD
      · rw [iteratedFDeriv_const_of_ne hm, Pi.zero_apply, norm_zero, mul_zero] at hD
        exact hD.trans hwt
    exact (norm_add_le _ _).trans ((add_le_add hConst hPoint).trans_eq (by ring))
  · have hSlice : profileSlabTimeSlice T U j t = profileSlabTimeSlice T F j t := by
      funext y
      rw [hRaw]
      exact iteratedDerivWithin_const_add (Nat.pos_of_ne_zero hj) soundRest
    rw [hSlice]
    exact hPoint.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hwt)

/-- Measured words of the actual perturbation on its original closed
cylinder, with the same weight at each time grade. -/
def ParentSoundCylinderWords (T a R A r H : ℝ) (q : ℕ) (W : SpaceTime → SoundState) : Prop :=
  ∀ (t : Icc (0:ℝ) T) j, j ≤ q → ∀ m,
    let M (z : SpaceTime) := W z-((0,1):SoundState)
    let J := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (M ∘ Prod.fst)) j t m
    let w := H*weight (m+j) A r
    (MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ w) ∧
    (MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ w)

/-- Read the coefficients for the exact parent equation from the same
perturbation arrays, including the rest value at time and space order zero. -/
theorem ParentSoundCylinderWords.full_state_pointwise {T a R A r H : ℝ} {q : ℕ}
    {W : SpaceTime → SoundState} (h : ParentSoundCylinderWords T a R A r H q W)
    (hT : 0 < T) (hr : 1 ≤ r)
    (hW : ContDiffOn ℝ ∞ W (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    ∀ (t : Icc (0:ℝ) T) j, j ≤ q → ∀ m x,
      ‖orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profileSoundFibre (W ∘ Prod.fst)) j t) x m‖ ≤
          (H+1)*weight (m+j) A r :=
  fun t j hj m => closedParentSound_word_le_of_perturbation hT hr W hW t j m
    (h t j hj m).2.1 (h t j hj m).2.2

set_option maxHeartbeats 16500000 in
/-- The exact closed parent equation costs one spatial derivative for
one additional time derivative, keeping the measured weight on the
perturbation. -/
theorem ParentSoundCylinderWords.succ {T a R A r H : ℝ} {q : ℕ}
    {W : SpaceTime → SoundState} (h : ParentSoundCylinderWords T a R A r H q W)
    (hT : 0 < T) (hA : 0 ≤ A) (hr : 1 ≤ r) (hH : 1 ≤ H)
    (hW : ContDiffOn ℝ ∞ W (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hEq : EqOn (fun z => soundJetResidual (W z)
      (fderivWithin ℝ W (Icc (0:ℝ) T ×ˢ (univ : Set Space)) z)) 0
      (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    ParentSoundCylinderWords T a R A r ((1+36*((q:ℝ)+1))*H^3) (q+1) W := by
  intro t j hj m M J w
  let C := (1+36*((q:ℝ)+1))*H^3
  have hH₀ := zero_le_one.trans hH
  have hH₂ : H ≤ H^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hH hH₀
  have hH₃ : H^2 ≤ H^3 := by
    simpa only [one_mul,pow_succ'] using mul_le_mul_of_nonneg_right hH (sq_nonneg H)
  have hHC : H ≤ C :=
    (hH₂.trans hH₃).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hwt : 0 ≤ weight (m+j) A r := by unfold weight; positivity
  by_cases hq : j ≤ q
  · have hOld := h t j hq m
    have hPay := mul_le_mul_of_nonneg_right hHC hwt
    exact ⟨⟨hOld.1.1,hOld.1.2.trans hPay⟩,⟨hOld.2.1,hOld.2.2.trans hPay⟩⟩
  have he : j = q+1 := by omega
  subst j
  let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  let U : SoundProfile := W ∘ Prod.fst
  let V : SoundProfile := M ∘ Prod.fst
  have hU : ContDiffOn ℝ ∞ U Ω := hW.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hV : ContDiffOn ℝ ∞ V Ω :=
    (hW.sub contDiffOn_const).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hCap (i : ℕ) (hi : i ≤ q) (l : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profileSoundFibre U) i t) x l‖ ≤
        (H+1)*weight (l+i+0) A r :=
    h.full_state_pointwise hT hr hW t i hi l x
  let F := profileSoundFibre (closedProfileSpatialProduct T U V)
  let K := profileSlabTimeWordJet transverseLabelAngleAxis 1 F q t m
  have hB {p : ℝ≥0∞} {ν : Measure (Space × ℝ)} (hp : 1 ≤ p)
      (hIn : ∀ i ≤ q, ∀ l, let Y := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre V) i t l
        MemLp Y p ν ∧ lpNorm Y p ν ≤ H*weight (l+i) A r) :
      ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set (Space × ℝ))) ∧
      MemLp K p ν ∧ lpNorm K p ν ≤ C*weight (m+(q+1)) A r := by
    have data := closedProfileSpatialProduct_mixedWord_le_totalWeight hT hp U V t m q 0 0 1
      hA (zero_le_one.trans hr) (fun _ => H+1) (fun _ => H) hU hV
      (fun _ _ => by positivity) (fun _ _ => hH₀) (fun i hi l _ => hCap i hi l)
      (fun i hi l _ => hIn i hi l)
    refine ⟨data.1,data.2.1,data.2.2.trans ?_⟩
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.add_zero,Nat.add_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
    have hTerm : (H+1)*H ≤ 2*H^3 := calc
      _ ≤ (2*H)*H := mul_le_mul_of_nonneg_right (by linarith only [hH]) hH₀
      _ = 2*H^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH₃ (by norm_num)
    calc
      _ = (18*((q:ℝ)+1))*((H+1)*H) := by ring
      _ ≤ (18*((q:ℝ)+1))*(2*H^3) := mul_le_mul_of_nonneg_left hTerm (by positivity)
      _ ≤ C := by dsimp only [C]; nlinarith only [pow_nonneg hH₀ 3]
  have hMeas := hB (by norm_num : (1:ℝ≥0∞) ≤ 2) (fun i hi l => (h t i hi l).1)
  have hTop := hB (le_top : (1:ℝ≥0∞) ≤ ⊤) (fun i hi l => (h t i hi l).2)
  have hRead : J = (-1:ℝ) • K := by
    funext x
    change (1:ℝ) • orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre V) (q+1) t) x m =
        (-1:ℝ) • ((1:ℝ) • orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F q t) x m)
    have hSlice : profileSlabTimeSlice T (profileSoundFibre V) (q+1) t =
        fun y => (-1:ℝ) • profileSlabTimeSlice T F q t y := by
      have hTime := closedParentSound_timeSlice_succ hT W hW hEq t q
      exact hTime.trans (funext fun y => (neg_one_smul ℝ _).symm)
    rw [hSlice]
    simpa only [one_smul, Pi.smul_apply] using congrFun
      (orderedWordJet_const_smul transverseLabelAngleAxis (-1) 1
        (profileSlabTimeSlice_contDiff hT hMeas.1 q t) m) x
  rw [hRead]
  refine ⟨⟨hMeas.2.1.const_smul _, ?_⟩, ⟨hTop.2.1.const_smul _, ?_⟩⟩
  · simpa only [lpNorm_const_smul, nnnorm_neg, nnnorm_one, NNReal.coe_one, one_mul] using hMeas.2.2
  · simpa only [lpNorm_const_smul, nnnorm_neg, nnnorm_one, NNReal.coe_one, one_mul] using hTop.2.2

end ChaplyginBlowup.Acoustic
