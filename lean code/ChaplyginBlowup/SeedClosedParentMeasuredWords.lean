import ChaplyginBlowup.ClosedParentSoundCylinderTime
import ChaplyginBlowup.SoundProfileMeanCylinderReadout
import ChaplyginBlowup.PhysicalProfileCylinderWeightRadius
import ChaplyginBlowup.OrderedWordJetFDerivBound
import ChaplyginBlowup.SeedWeightedSpatialJets

/-! Measured parent arrays on the same radius as the completed general
packet, with the finite time-grade cost fixed before the parent is chosen. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

set_option maxHeartbeats 14000000 in
private theorem closed_parent_zero_cylinder_words_of_spatial
    {T a R₀ R H r A : ℝ} {u : Flow}
    (hEst : ∀ t : Icc (0:ℝ) T, WeightedSpatialJets a R₀ A r H (fun x => flowSoundField u (t,x)))
    (hT : 0 < T) (ha : 0 ≤ a) (hR₀ : 0 < R₀) (hR : R₀ ≤ R) (hH : 0 ≤ H) (hr : 0 ≤ r) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    ContDiffOn ℝ ∞ W S →
      ParentSoundCylinderWords T a R A (2*r) ((1+Real.sqrt (2*Real.pi))*H) 0 W := by
  intro S W hW
  let p := Real.sqrt (2*Real.pi)
  let M (z : SpaceTime) := W z-((0,1):SoundState)
  have hM : ContDiffOn ℝ ∞ M S := hW.sub contDiffOn_const
  intro t j hj m P J w
  have hj₀ : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  let f (x : Space) := soundFibreEquiv (profileSlabTimeSlice T M 0 t x)
  let μ := densityMeasure fun x => conjugatingWeight a R₀ x ^ 2
  let K (x : Space) := orderedWordJet axis f x m
  let F := iteratedFDeriv ℝ m f
  have hf : ContDiff ℝ ∞ f := soundFibreEquiv.contDiff.comp (profileSlabTimeSlice_contDiff hT hM 0 t)
  have hState : f = fun x => flowSoundField u (t,x) := by
    funext x
    change soundFibreEquiv ((u.v t x,(u.ρ t x)⁻¹)-((0,1):SoundState)) = flowSoundField u (t,x)
    simp [flowSoundField, soundPerturbation, Prod.sub_def]
  have hData : MemLp F 2 μ ∧ lpNorm F 2 μ ≤ H*weight m A r ∧
      ∀ x, conjugatingWeight a R₀ x*‖F x‖ ≤ H*weight m A r := by
    simpa only [F,μ,hState] using hEst t m
  have hArray (x : Space) : ‖K x‖ ≤ (2:ℝ)^m*‖F x‖ := by
    have h := norm_orderedWordJet_le_of_iteratedFDerivWithin isOpen_univ (mem_univ x) axis zero_le_one
      (fun i => by simp [axis, PiLp.norm_single]) f hf.contDiffOn m
    simp only [iteratedFDerivWithin_univ,Fintype.card_fin,mul_one] at h
    have hSqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
    dsimp only [K,F]
    exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt _) (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  have hFactor (n : ℕ) : (2:ℝ)^n*(H*weight n A r) = H*weight n A (2*r) := by
    simp only [weight,mul_pow]
    ring
  have hK : Continuous K := by
    simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hf m
  have hKData := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hK.aestronglyMeasurable hData.1
    (show 0 ≤ (2:ℝ)^m by positivity) hArray
  have hK₂ : lpNorm K 2 μ ≤ H*weight m A (2*r) :=
    (hKData.2.trans (mul_le_mul_of_nonneg_left hData.2.1 (by positivity))).trans_eq (hFactor m)
  have hReadWords := profileMean_cylinderTimeArray_bounds (a := a) (R := R₀) hT M hM 0 m t
  have hJet : J = fun z => orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (fun q : ℝ × (Space × ℝ) => soundFibreEquiv (M (q.1,q.2.1))) 0 t) z m := by
    funext z
    simp only [J,one_smul]
    rfl
  have hNorm (y : Space × ℝ) : ‖J y‖ = ‖K y.1‖ := by
    rw [hJet]
    exact hReadWords.1 y
  have hLift := hReadWords.2 hKData.1
  have hOld : MemLp J 2 (profileCylinderMeasure a R₀) ∧
      lpNorm J 2 (profileCylinderMeasure a R₀) = p*lpNorm K 2 μ := by
    rw [hJet]
    exact hLift
  have hNew := profileCylinder_memLp_and_norm_of_larger_radius ha hR₀ hR hOld.1
  have hNonneg : 0 ≤ H*weight m A (2*r) := by unfold weight; positivity
  have hWord (y : Space × ℝ) : ‖J y‖ ≤ H*weight m A (2*r) := by
    rw [hNorm]
    have hWeight : 1 ≤ conjugatingWeight a R₀ y.1 :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have hF := (le_mul_of_one_le_left (norm_nonneg _) hWeight).trans (hData.2.2 y.1)
    exact ((hArray y.1).trans (mul_le_mul_of_nonneg_left hF (by positivity))).trans_eq (hFactor m)
  have hJ : Continuous J := continuous_orderedWordJet_smul _ 1
    (profileSlabTimeSlice_contDiff hT (profileSoundFibre_contDiffOn
      (hM.comp contDiff_fst.contDiffOn (fun _ hz => hz.1) :
        ContDiffOn ℝ ∞ (M ∘ Prod.fst) (S ×ˢ (univ : Set ℝ)))) 0 t) m
  have hTop := memLp_top_of_bound (μ := profileCylinderMeasure 0 R) hJ.aestronglyMeasurable _
    (Filter.Eventually.of_forall hWord)
  have hTopCap : lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H*weight m A (2*r) := by
    apply (ENNReal.ofReal_le_ofReal_iff hNonneg).mp
    rw [ofReal_lpNorm hTop]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hWord)
  have hPaid : w = (1+p)*(H*weight m A (2*r)) := by dsimp only [w]; simp only [Nat.add_zero]; ring
  rw [hPaid]
  refine ⟨⟨hNew.1,?_⟩,⟨hTop,?_⟩⟩
  · exact (hNew.2.trans_eq hOld.2).trans ((mul_le_mul_of_nonneg_left hK₂ (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hNonneg))
  · exact hTopCap.trans (le_mul_of_one_le_left hNonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

set_option maxHeartbeats 12500000 in
/-- Zeroth physical time traces of the exact weighted state, together
with the closed sound equation, suffice for every finite measured time
grade. All bounds concern the original physical fields. -/
theorem exists_exactParent_cylinderWords_to_order_of_spatial (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Tparent a R₀ R B H₀ r₀ A₀ : ℝ} {u : Flow}
      (_hT : 0 < T), T ≤ Tparent → 0 ≤ a → 0 < R₀ → R₀ ≤ R → SolvesOn u Tparent →
      1 ≤ H₀ → 1 ≤ r₀ → 0 ≤ A₀ → Real.log H₀+Real.log r₀+A₀ ≤ B →
      (∀ t : Icc (0:ℝ) T, WeightedSpatialJets a R₀ A₀ r₀ H₀ (fun x => flowSoundField u (t,x))) →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
      ContDiffOn ℝ ∞ W S →
      ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*(1+B) ∧
        ParentSoundCylinderWords T a R A r H q W := by
  induction q with
  | zero =>
    let p := Real.sqrt (2*Real.pi)
    let b := Real.log (1+p)+Real.log 2
    have hp₁ : 1 ≤ 1+p := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hB : 0 ≤ b := add_nonneg (Real.log_nonneg hp₁) (Real.log_nonneg one_le_two)
    refine ⟨1+b,by linarith only [hB],?_⟩
    intro T Tparent a R₀ R B H₀ r₀ A₀ u hT _ ha hR₀ hR _ hH₀ hr₀ hA₀ hBudget state S W hW
    have hH : 1 ≤ (1+p)*H₀ := one_le_mul_of_one_le_of_one_le hp₁ hH₀
    have hr : 1 ≤ 2*r₀ := by linarith only [hr₀]
    have hB₀ : 0 ≤ B :=
      (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hBudget
    have cost : Real.log ((1+p)*H₀)+Real.log (2*r₀)+A₀ ≤ B+b := by
      rw [Real.log_mul (zero_lt_one.trans_le hp₁).ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]
      unfold b
      linarith only [hBudget]
    refine ⟨(1+p)*H₀,2*r₀,A₀,hH,hr,hA₀,cost.trans ?_,
      closed_parent_zero_cylinder_words_of_spatial state hT ha hR₀ hR
        (zero_le_one.trans hH₀) (zero_le_one.trans hr₀) hW⟩
    nlinarith only [mul_nonneg hB hB₀]
  | succ q ih =>
    rcases ih with ⟨C,hC,hOld⟩
    let K := 1+36*((q:ℝ)+1)
    have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
    have hLogK := Real.log_nonneg hK
    refine ⟨3*C+Real.log K,by linarith only [hC,hLogK],?_⟩
    intro T Tparent a R₀ R B H₀ r₀ A₀ u hT hParent ha hR₀ hR sol hH₀ hr₀ hA₀ hBudget state S W hW
    obtain ⟨H,r,A,hH,hr,hA,hCost,hMeas⟩ :=
      hOld hT hParent ha hR₀ hR sol hH₀ hr₀ hA₀ hBudget state hW
    have hEq := soundJetResidualWithin_zero_of_exact_parent hT hParent sol hW
    have hB : 0 ≤ B :=
      (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hBudget
    have hKp : 1 ≤ K*H^3 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hH)
    refine ⟨K*H^3,r,A,hKp,hr,hA,?_,hMeas.succ hT hA hr hH hW hEq⟩
    rw [Real.log_mul (zero_lt_one.trans_le hK).ne' (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have h3 := mul_le_mul_of_nonneg_left hCost (show 0 ≤ (3:ℝ) by norm_num)
    nlinarith only [h3,Real.log_nonneg hr,hA,mul_nonneg hLogK hB]

/-- The exact parent supplies all finite closed time grades of its
weighted perturbation, on the radius selected for the next packet. For
each fixed time order the logarithmic loss is uniform in the parent. -/
theorem exists_exactParent_cylinderWords_to_order (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Tparent a R₀ R B : ℝ} {u : Flow}
      (_hT : 0 < T), T ≤ Tparent → 0 ≤ a → 0 < R₀ → R₀ ≤ R → SolvesOn u Tparent →
      WeightedSeedStateClass u T a R₀ B →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
      ContDiffOn ℝ ∞ W S →
      ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*(1+B) ∧
        ParentSoundCylinderWords T a R A r H q W := by
  obtain ⟨C,hC,build⟩ := exists_exactParent_cylinderWords_to_order_of_spatial q
  refine ⟨C,hC,?_⟩
  intro T Tparent a R₀ R B u hT hParent ha hR₀ hR sol state S W smooth
  obtain ⟨ζ,H,r,A,_,read,_,hH,hr,hA,hCost,est⟩ := state
  have weighted (t : Icc (0:ℝ) T) : WeightedSpatialJets a R₀ A r H (fun x => flowSoundField u (t,x)) := by
    rw [show (fun x => flowSoundField u (t,x)) = ζ 0 t from funext (fun x => (read t x).symm)]
    intro n
    simpa only [weight,mul_assoc] using est 0 n t
  exact build hT hParent ha hR₀ hR sol hH hr hA hCost weighted smooth

end ChaplyginBlowup.Seed
