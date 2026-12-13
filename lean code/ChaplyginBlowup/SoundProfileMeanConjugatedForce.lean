import ChaplyginBlowup.SoundProfileMeanPhysicalAveraging
import ChaplyginBlowup.ConjugatingOrderedWordL2

/-! The original integrated source of the full-space mean inverse.
Average the physical products in the normalized period measure, then
conjugate the same mean at the original spatial radius. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

set_option maxHeartbeats 5200000 in
theorem closedMeanSource_conjugatedMixedL2_of_integrand {T p a R A r C : ℝ}
    (hT : 0 < T) (hp : 0 < p) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hC : 0 ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {b : SpaceTime → Space} {V : ℕ → SoundProfile} {G : SpaceTime → SoundState}
    (k l o : ℕ) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let F := profileSoundFibre (meanProfileIntegrandWithin S n b V)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let W (j : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F k t j
    let g (z : SpaceTime) := χ z.2 • soundFibreEquiv (G z)
    let J (x : Space) := orderedWordJet axis (profileSlabTimeSlice T g k t) x l
    ContDiffOn ℝ ∞ G S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V (z,θ)+
      (inner ℝ (b z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ j ≤ l, MemLp (W j) 2 (μ.prod ν) ∧ lpNorm (W j) 2 (μ.prod ν) ≤ C*weight (j+k+o) A r) →
    MemLp J 2 volume ∧ lpNorm J 2 volume ≤ 3*C*weight (l+k+o) (max A 33) r := by
  intro S O χ μ F ν W g J hG hb hV hSource hW
  have hχ := conjugatingWeight_contDiff a R
  let _ : IsLocallyFiniteMeasure μ :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume) (hχ.continuous.pow 2)
  have hRaw : ContDiffOn ℝ ∞ (soundFibreEquiv ∘ G) S := soundFibreEquiv.contDiff.comp_contDiffOn hG
  let u := profileSlabTimeSlice T (soundFibreEquiv ∘ G) k t
  have hu : ContDiff ℝ ∞ u := profileSlabTimeSlice_contDiff hT hRaw k t
  have hU (j : ℕ) (hj : j ≤ l) :
      let U (x : Space) := orderedWordJet axis u x j
      MemLp U 2 μ ∧ lpNorm U 2 μ ≤ C*weight (j+k+o) A r :=
    closedMeanSource_physicalMixedWord_bounds_of_integrand (μ := μ) hT hp hn k j t hG hb hV hSource
      (hW j hj).1 (hW j hj).2
  have hTime : profileSlabTimeSlice T g k t = fun x => χ x • u x := by
    funext x
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,x)) (Icc 0 T) S := fun _ hs => ⟨hs,mem_univ x⟩
    have hSmooth : ContDiffOn ℝ ∞ (fun s => soundFibreEquiv (G (s,x))) (Icc 0 T) :=
      hRaw.comp hPath.contDiffOn hMap
    exact iteratedDerivWithin_const_smul t.property (uniqueDiffOn_Icc hT) (χ x)
      (contDiffOn_infty.mp hSmooth k t t.property)
  change MemLp (fun x => orderedWordJet axis (profileSlabTimeSlice T g k t) x l) 2 volume ∧
    lpNorm (fun x => orderedWordJet axis (profileSlabTimeSlice T g k t) x l) 2 volume ≤ _
  rw [hTime]
  exact memLp_and_lpNorm_conjugated_orderedWordJet_le_totalWeight ha hR hA hr hC hu l k o hU

set_option maxHeartbeats 4200000 in
/-- The actual conjugated mean source read directly from the physical
profile bounds. In time order zero this is the force of the spatial
right inverse, and the other orders give its mixed-time input. -/
theorem closedMeanSource_conjugatedMixedL2_of_profiles
    {T p a R A r : ℝ} (hT : 0 < T) (hp : 0 < p) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) (b : SpaceTime → Space) (V : ℕ → SoundProfile) (G : SpaceTime → SoundState)
    (k l o₁ o₂ : ℕ) (t : Icc (0:ℝ) T) (B : ℕ → ℝ) (C H : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let I := Finset.Icc 1 n
    let d := transverseLabelAngleAxis
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    ContDiffOn ℝ ∞ G S → ContDiffOn ℝ ∞ b S → (∀ i ∈ I, ContDiffOn ℝ ∞ (V i) Ω) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V (z,θ)+
      (inner ℝ (b z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ j ≤ k, 0 ≤ B j) → (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ H i j) →
    (∀ j ≤ k, ∀ o ≤ l, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x o‖ ≤
        B j * weight (o+j) A r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ o ≤ l, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x o‖ ≤
        C i j * weight (o+j+o₁) A r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ o ≤ l+1,
      let J := profileSlabTimeWordJet d 1 (profileSoundFibre (V i)) j t o
      MemLp J 2 (μ.prod ν) ∧ lpNorm J 2 (μ.prod ν) ≤ H i j * weight (o+j+o₂) A r) →
    let D (M : ℝ) (i j : ℕ) := ∑ h ∈ range (j+1), 3 * (M * B h) * C i (j-h)
    let slowCost := ∑ ij ∈ profileLevelPairs 1 (n-1) n, 18 * ∑ j ∈ range (k+1), C ij.1 j * H ij.2 (k-j)
    let angleCost (M : ℝ) (i s : ℕ) := ∑ j ∈ range (k+1), 3 * D M i j * H s (k-j)
    let fastCost := ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angleCost 2 ij.1 ij.2
    let cost := slowCost + fastCost + angleCost 1 n 1
    let g (z : SpaceTime) := χ z.2 • soundFibreEquiv (G z)
    let J (x : Space) := orderedWordJet axis (profileSlabTimeSlice T g k t) x l
    MemLp J 2 volume ∧ lpNorm J 2 volume ≤ 3*cost*weight (l+k+o₁+o₂+1) (max A 33) r := by
  intro S O Ω I d χ μ ν hG hb hV hSource hB hCH hPhase hCJet hHJet D slowCost angleCost fastCost cost g J
  have hPair {m t : ℕ} (hm : 1 ≤ m) {ij : ℕ × ℕ} (h : ij ∈ profileLevelPairs m (n-1) t) :
      ij.1 ∈ I ∧ ij.2 ∈ I := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    exact ⟨Finset.mem_Icc.mpr ⟨hm.trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨hm.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans (Nat.sub_le _ _)⟩⟩
  have hAngleCost (M : ℝ) (hM : 0 ≤ M) (i s : ℕ) (hi : i ∈ I) (hs : s ∈ I) : 0 ≤ angleCost M i s := by
    apply sum_nonneg
    intro j hj
    have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
    have hD : 0 ≤ D M i j := sum_nonneg fun v hv => by
      have hvj := Nat.le_of_lt_succ (mem_range.mp hv)
      have hC := (hCH i hi (j-v) ((Nat.sub_le _ _).trans hjk)).1
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hM (hB v (hvj.trans hjk)))) hC
    exact mul_nonneg (mul_nonneg (by norm_num) hD) (hCH s hs (k-j) (Nat.sub_le _ _)).2
  have hSlow : 0 ≤ slowCost := sum_nonneg fun ij hij => by
    obtain ⟨hi,hj⟩ := hPair le_rfl hij
    refine mul_nonneg (by norm_num) (sum_nonneg fun j hj' => ?_)
    exact mul_nonneg (hCH ij.1 hi j (Nat.le_of_lt_succ (mem_range.mp hj'))).1
      (hCH ij.2 hj (k-j) (Nat.sub_le _ _)).2
  have hFast : 0 ≤ fastCost := sum_nonneg fun ij hij =>
    hAngleCost 2 (by norm_num) ij.1 ij.2 (hPair (by decide) hij).1 (hPair (by decide) hij).2
  have hCost : 0 ≤ cost := add_nonneg (add_nonneg hSlow hFast)
    (hAngleCost 1 zero_le_one n 1 (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩) (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))
  have h := closedMeanSource_conjugatedMixedL2_of_integrand hT hp ha hR hA hr hCost hn
    (b := b) (V := V) (G := G) k l (o₁+o₂+1) t hG hb hV hSource
    (fun o ho => by
      have h := meanProfileIntegrandWithin_mixedWord_le_of_profiles (ν := μ.prod ν) hT
        (by norm_num : (1:ℝ≥0∞) ≤ 2)
        hn b V t o k o₁ o₂ 1 hA (zero_le_one.trans hr) B C H hb hV hB hCH
        (fun j hj i hi x => hPhase j hj i (hi.trans ho) x)
        (fun v hv j hj i hi x => hCJet v hv j hj i (hi.trans ho) x)
        (fun v hv j hj i hi => hHJet v hv j hj i (hi.trans (Nat.succ_le_succ ho)))
      exact ⟨h.2.1,by simpa only [Nat.add_assoc] using h.2.2⟩)
  exact ⟨h.1,by simpa only [Nat.add_assoc] using h.2⟩

end ChaplyginBlowup.Acoustic
