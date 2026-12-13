import ChaplyginBlowup.ProfileMixedJetBudget
import ChaplyginBlowup.OrderedWordClmProductTotalWeight
import ChaplyginBlowup.TransverseTimeLeibniz
import ChaplyginBlowup.FiniteL2Diagonal
import ChaplyginBlowup.OrderedWordDirectionalWeight

/-! The measured Leibniz estimate on a closed profile slab. Both
orders are included in the same weight and the factor at the readout
time is applied to the completed array. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open DerivativeWeight TimeSobolev

variable {D E F G ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual closed time derivative followed by the spatial word array. -/
abbrev profileSlabTimeWordJet {T : ℝ} (d : ι → D) (q : ℝ) (u : ℝ × D → E)
    (k : ℕ) (t : Icc (0:ℝ) T) (m : ℕ) (x : D) : FiniteL2Array (Fin m → ι) E :=
  q • orderedWordJet d (profileSlabTimeSlice T u k t) x m

theorem continuous_orderedWordJet_smul (d : ι → D) (q : ℝ) {u : D → E}
    (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    Continuous (fun x => q • orderedWordJet d u x m) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → ι => E)).symm
  have hWord (v : Fin m → ι) : Continuous (orderedDerivative (List.ofFn (d ∘ v)) u) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hu.contDiffOn)).continuous
  exact (L.continuous.comp (continuous_pi hWord)).const_smul q

theorem norm_orderedWordJet_map_le (d : ι → D) (L : E →L[ℝ] F) {u : D → E}
    (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : D) :
    ‖orderedWordJet d (L ∘ u) x m‖ ≤ ‖L‖ * ‖orderedWordJet d u x m‖ := by
  let M := finiteL2Diagonal (Fin m → ι) L
  have h : orderedWordJet d (L ∘ u) x m = M (orderedWordJet d u x m) := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_map isOpen_univ (List.ofFn (d ∘ w)) L hu.contDiffOn (mem_univ x)
  rw [h]
  exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_finiteL2Diagonal_le _ _) (norm_nonneg _))

omit [Fintype ι] in
theorem orderedWordJet_fun_sum_smul {J : Type*} (s : Finset J) (d : ι → D) (q : ℝ)
    (u : J → D → E) (hu : ∀ j ∈ s, ContDiff ℝ ∞ (u j)) (m : ℕ) :
    (fun x => q • orderedWordJet d (fun y => ∑ j ∈ s, u j y) x m) =
      ∑ j ∈ s, (fun x => q • orderedWordJet d (u j) x m) := by
  funext x
  have hArray : orderedWordJet d (fun y => ∑ j ∈ s, u j y) x m =
      ∑ j ∈ s, orderedWordJet d (u j) x m := by
    apply PiLp.ext
    intro v
    let ev : FiniteL2Array (Fin m → ι) E →L[ℝ] E := PiLp.proj 2 (fun _ : Fin m → ι => E) v
    change orderedDerivative (List.ofFn (d ∘ v)) (fun y => ∑ j ∈ s, u j y) x =
      ev (∑ j ∈ s, orderedWordJet d (u j) x m)
    rw [map_sum]
    exact orderedDerivative_finset_sum isOpen_univ _ s u
      (fun j hj => (hu j hj).contDiffOn) (mem_univ x)
  simp only [hArray,smul_sum,Finset.sum_apply]

omit [Fintype ι] in
theorem orderedWordJet_const_smul (d : ι → D) (c q : ℝ) {u : D → E}
    (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    (fun x => q • orderedWordJet d (fun y => c • u y) x m) =
      c • (fun x => q • orderedWordJet d u x m) := by
  funext x
  have hArray : orderedWordJet d (fun y => c • u y) x m =
      c • orderedWordJet d u x m := by
    apply PiLp.ext
    intro v
    exact orderedDerivative_map isOpen_univ (List.ofFn (d ∘ v))
      (c • ContinuousLinearMap.id ℝ E) hu.contDiffOn (mem_univ x)
  simpa only [hArray,Pi.smul_apply] using smul_comm q c (orderedWordJet d u x m)

set_option maxHeartbeats 2400000 in
theorem memLp_and_lpNorm_profileSlabTimeWordJet_clm_apply_le_totalWeight
    [SecondCountableTopology D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {T : ℝ} (hT : 0 < T) {ν : Measure D} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (d : ι → D) (A : ℝ × D → E →L[ℝ] F) (u : ℝ × D → E)
    (t : Icc (0:ℝ) T) (m k oA oU : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set D)
    ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ u S →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T A j t) x l‖ ≤ C j * weight (l+j+oA) a r) →
    (∀ j ≤ k, ∀ l ≤ m,
      MemLp (profileSlabTimeWordJet d q u j t l) p ν ∧
      lpNorm (profileSlabTimeWordJet d q u j t l) p ν ≤ H j * weight (l+j+oU) a r) →
    let out := profileSlabTimeWordJet d q (fun z => A z (u z)) k t m
    MemLp out p ν ∧ lpNorm out p ν ≤
      (∑ j ∈ range (k+1), 3 * C j * H (k-j)) * weight (m+k+oA+oU) a r := by
  intro S hA hu hC hH hCoeff hInput out
  let B (j : ℕ) := profileSlabTimeSlice T A j t
  let U (j : ℕ) := profileSlabTimeSlice T u j t
  let g (j : ℕ) (x : D) := B j x (U (k-j) x)
  let v (j : ℕ) (x : D) := (k.choose j:ℝ) • g j x
  let V (j : ℕ) := (k.choose j:ℝ) • (fun x => q • orderedWordJet d (g j) x m)
  have hB (j : ℕ) : ContDiff ℝ ∞ (B j) := profileSlabTimeSlice_contDiff hT hA j t
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) := profileSlabTimeSlice_contDiff hT hu j t
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := (hB j).clm_apply (hU (k-j))
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) := (hg j).const_smul _
  have hTime : profileSlabTimeSlice T (fun z => A z (u z)) k t = fun x => ∑ j ∈ range (k+1), v j x := by
    funext x
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,x)) (Icc 0 T) S := fun _ hs => ⟨hs,mem_univ x⟩
    have ht := iteratedDerivWithin_clm_apply_eq_sum (uniqueDiffOn_Icc hT)
      (B := fun s => A (s,x)) (w := fun s => u (s,x))
      (hA.comp hPath.contDiffOn hMap) (hu.comp hPath.contDiffOn hMap) k t.property
    simpa only [profileSlabTimeSlice,v,g,B,U,Nat.cast_smul_eq_nsmul] using ht
  have hHead (f : D → E →L[ℝ] F) (x : D) : ‖orderedWordJet d f x 0‖ = ‖f x‖ := by
    simp [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2]
  have hTerm (j : ℕ) (hj : j ∈ range (k+1)) : MemLp (V j) p ν ∧
      lpNorm (V j) p ν ≤ 3*C j*H (k-j)*weight (m+k+oA+oU) a r := by
    have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
    exact memLp_and_lpNorm_orderedWordJet_clm_timeSplit_le_totalWeight hp isOpen_univ id (mem_univ ∘ id)
      d (B j) (U (k-j)) q (hB j).contDiffOn (hU (k-j)).contDiffOn m k j oA oU hjk
      ha hr (hC j hjk) (hH _ (Nat.sub_le _ _))
      (fun x => by simpa only [hHead,zero_add,id_eq] using hCoeff j hjk 0 (Nat.zero_le _) x)
      (fun l _ hl x => hCoeff j hjk l hl x) (hInput _ (Nat.sub_le _ _))
      (continuous_orderedWordJet_smul d q (hg j) m).aestronglyMeasurable
  have hOut : out = ∑ j ∈ range (k+1), V j := by
    change (fun x => q • orderedWordJet d (profileSlabTimeSlice T (fun z => A z (u z)) k t) x m) = _
    rw [hTime,orderedWordJet_fun_sum_smul (range (k+1)) d q v (fun j _ => hv j) m]
    exact sum_congr rfl (fun j _ => orderedWordJet_const_smul d _ q (hg j) m)
  have hMem (j : ℕ) (hj : j ∈ range (k+1)) : MemLp (V j) p ν := (hTerm j hj).1
  rw [hOut]
  exact ⟨memLp_finsetSum' _ hMem,
    (lpNorm_sum_le hMem hp).trans ((sum_le_sum fun j hj => (hTerm j hj).2).trans_eq (sum_mul _ _ _).symm)⟩

theorem memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight
    [SecondCountableTopology D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {T : ℝ} (hT : 0 < T) {ν : Measure D} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (d : ι → D) (B : E →L[ℝ] F →L[ℝ] G) (u : ℝ × D → E) (v : ℝ × D → F)
    (t : Icc (0:ℝ) T) (m k oU oV : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set D)
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T u j t) x l‖ ≤ C j * weight (l+j+oU) a r) →
    (∀ j ≤ k, ∀ l ≤ m,
      MemLp (profileSlabTimeWordJet d q v j t l) p ν ∧
      lpNorm (profileSlabTimeWordJet d q v j t l) p ν ≤ H j * weight (l+j+oV) a r) →
    let out := profileSlabTimeWordJet d q (fun z => B (u z) (v z)) k t m
    MemLp out p ν ∧ lpNorm out p ν ≤
      (∑ j ∈ range (k+1), 3 * (‖B‖ * C j) * H (k-j)) * weight (m+k+oU+oV) a r := by
  intro S hu hv hC hH hU hV out
  exact memLp_and_lpNorm_profileSlabTimeWordJet_clm_apply_le_totalWeight hT hp d (B ∘ u) v
    t m k oU oV q ha hr (fun j => ‖B‖ * C j) H (B.contDiff.comp_contDiffOn hu) hv
    (fun j hj => mul_nonneg (norm_nonneg B) (hC j hj)) hH
    (fun j hj l hl x => by
      rw [profileSlabTimeSlice_map hT B hu,mul_assoc]
      exact (norm_orderedWordJet_map_le d B (profileSlabTimeSlice_contDiff hT hu j t) l x).trans
        (mul_le_mul_of_nonneg_left (hU j hj l hl x) (norm_nonneg B))) hV

omit [Fintype ι] in
theorem profileSlabTimeWordJet_fun_sum {J : Type*} {T : ℝ} (hT : 0 < T)
    (s : Finset J) (d : ι → D) (q : ℝ) (u : J → ℝ × D → E)
    (hu : ∀ j ∈ s, ContDiffOn ℝ ∞ (u j) (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (k : ℕ) (t : Icc (0:ℝ) T) (m : ℕ) :
    profileSlabTimeWordJet d q (fun z => ∑ j ∈ s, u j z) k t m =
      ∑ j ∈ s, profileSlabTimeWordJet d q (u j) k t m := by
  have hs : profileSlabTimeSlice T (fun z => ∑ j ∈ s, u j z) k t =
      fun x => ∑ j ∈ s, profileSlabTimeSlice T (u j) k t x := by
    funext x
    let I := Icc (0:ℝ) T
    have hPath : ContDiff ℝ ∞ (fun z : ℝ => (z,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun z : ℝ => (z,x)) I (I ×ˢ (univ : Set D)) := fun _ hz => ⟨hz,mem_univ x⟩
    change iteratedDerivWithin k (fun z => ∑ j ∈ s, u j (z,x)) I t =
      ∑ j ∈ s, iteratedDerivWithin k (fun z => u j (z,x)) I t
    exact iteratedDerivWithin_fun_sum t.property (uniqueDiffOn_Icc hT) (fun j hj =>
      contDiffOn_infty.mp ((hu j hj).comp hPath.contDiffOn hMap) k t t.property)
  change (fun x => q • orderedWordJet d (profileSlabTimeSlice T (fun z => ∑ j ∈ s, u j z) k t) x m) = _
  rw [hs]
  exact orderedWordJet_fun_sum_smul s d q (fun j => profileSlabTimeSlice T (u j) k t)
    (fun j hj => profileSlabTimeSlice_contDiff hT (hu j hj) k t) m

omit [Fintype ι] in
theorem profileSlabTimeSlice_directional {T : ℝ} (hT : 0 < T) (d : D) {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (k : ℕ) (t : Icc (0:ℝ) T) :
    let du (z : ℝ × D) := directional d (fun x => u (z.1,x)) z.2
    ContDiffOn ℝ ∞ du (Icc (0:ℝ) T ×ˢ (univ : Set D)) ∧
      profileSlabTimeSlice T du k t = directional d (profileSlabTimeSlice T u k t) := by
  intro du
  let Ju (z : ℝ × D) := fderiv ℝ (fun x => u (z.1,x)) z.2
  have h := profile_timeJet_spatialSliceDerivative hT isOpen_univ hu k
  let L : (D →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E d
  have hJu : ContDiffOn ℝ ∞ Ju (Icc (0:ℝ) T ×ˢ (univ : Set D)) := h.1
  refine ⟨L.contDiff.comp_contDiffOn hJu,?_⟩
  change profileSlabTimeSlice T (L ∘ Ju) k t = _
  rw [profileSlabTimeSlice_map hT L hJu]
  funext x
  exact congrArg (fun A : D →L[ℝ] E => A d) (h.2 (show (↑t,x) ∈ Icc 0 T ×ˢ univ from
    ⟨t.property,mem_univ x⟩))

theorem memLp_and_lpNorm_profileSlabTimeWordJet_directional_le
    [SecondCountableTopology D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {T : ℝ} (hT : 0 < T) {ν : Measure D} {p : ℝ≥0∞}
    (d : ι → D) (i : ι) (q : ℝ) {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (m k : ℕ) (t : Icc (0:ℝ) T) :
    let du (z : ℝ × D) := directional (d i) (fun x => u (z.1,x)) z.2
    let U := profileSlabTimeWordJet d q u k t (m+1)
    let V := profileSlabTimeWordJet d q du k t m
    MemLp U p ν → MemLp V p ν ∧ lpNorm V p ν ≤ lpNorm U p ν := by
  intro du U V hU
  obtain ⟨hdu,hTime⟩ := profileSlabTimeSlice_directional hT (d i) hu k t
  have hSlice := profileSlabTimeSlice_contDiff hT hdu k t
  rw [show V = fun x => q • orderedWordJet d (directional (d i) (profileSlabTimeSlice T u k t)) x m by
    change (fun x => q • orderedWordJet d (profileSlabTimeSlice T du k t) x m) = _
    rw [hTime]]
  exact memLp_and_lpNorm_orderedWordJet_directional_le id d (profileSlabTimeSlice T u k t) q m i hU
    ((continuous_orderedWordJet_smul d q (hTime ▸ hSlice) m).aestronglyMeasurable)

end ChaplyginBlowup.Ray
