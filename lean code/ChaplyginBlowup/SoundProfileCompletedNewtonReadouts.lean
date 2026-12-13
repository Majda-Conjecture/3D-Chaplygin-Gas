import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.ProfileCylinderScaledTime

/-! Read the original completed levels in the two forms used by the
prepared Newton graph and by its phase-dependent particle flow. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 13500000 in
/-- One finite budget covers the measured arrays of the actual completed
profiles. Their individual closed first derivatives give a separate cap
for the same phase graph's lifted flow. -/
theorem ClosedSoundProfilePrefix.preparedLevelReadouts {T a R Peak : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let I := Icc (0:ℝ) T
    let levels := Finset.Icc 1 N
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let cap (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Bword := 1+∑ i ∈ levels, ∑ j ∈ Finset.range 4, cap i j
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let U (i j : ℕ) (t : I) := profileSlabTimeSlice T (cylinderProfile (V i)) j t
    1 ≤ Bword ∧ 0 ≤ Bflow ∧
    (∀ i ∈ levels, ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) (V i) (fun _ => Bword)) ∧
    ∀ i ∈ levels, ∀ (t : I) x,
      ‖U i 0 t x‖ ≤ Bflow ∧ ‖U i 1 t x‖ ≤ Bflow ∧
      ‖orderedDerivative [(0,1)] (U i 0 t) x‖ ≤ Bflow ∧
      ∀ k : Fin 3, ‖orderedDerivative [(axis k,0)] (U i 0 t) x‖ ≤ Bflow := by
  intro I levels d V cap Bword Bflow U
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  have hF := P.completedStateWords hT hAmp
  have hCap (i j : ℕ) : 0 ≤ cap i j := add_nonneg (P.caps_nonneg i j).1 (mul_nonneg hPeak (P.caps_nonneg i j).2)
  have hSum : 0 ≤ ∑ i ∈ levels, ∑ j ∈ Finset.range 4, cap i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => hCap _ _
  have hB : 1 ≤ Bword := le_add_of_nonneg_right hSum
  have hDom (i : ℕ) (hi : i ∈ levels) (j : ℕ) (hj : j ≤ 3) : cap i j ≤ Bword := by
    have hJ : j ∈ Finset.range 4 := mem_range.mpr (by omega)
    calc
      _ ≤ ∑ k ∈ Finset.range 4, cap i k := single_le_sum (fun k _ => hCap i k) hJ
      _ ≤ ∑ l ∈ levels, ∑ k ∈ Finset.range 4, cap l k := single_le_sum (fun l _ => sum_nonneg fun k _ => hCap l k) hi
      _ ≤ Bword := le_add_of_nonneg_left zero_le_one
  have hr := zero_le_one.trans P.radius_one_le
  have hWeight (m : ℕ) : 0 ≤ weight m P.A P.r := by unfold weight; positivity
  have hBflow : 0 ≤ Bflow := mul_nonneg (mul_nonneg (norm_nonneg L) (zero_le_one.trans hB)) (hWeight 1)
  refine ⟨hB,hBflow,?_,?_⟩
  · intro i hi t j hj m
    obtain ⟨h₂,b₂,h₀,b₀⟩ := (hF i hi).2.2.1 t j hj m
    have hPay := mul_le_mul_of_nonneg_right (hDom i hi j hj) (hWeight (m+j))
    exact ⟨h₂,b₂.trans hPay,h₀,b₀.trans hPay⟩
  · intro i hi t x
    let W (j : ℕ) := profileSlabTimeSlice T (profileSoundFibre (V i)) j t
    have hs := profileSoundFibre_contDiffOn (hF i hi).1
    have hSlice (j : ℕ) : U i j t = L ∘ W j := by
      have hEq : cylinderProfile (V i) = L ∘ profileSoundFibre (V i) := by
        funext z
        change V i ((z.1,z.2.1),z.2.2) = soundFibreEquiv.symm (soundFibreEquiv (V i ((z.1,z.2.1),z.2.2)))
        exact (soundFibreEquiv.symm_apply_apply _).symm
      change profileSlabTimeSlice T (cylinderProfile (V i)) j t = _
      rw [hEq,profileSlabTimeSlice_map hT L hs]
    have hWord (j m : ℕ) (hj : j ≤ 3) (hm : m+j ≤ 1) (w : Fin m → Fin 4) :
        ‖orderedDerivative (List.ofFn (d ∘ w)) (U i j t) x‖ ≤ Bflow := by
      rw [hSlice j]
      have hL := orderedDerivative_map isOpen_univ (List.ofFn (d ∘ w)) L
        (profileSlabTimeSlice_contDiff hT hs j t).contDiffOn (mem_univ x)
      change orderedDerivative (List.ofFn (d ∘ w)) (L ∘ W j) x = L (orderedWordJet d (W j) x m w) at hL
      rw [hL]
      have hBound := (hF i hi).2.2.2 t j hj m x
      have hMono := weight_mono_order P.exponent_nonneg P.radius_one_le hm
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((PiLp.norm_apply_le (orderedWordJet d (W j) x m) w).trans (hBound.trans
          (mul_le_mul (hDom i hi j hj) hMono (hWeight _) (zero_le_one.trans hB)))) (norm_nonneg L)) |>.trans_eq (by dsimp only [Bflow,L]; ring)
    have hVal (j : ℕ) (hj : j ≤ 1) : ‖U i j t x‖ ≤ Bflow := by
      simpa [orderedDerivative] using hWord j 0 (hj.trans (by decide)) (by simpa using hj) (fun _ => 0)
    have hDer (k : Fin 4) : ‖orderedDerivative [d k] (U i 0 t) x‖ ≤ Bflow := by
      simpa [List.ofFn_succ] using hWord 0 1 (by decide) (by decide) (fun _ => k)
    refine ⟨hVal 0 (by decide),hVal 1 le_rfl,?_,?_⟩
    · simpa only [d,transverseLabelAngleAxis,Fin.lastCases_last] using hDer (Fin.last 3)
    · intro k
      simpa only [d,transverseLabelAngleAxis,Fin.lastCases_castSucc] using hDer k.castSucc

end ChaplyginBlowup.Acoustic
