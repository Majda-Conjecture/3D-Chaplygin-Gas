import ChaplyginBlowup.SoundProfileClosedMeanSolve
import ChaplyginBlowup.ClosedLinearSoundRateFromRecurrence
import ChaplyginBlowup.ClosedLinearSoundFiniteTimeWeight
import ChaplyginBlowup.PhysicalSobolevOrderedWordJet

/-! Use the all-space inverse's actual weighted trace as the spatial
base, then recover the finite mixed grades of that same physical mean. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Ray DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 17000000 in
theorem profileMean_weightedL2FiniteTimeGrades_le_totalWeight {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (M G : SpaceTime → SoundState)
    (U : List Space → Trace T EnergySpace) (N k b : ℕ) (t : Icc (0:ℝ) T) (q : ℝ)
    {aJet r C Fcap Ucap : ℝ} (haJet : 0 ≤ aJet) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hFcap : 0 ≤ Fcap) (hUcap : 0 ≤ Ucap) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
    let F (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    let A := weightedProfileMeanCoefficient a R (fun z => energyPairMap (c z,v z))
    let B (i : Option (Fin 3)) (j : ℕ) := profileSlabTimeSlice T (A i) j t
    let J (l j : ℕ) (f : SpaceTime → AcousticFibre) (x : Space) :=
      q • orderedWordJet axis (profileSlabTimeSlice T f j t) x l
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ G S →
    (∀ s : I, (U [] s : Space → AcousticFibre) =ᵐ[volume] fun x => u (s,x)) →
    (∀ (s : I) x, profileSlabTimeSlice T u 1 s x = profileSlabTimeSlice T F 0 s x +
      ∑ j ∈ Finset.range (0+1), (0:ℕ).choose j • (profileSlabTimeSlice T (closedSoundSpatialOperator A) j s x)
        (profileSlabTimeSlice T u (0-j) s x,fderiv ℝ (profileSlabTimeSlice T u (0-j) s) x)) →
    (∀ j < N, ∀ l, l+j+1 ≤ k → ∀ x, ‖orderedWordJet axis (B none j) x l‖ ≤ C*weight (l+j+1) aJet r) →
    (∀ j < N, ∀ (i : Fin 3) l, l+j < k → ∀ x, ‖orderedWordJet axis (B (some i) j) x l‖ ≤ C*weight (l+j) aJet r) →
    (∀ j < N, ∀ l, l+j+1 ≤ k → MemLp (J l j F) 2 volume ∧
      lpNorm (J l j F) 2 volume ≤ Fcap*weight (l+j+1+b) aJet r) →
    (∀ l ≤ k, HasSpatialWeakDerivativesTo l (fun w => U w t) ∧
      |q| * ‖spatialSobolevTraceSize U l‖ ≤ Ucap*weight (l+b) aJet r) →
    ∀ j ≤ N, ∀ l, l+j ≤ k → MemLp (J l j u) 2 volume ∧
      lpNorm (J l j u) 2 volume ≤ ((Fcap+Ucap)*(1+12*C*(N:ℝ))^j)*weight (l+j+b) aJet r := by
  intro I S χ u F A B J hv hc hM hG hRep hFirst hLower hPrincipal hForce hTrace
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => χ z.2) := (conjugatingWeight_contDiff a R).comp contDiff_snd
  have hu : ContDiffOn ℝ ∞ u S := hχ.contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hM.snd.prodMk hM.fst))
  have hF : ContDiffOn ℝ ∞ F S := hχ.contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  have hZ : ContDiffOn ℝ ∞ (fun z => energyPairMap (c z,v z)) S :=
    energyPairMap.contDiff.comp_contDiffOn (hc.prodMk hv)
  have hA := weightedProfileMeanCoefficient_contDiffOn hT a hR hZ
  have hRate (s : I) (x : Space) := closedLinearSound_hasDerivWithinAt_of_firstTimeGrade A F u hu s x (hFirst s x)
  have hZero : profileSlabTimeSlice T u 0 t = fun x => u (t,x) := by
    funext x
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  have hRead : (U [] t : Space → AcousticFibre) =ᵐ[volume] profileSlabTimeSlice T u 0 t := by
    rw [hZero]
    exact hRep t
  have hBase (l : ℕ) (hl : l ≤ k) : MemLp (J l 0 u) 2 volume ∧
      lpNorm (J l 0 u) 2 volume ≤ Ucap*weight (l+b) aJet r := by
    obtain ⟨hWeak,hSize⟩ := hTrace l hl
    obtain ⟨hLp,hBound⟩ := memLp_and_lpNorm_orderedWordJet_le_spatialSobolevTraceSize U l t
      (profileSlabTimeSlice T u 0 t) (profileSlabTimeSlice_contDiff hT hu 0 t) hWeak hRead
    change MemLp (q • (fun x => orderedWordJet axis (profileSlabTimeSlice T u 0 t) x l)) 2 volume ∧ _
    refine ⟨hLp.const_smul q,?_⟩
    change lpNorm (q • (fun x => orderedWordJet axis (profileSlabTimeSlice T u 0 t) x l)) 2 volume ≤ _
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hBound (abs_nonneg q)).trans hSize
  exact closedLinearSound_finiteTimeGrades_le_totalWeight hT (ν := volume) (p := 2) (by norm_num)
    A F u N k b t q haJet hr hC hFcap hUcap hA hF hu hRate hLower hPrincipal hForce hBase

end ChaplyginBlowup.Acoustic
