import ChaplyginBlowup.SoundProfileClosedMeanL2TimeWeight
import ChaplyginBlowup.PhysicalSobolevOrderedWordSupremum
import ChaplyginBlowup.TransversePhysicalEssentialBound

/-! The same mean equation also propagates the pointwise bound. The
two extra spatial derivatives enter only at the Sobolev trace base. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Ray DerivativeWeight

private theorem continuous_scaled_axisWordJet (u : Space → AcousticFibre)
    (hu : ContDiff ℝ ∞ u) (l : ℕ) (q : ℝ) :
    Continuous (fun x => q • orderedWordJet axis u x l) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l → Fin 3 => AcousticFibre)).symm
  have h (w : Fin l → Fin 3) : Continuous (orderedDerivative (List.ofFn (axis ∘ w)) u) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hu.contDiffOn)).continuous
  exact (L.continuous.comp (continuous_pi h)).const_smul q

private theorem memLp_top_and_lpNorm_le_of_pointwise
    {E : Type*} [NormedAddCommGroup E] {u : Space → E} (hu : Continuous u)
    {B : ℝ} (hB : ∀ x, ‖u x‖ ≤ B) : MemLp u ∞ volume ∧ lpNorm u ∞ volume ≤ B := by
  have hB₀ : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  have hAe : ∀ᵐ x ∂(volume : Measure Space), ‖u x‖ ≤ B := Eventually.of_forall hB
  refine ⟨memLp_top_of_bound hu.aestronglyMeasurable B hAe,?_⟩
  rw [← toReal_eLpNorm hu.aestronglyMeasurable,← ENNReal.toReal_ofReal hB₀]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hAe)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 23500000 in
theorem exists_profileMean_weightedSupFiniteTimeGrades_le_totalWeight :
    ∃ Cemb : ℝ, 0 < Cemb ∧ ∀ {T a R : ℝ} (_ : 0 < T) (_ : 0 < R)
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (M G : SpaceTime → SoundState)
    (U : List Space → Trace T EnergySpace) (N k b : ℕ) (t : Icc (0:ℝ) T) (q : ℝ)
    {aJet r C Fcap Ucap : ℝ} (_ : 0 ≤ aJet) (_ : 0 ≤ r) (_ : 0 ≤ C)
    (_ : 0 ≤ Fcap) (_ : 0 ≤ Ucap),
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
    (∀ j < N, ∀ l, l+j+1 ≤ k → ∀ x, ‖J l j F x‖ ≤ Fcap*weight (l+j+1+b) aJet r) →
    (∀ l ≤ k, (∀ s : I, HasSpatialWeakDerivativesTo (l+2) (fun w => U w s)) ∧
      |q| * ((Real.sqrt 3)^l*(Cemb*‖spatialSobolevTraceSize U (l+2)‖)) ≤ Ucap*weight (l+b) aJet r) →
    ∀ j ≤ N, ∀ l, l+j ≤ k → ∀ x, ‖J l j u x‖ ≤ ((Fcap+Ucap)*(1+12*C*(N:ℝ))^j)*weight (l+j+b) aJet r := by
  obtain ⟨Cemb,hCemb,hEmb⟩ := exists_norm_orderedWordJet_le_spatialSobolevTraceSize (E := AcousticFibre)
  refine ⟨Cemb,hCemb,?_⟩
  intro T a R hT hR v c M G U N k b t q aJet r C Fcap Ucap haJet hr hC hFcap hUcap
    I S χ u F A B J hv hc hM hG hRep hFirst hLower hPrincipal hForce hTrace
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => χ z.2) := (conjugatingWeight_contDiff a R).comp contDiff_snd
  have hu : ContDiffOn ℝ ∞ u S := hχ.contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hM.snd.prodMk hM.fst))
  have hF : ContDiffOn ℝ ∞ F S := hχ.contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  have hZ : ContDiffOn ℝ ∞ (fun z => energyPairMap (c z,v z)) S :=
    energyPairMap.contDiff.comp_contDiffOn (hc.prodMk hv)
  have hA := weightedProfileMeanCoefficient_contDiffOn hT a hR hZ
  have hRate (s : I) (x : Space) := closedLinearSound_hasDerivWithinAt_of_firstTimeGrade A F u hu s x (hFirst s x)
  have hCont (f : SpaceTime → AcousticFibre) (hf : ContDiffOn ℝ ∞ f S) (l j : ℕ) : Continuous (J l j f) :=
    continuous_scaled_axisWordJet _ (profileSlabTimeSlice_contDiff hT hf j t) l q
  have hRead : (U [] t : Space → AcousticFibre) =ᵐ[volume] profileSlabTimeSlice T u 0 t := by
    have hZero : profileSlabTimeSlice T u 0 t = fun x => u (t,x) := by
      funext x
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
    rw [hZero]
    exact hRep t
  have hBase (l : ℕ) (hl : l ≤ k) : MemLp (J l 0 u) ∞ volume ∧
      lpNorm (J l 0 u) ∞ volume ≤ Ucap*weight (l+b) aJet r := by
    obtain ⟨hWeak,hSize⟩ := hTrace l hl
    apply memLp_top_and_lpNorm_le_of_pointwise (hCont u hu l 0)
    intro x
    change ‖q • orderedWordJet axis (profileSlabTimeSlice T u 0 t) x l‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hEmb U l hWeak t _ (profileSlabTimeSlice_contDiff hT hu 0 t) hRead x)
      (abs_nonneg q)).trans hSize
  have hBounds := closedLinearSound_finiteTimeGrades_le_totalWeight hT (ν := volume) (p := ∞) le_top
    A F u N k b t q haJet hr hC hFcap hUcap hA hF hu hRate hLower hPrincipal
    (fun j hj l hl => memLp_top_and_lpNorm_le_of_pointwise (hCont F hF l j) (hForce j hj l hl)) hBase
  intro j hj l hl x
  obtain ⟨hLp,hNorm⟩ := hBounds j hj l hl
  exact (norm_le_of_essential_bound_of_continuous (hCont u hu l j) (ae_le_lpNorm_exponent_top hLp) x).trans hNorm

end ChaplyginBlowup.Acoustic
