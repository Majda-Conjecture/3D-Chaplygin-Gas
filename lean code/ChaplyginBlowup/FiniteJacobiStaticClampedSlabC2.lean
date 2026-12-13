import ChaplyginBlowup.FiniteJacobiStaticCoefficientSliceWords
import ChaplyginBlowup.MeasurableTimeSpatialWords
import ChaplyginBlowup.FiniteClampedSpatialCoefficient
import ChaplyginBlowup.ClampedCoefficientTime

/-! Finite spatial coefficient bounds for the same static Jacobi row
throughout the closed slab. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev
local notation "μ" => (volume : Measure Space)

set_option maxHeartbeats 12000000 in
theorem exists_finite_jacobiStaticCoefficient_clampedSlabC2 {ι : Type*}
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) (b a₀ : ℕ) :
    ∃ low high : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, b ≤ n → ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ 2 v (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (J : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[μ] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[μ] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ J
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    let f (i j : Fin 3) (t : ℝ) (x : Space) :=
      (jacobiBesselValueCoefficient a R (v ∘ clampTime hT.le) i (true,j) (t,x) : ℂ)
    (∀ t i j, ContDiff ℝ ∞ (f i j t)) ∧
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (f i j z.1) z.2)
      ((timeMeasure T).prod μ)) ∧
    ∃ (s : Fin 3 → Fin 3 → List Space → ℝ) (U : Fin 3 → Fin 3 → ℝ → List Space → HilbertSpatialL2 ℂ),
      (∀ i j l, l.length+2 ≤ n+1 → ∀ t x, ‖orderedDerivative l (f i j t) x‖ ≤ s i j l) ∧
      ∀ i j t,
        (∀ l : List Space, l.length ≤ n+1 → (U i j t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (f i j t)) ∧
        HasSpatialWeakDerivativesTo (n+1) (U i j t) ∧
        (∀ k ≤ b+1, spatialWordMaximum (U i j t) k ≤ P^low) ∧
        (∀ k ≤ n+1, spatialWordMaximum (U i j t) k ≤
          P^(high*(n+2))*Real.exp ((high:ℝ)*((n:ℝ)+2)^3)*B (n+1)) := by
  obtain ⟨low,high,hWords⟩ := exists_finiteJacobiStaticCoefficient_weakWords_of_slices basis b a₀
  refine ⟨low,high,?_⟩
  intro T P a R hT hP hR ha n hbn c γ v I hRange hv hvs hc hγ G Γ J hG hΓ hG₀ hΓ₀ B hBase f
  obtain ⟨V,hV⟩ := hWords hT hP hR ha hbn c γ v hRange hvs hc hγ G Γ J hG hΓ hG₀ hΓ₀ hBase
  let raw (i j : Fin 3) (z : SpaceTime) := (jacobiBesselValueCoefficient a R v i (true,j) z : ℂ)
  let r (t : ℝ) := projIcc 0 T hT.le t
  have he (i j : Fin 3) (t : ℝ) : f i j t = fun x => raw i j (r t,x) := by
    funext x
    simp only [f,raw,r,jacobiBesselValueCoefficient_clampTime,Function.comp_apply,clampTime]
  have hClosed (i j : Fin 3) : ContDiffOn ℝ 1 (raw i j) (I ×ˢ (univ : Set Space)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (jacobiBesselValueCoefficient_contDiffOn_one (uniqueDiffOn_Icc hT) hv a
        (zero_lt_one.trans_le hR) i (true,j))
  have hSmooth (t : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (f i j t) := by
    rw [he]
    exact Complex.ofRealCLM.contDiff.comp
      (jacobiBesselValueCoefficient_contDiff_slice (hvs (r t)) a (zero_lt_one.trans_le hR) i (true,j))
  let U (i j : Fin 3) (t : ℝ) := V i j (r t)
  have hU (i j : Fin 3) (t : ℝ) :
      (∀ l : List Space, l.length ≤ n+1 → (U i j t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (f i j t)) ∧
      HasSpatialWeakDerivativesTo (n+1) (U i j t) ∧
      (∀ k ≤ b+1, spatialWordMaximum (U i j t) k ≤ P^low) ∧
      (∀ k ≤ n+1, spatialWordMaximum (U i j t) k ≤
        P^(high*(n+2))*Real.exp ((high:ℝ)*((n:ℝ)+2)^3)*B (n+1)) := by
    rw [he]
    exact hV i j (r t)
  have hBudget : 0 ≤ P^(high*(n+2))*Real.exp ((high:ℝ)*((n:ℝ)+2)^3)*B (n+1) := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    positivity
  have hCaps (i j : Fin 3) := exists_finite_spatialCoefficient_word_caps (n+1)
    (f i j) (U i j) (fun t => hSmooth t i j) (fun t => (hU i j t).2.1)
    (fun t => (hU i j t).1) hBudget (fun t => (hU i j t).2.2.2)
  choose s hs₀ hs using hCaps
  refine ⟨hSmooth,?_,s,U,hs,hU⟩
  intro i j l
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hSub : O ⊆ I ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hM := aestronglyMeasurable_spatialWord_on_timeCylinder
    ((hClosed i j).continuousOn.mono hSub)
    (fun t ht => Complex.ofRealCLM.contDiff.comp
      (jacobiBesselValueCoefficient_contDiff_slice (hvs ⟨t,Ioo_subset_Icc_self ht⟩) a
        (zero_lt_one.trans_le hR) i (true,j))) l
  apply hM.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)] with z hz
  change z.1 ∈ Ioo 0 T at hz
  rw [he,show (r z.1:ℝ) = z.1 from congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self hz))]

end ChaplyginBlowup.Acoustic
