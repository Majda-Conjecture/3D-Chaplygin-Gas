import ChaplyginBlowup.JacobiMaterialCoefficientSobolev
import ChaplyginBlowup.AcousticBesselInputTimeBounds
import ChaplyginBlowup.CylindricalJets

/-! Represent the material derivatives in the \(G_0\) product
estimate by actual spatial weak derivatives on the time slab.
The same representatives give both the fixed and high Sobolev bounds. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_jacobiMaterialCoefficients_timeWords :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}
      (v : SpaceTime → Space) (h : SpaceTime → ℝ) (a : ℝ) {R : ℝ}, 0 < R →
    let I := Ioo (0:ℝ) T
    let O := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v O → ContDiffOn ℝ ∞ h O →
    ∀ (b m : ℕ), 4 ≤ b → b ≤ m →
    ∀ {V₀ V₁ H₀ H₁ E₀ E₁ : ℝ}, 0 < V₀ → 0 ≤ V₁ → 0 ≤ H₀ → 0 ≤ H₁ → 0 ≤ E₀ → 0 ≤ E₁ →
    let e (z : SpaceTime) := materialDerivative v v z+spatialGradient h z
    (∀ t ∈ I, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    let Estimates (n : ℕ) (V H E : ℝ) (t : ℝ) :=
      (∀ j ≤ n+1, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ V) ∧
      ∀ l : List (Fin 3), l.length ≤ n →
        let d := orderedDerivative (l.map axis) (fun x => spatialGradient h (t,x))
        let q := orderedDerivative (l.map axis) (fderiv ℝ fun x => e (t,x))
        MemLp d 2 (volume : Measure Space) ∧ lpNorm d 2 volume ≤ H ∧
          MemLp q 2 (volume : Measure Space) ∧ lpNorm q 2 volume ≤ E
    (∀ t ∈ I, Estimates b V₀ H₀ E₀ t ∧ Estimates m V₁ H₁ E₁ t) →
    let W (j : ℕ) := (1+|a|)*(max 1 (R⁻¹))^(j+2)*(2:ℝ)^((j+2)^2+j)
    let L := C*((2:ℝ)^b*W b*(E₀+H₀+(1+2*V₀)*V₀))
    let H := C*((2:ℝ)^m*W m*(E₁+H₁+(1+2*V₀)*V₁))
    let A (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      let f := jacobiBesselValueCoefficient a R v i j
      Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
        partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ)
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) ∧
    ∃ U : Fin 3 → (Bool × Fin 3) → ℝ → List Space → HilbertSpatialL2 ℂ,
      ∀ i j t, t ∈ I →
        (∀ l : List Space, l.length ≤ m →
          (U i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i j t)) ∧
        HasSpatialWeakDerivativesTo m (U i j t) ∧
        (∀ k ≤ b, spatialWordMaximum (U i j t) k ≤ L) ∧
        (∀ k ≤ m, spatialWordMaximum (U i j t) k ≤ H) := by
  obtain ⟨C,hC,hBound⟩ := exists_jacobiMaterialCoefficients_wordLp_bound
  refine ⟨C,hC,?_⟩
  intro T v h a R hR I O hv hh b m hb hbm V₀ V₁ H₀ H₁ E₀ E₁ hV₀ hV₁ hH₀ hH₁ hE₀ hE₁
    e hDecay Estimates hEst W L H A
  have hI : IsOpen I := isOpen_Ioo
  have hO : IsOpen O := hI.prod isOpen_univ
  let D (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) :=
    Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i j) z)
  have hD (i : Fin 3) (j : Bool × Fin 3) : ContDiffOn ℝ ∞ (D i j) O := by
    have hC := jacobiBesselValueCoefficient_contDiffOn_cylinder hI.uniqueDiffOn hv a hR i j
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (materialDerivative_contDiffOn hO hv hC)
  have hEq (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) :
      A i j t = (fun x => D i j (t,x)) :=
    funext (jacobiBesselMaterialCoefficient_eq hI ht hv a hR i j)
  have hSmooth (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (A i j t) := by
    rw [hEq i j t ht]
    exact contDiffOn_univ.mp ((hD i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  refine ⟨?_,?_⟩
  · intro i j l
    rw [← slabVolume_eq_prod T]
    let d := l.map fun x => ((0,x) : SpaceTime)
    have hMeas : AEStronglyMeasurable (orderedDerivative d (D i j)) (slabVolume T) :=
      (orderedDerivative_contDiffOn hO d (hD i j)).continuousOn.aestronglyMeasurable hO.measurableSet
    refine hMeas.congr ((ae_restrict_mem (μ := (volume : Measure SpaceTime)) hO.measurableSet).mono
      fun z hz => ?_)
    change orderedDerivative d (D i j) z = orderedDerivative l (A i j z.1) z.2
    rw [hEq i j z.1 hz.1]
    exact (orderedDerivativeWithin_eqOn_open hO (Subset.rfl) d (D i j) hz).symm.trans
      (orderedDerivativeWithin_spaceSlice hI.uniqueDiffOn (hD i j) hz.1 l z.2)
  have hWords (t : ℝ) (ht : t ∈ I) (n : ℕ) (hbn : b ≤ n)
      {V F E : ℝ} (hV : 0 ≤ V) (hF : 0 ≤ F) (hE : 0 ≤ E) (hData : Estimates n V F E t)
      (i : Fin 3) (j : Bool × Fin 3) (l : List (Fin 3)) (hl : l.length ≤ n) :
      MemLp (orderedDerivative (l.map axis) (A i j t)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) (A i j t)) 2 volume ≤
          C*((2:ℝ)^n*W n*(E+F+(1+2*V₀)*V)) := by
    obtain ⟨hTop,hCoeff⟩ := hData
    have hw := hBound hI t ht hv hh a hR b n hb hbn hV₀ hV hF hE (hDecay t ht)
      hTop (fun k hk => ((hEst t ht).1.1 k hk).2)
      (fun l hl => ⟨(hCoeff l hl).1,(hCoeff l hl).2.1⟩)
      (fun l hl => ⟨(hCoeff l hl).2.2.1,(hCoeff l hl).2.2.2⟩) l hl
    rcases j with ⟨j,k⟩
    cases j
    · rw [hEq i (false,k) t ht]
      exact hw.2 i
    · exact hw.1 i k
  have hAll (i : Fin 3) (j : Bool × Fin 3) (t : I) :
      ∃ U : List Space → HilbertSpatialL2 ℂ,
        (∀ l : List Space, l.length ≤ m → (U l : Space → ℂ) =ᵐ[volume]
          orderedDerivative l (A i j t)) ∧
        HasSpatialWeakDerivativesTo m U ∧
        (∀ k ≤ b, spatialWordMaximum U k ≤ L) ∧
        (∀ k ≤ m, spatialWordMaximum U k ≤ H) := by
    have hLo := hWords t t.property b le_rfl hV₀.le hH₀ hE₀ (hEst t t.property).1 i j
    have hHi := hWords t t.property m hbm hV₁ hH₁ hE₁ (hEst t t.property).2 i j
    exact exists_smoothCoefficient_weakWords_with_bounds (hSmooth i j t t.property) hbm
      (fun l hl => (hHi l hl).1) (fun l hl => (hLo l hl).2) (fun l hl => (hHi l hl).2)
  choose U hU using hAll
  let V (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : List Space → HilbertSpatialL2 ℂ :=
    if ht : t ∈ I then U i j ⟨t,ht⟩ else 0
  refine ⟨V,fun i j t ht => ?_⟩
  simpa only [V,dif_pos ht] using hU i j (⟨t,ht⟩ : I)

end ChaplyginBlowup.Acoustic
