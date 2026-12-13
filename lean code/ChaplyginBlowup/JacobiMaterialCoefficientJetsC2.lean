import ChaplyginBlowup.JacobiMaterialCoefficientJets
import ChaplyginBlowup.JacobiMaterialCoefficientSobolevC2
import ChaplyginBlowup.MeasurableTimeSpatialWords

/-! Represent the material derivatives in the \(G_0\) product
estimate by actual spatial weak derivatives on the time slab.
The same representatives give both the fixed and high Sobolev bounds. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_jacobiMaterialCoefficients_timeWords_of_contDiffTwo :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}
      (v : SpaceTime → Space) (h : SpaceTime → ℝ) (a : ℝ) {R : ℝ}, 0 < R →
    let I := Ioo (0:ℝ) T
    let O := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ 2 v O → ContDiffOn ℝ 2 h O →
    (∀ t ∈ I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t ∈ I, ContDiff ℝ ∞ (fun x => spatialGradient h (t,x))) →
    ∀ (b m : ℕ), 4 ≤ b → b ≤ m →
    ∀ {V₀ V₁ H₀ H₁ E₀ E₁ : ℝ}, 0 < V₀ → 0 ≤ V₁ → 0 ≤ H₀ → 0 ≤ H₁ → 0 ≤ E₀ → 0 ≤ E₁ →
    let e (z : SpaceTime) := materialDerivative v v z+spatialGradient h z
    (∀ t ∈ I, ContDiff ℝ ∞ (fun x => e (t,x))) →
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
    (∀ i j t, t ∈ I → ContDiff ℝ ∞ (A i j t)) ∧
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) ∧
    ∃ U : Fin 3 → (Bool × Fin 3) → ℝ → List Space → HilbertSpatialL2 ℂ,
      ∀ i j t, t ∈ I →
        (∀ l : List Space, l.length ≤ m →
          (U i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i j t)) ∧
        HasSpatialWeakDerivativesTo m (U i j t) ∧
        (∀ k ≤ b, spatialWordMaximum (U i j t) k ≤ L) ∧
        (∀ k ≤ m, spatialWordMaximum (U i j t) k ≤ H) := by
  obtain ⟨C,hC,hBound⟩ := exists_jacobiMaterialCoefficients_wordLp_bound_of_contDiffTwo
  refine ⟨C,hC,?_⟩
  intro T v h a R hR I O hv hh hvS hhS b m hb hbm V₀ V₁ H₀ H₁ E₀ E₁ hV₀ hV₁ hH₀ hH₁ hE₀ hE₁
    e heS hDecay Estimates hEst W L H A
  have hI : IsOpen I := isOpen_Ioo
  have hO : IsOpen O := hI.prod isOpen_univ
  let D (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) :=
    Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i j) z)
  have hV (i : Fin 3) (j : Bool × Fin 3) :
      ContDiffOn ℝ 1 (jacobiBesselValueCoefficient a R v i j) O :=
    jacobiBesselValueCoefficient_contDiffOn_one hI.uniqueDiffOn hv a hR i j
  have hD (i : Fin 3) (j : Bool × Fin 3) : ContinuousOn (D i j) O := by
    have hE := (hV i j).fderiv_of_isOpen hO (m := 0) (by norm_num)
    have hM : ContDiffOn ℝ 0
        (materialDerivative v (jacobiBesselValueCoefficient a R v i j)) O :=
      hE.clm_apply (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
    exact Complex.ofRealCLM.continuous.comp_continuousOn hM.continuousOn
  have hEq (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) :
      A i j t = (fun x => D i j (t,x)) := funext fun x =>
    jacobiBesselMaterialCoefficient_eq_of_C1 hO i j ⟨ht,mem_univ x⟩ (hV i j)
  have hSmoothD (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) :
      ContDiff ℝ ∞ (fun x => D i j (t,x)) := by
    have hIn (x : Space) : (t,x) ∈ O := ⟨ht,mem_univ x⟩
    have hVx (x : Space) : DifferentiableAt ℝ v (t,x) :=
      (hv.contDiffAt (hO.mem_nhds (hIn x))).differentiableAt (by norm_num)
    have hΩ (x : Space) : DifferentiableAt ℝ (velocitySkew v) (t,x) :=
      ((velocitySkew_contDiffOn_one_of_contDiffTwo hO hv).contDiffAt
        (hO.mem_nhds (hIn x))).differentiableAt one_ne_zero
    let g := conjugatingLogGradient a R
    have hg := conjugatingLogGradient_contDiff a hR
    have hA : ContDiff ℝ ∞ (fun x => materialDerivative v v (t,x)) := by
      have h' := (heS t ht).sub (hhS t ht)
      change ContDiff ℝ ∞ (fun x => (materialDerivative v v (t,x)+spatialGradient h (t,x))-
        spatialGradient h (t,x)) at h'
      simpa only [add_sub_cancel_right] using h'
    rcases j with ⟨j,k⟩
    cases j
    · let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      let G (w : SpaceTime) := g w.2
      have hG : ContDiff ℝ ∞ G := hg.comp contDiff_snd
      have hEval : (fun x => D i (false,k) (t,x)) = fun x =>
          Complex.ofReal (P (fderiv ℝ g x (v (t,x)))) := by
        funext x
        change Complex.ofReal (directional (1,v (t,x)) (P ∘ G) (t,x)) = _
        rw [directional_map P _ (hG.differentiable (by simp) _)]
        change (P (materialDerivative v G (t,x)) : ℂ) = _
        rw [materialDerivative_conjugatingLogGradient a hR]
      rw [hEval]
      exact (Complex.ofRealCLM.comp P).contDiff.comp
        ((hg.fderiv_right (m := ∞) (by simp)).clm_apply (hvS t ht))
    · let P := Complex.ofRealCLM.comp (EuclideanSpace.proj (i,k) : SpatialMatrixEntries →L[ℝ] ℝ)
      let Q := (axis k i) • Complex.ofRealCLM
      let B (x : Space) := spatialOperatorEntries (materialDerivative v (velocitySkew v) (t,x))
      let C (x : Space) := materialDerivative v (fun z => ⟪v z,g z.2⟫_ℝ) (t,x)
      have hBS := spatialOperatorEntries.contDiff.comp
        (materialDerivative_velocitySkew_contDiff_slice hO hIn hv hh (hvS t ht) (heS t ht))
      have hCS := materialDerivative_weightDrift_contDiff_slice hVx a hR (hvS t ht) hA
      have hEval : (fun x => D i (true,k) (t,x)) = (P ∘ B)-(Q ∘ C) :=
        funext fun x => jacobiBesselSkewMaterial_eq (hVx x) (hΩ x) a hR i k
      rw [hEval]
      exact (P.contDiff.comp hBS).sub (Q.contDiff.comp hCS)
  have hSmooth (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) :
      ContDiff ℝ ∞ (A i j t) := by
    rw [hEq i j t ht]
    exact hSmoothD i j t ht
  refine ⟨hSmooth,?_,?_⟩
  · intro i j l
    refine (aestronglyMeasurable_spatialWord_on_timeCylinder (hD i j) (hSmoothD i j) l).congr ?_
    rw [← slabVolume_eq_prod T]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) hO.measurableSet] with z hz
    rw [hEq i j z.1 hz.1]
  have hWords (t : ℝ) (ht : t ∈ I) (n : ℕ) (hbn : b ≤ n)
      {V F E : ℝ} (hV : 0 ≤ V) (hF : 0 ≤ F) (hE : 0 ≤ E) (hData : Estimates n V F E t)
      (i : Fin 3) (j : Bool × Fin 3) (l : List (Fin 3)) (hl : l.length ≤ n) :
      MemLp (orderedDerivative (l.map axis) (A i j t)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) (A i j t)) 2 volume ≤
          C*((2:ℝ)^n*W n*(E+F+(1+2*V₀)*V)) := by
    obtain ⟨hTop,hCoeff⟩ := hData
    have hw := hBound hI t ht hv hh (hvS t ht) (hhS t ht) (heS t ht) a hR b n hb hbn hV₀ hV hF hE (hDecay t ht)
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
