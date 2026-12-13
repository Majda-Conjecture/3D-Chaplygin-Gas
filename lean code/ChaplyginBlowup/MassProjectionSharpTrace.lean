import ChaplyginBlowup.MassProjectionSharpEstimates
import ChaplyginBlowup.MassGradientContinuousJets
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Physical Sobolev bounds for the two parts of the continuous source in
the proof of (3.74). Identify each spatial solution with the continuous
projection before taking the supremum over the closed time interval. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev
open Sobolev (coordinateJet)

private theorem source_word_trace_bound {T : ℝ} (Q : List Space → Trace T SpatialL2)
    {n : ℕ} (I : List (Fin 3)) (hI : I.length ≤ n) (t : Icc (0:ℝ) T) :
    ‖Q (I.map axis) t‖ ≤ ‖spatialSobolevTraceSize Q n‖ := by
  exact ((Q (I.map axis)).norm_coe_le_norm t).trans (by
    simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize Q hI I.get)

set_option maxHeartbeats 7000000 in
/-- For a continuous physical source G₁, construct its mass-solenoidal
part V. Bound V and the gradient part G₁−V in the physical CₜHⁿ norm.
The last conclusion applies directly to u = z + V once z has its trace. -/
theorem exists_massProjection_sharp_trace_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {T κ d : ℝ}, 0 < T → 0 < κ →
    ∀ {b m : ℕ}, 2 ≤ b → b ≤ m → ∀ (ρ : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let μ (t : I) := massMeasure (fun x => ρ (t,x))
    let A (t : I) (l : List Space) := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    (∀ (t : I) x, κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d) →
    (∀ (t : I) (l : List Space), l.length ≤ m → MemLp (A t l) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length < m →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) →
    (∀ l : List Space, l.length ≤ m → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) →
    ∀ (Q : List Space → Trace T SpatialL2),
    (∀ t : I, HasSpatialWeakDerivativesTo m (fun l => Q l t)) →
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t : I, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ t : I, ∃ J : SpatialL2 →L[ℝ] Fields (μ t),
        (∀ y : SpatialL2, (J y : Space → Space) =ᵐ[μ t] y) ∧
        J (V [] t) = J (Q [] t)-projection (μ t) (J (Q [] t))) ∧
      (∀ t : I, (t:ℝ) = 0 → Q [] t = 0 → V [] t = 0) ∧
      ∀ {L H : ℝ}, 0 ≤ L → 0 ≤ H →
      (∀ (t : I) (w : List (Fin 3)), w ≠ [] → w.length ≤ b →
        ∀ᵐ x ∂(volume : Measure Space), ‖coordinateJet (fun y => ρ (t,y)) w x‖ ≤ L) →
      (∀ (t : I) (w : List (Fin 3)), w ≠ [] → w.length ≤ m →
        eLpNorm (coordinateJet (fun y => ρ (t,y)) w) 2 volume ≤ ENNReal.ofReal H) →
      let F₀ := ‖spatialSobolevTraceSize Q b‖
      let F₁ := ‖spatialSobolevTraceSize Q m‖
      let K₀ := (1+(2:ℝ)^b*L/κ)^b*((κ+d)/κ)
      let E := Real.exp (3*((m:ℝ)+1)^2*Real.log ((m:ℝ)+2))
      let K₁ := (1+E*L/κ)^(m-b)*(K₀+(κ+d)/κ+E/κ*(12*C*K₀))
      let G (l : List Space) := Q l-V l
      ‖spatialSobolevTraceSize V b‖ ≤ (2:ℝ)^b*(K₀*F₀) ∧
      ‖spatialSobolevTraceSize G b‖ ≤ (2:ℝ)^b*((1+K₀)*F₀) ∧
      ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*(K₁*(F₁+H*F₀)) ∧
      ‖spatialSobolevTraceSize G m‖ ≤ (2:ℝ)^m*((1+K₁)*(F₁+H*F₀)) ∧
      ∀ Z : List Space → Trace T SpatialL2,
        ‖spatialSobolevTraceSize (fun l => Z l+V l) m‖ ≤
          (2:ℝ)^m*(‖spatialSobolevTraceSize Z m‖+K₁*(F₁+H*F₀)) := by
  obtain ⟨C,hC,hSpatial⟩ := exists_massProjection_sharp_word_bounds
  refine ⟨C,hC,?_⟩
  intro T κ d hT hκ b m hb hbm ρ I μ A hρ hRange hAs hCs hAt Q hQ
  let t₀ : I := leftEndpoint hT.le
  have hd : 0 ≤ d := hκ.le.trans ((hRange t₀ 0).1.trans (hRange t₀ 0).2)
  have hMem (t : I) : MemLp (fun x => ρ (t,x)) ∞ (volume : Measure Space) := by
    apply memLp_top_of_bound (hρ t).continuous.aestronglyMeasurable d
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hκ.le.trans (hRange t x).1)]
      exact (hRange t x).2
  obtain ⟨V,hV,hZero,hSol⟩ := exists_massSolenoidal_spatialTrace hT hκ hd m ρ
    (fun t => (hρ t).continuous) hRange hMem hAs hCs hAt Q hQ
  refine ⟨V,hV,fun t => ?_,?_,?_⟩
  · obtain ⟨J,_,hJ,hE⟩ := hSol t
    exact ⟨J,hJ,hE⟩
  · intro t ht
    have he : t = t₀ := Subtype.ext ht
    subst t
    exact hZero
  intro L H hL hH hLo hHi F₀ F₁ K₀ E K₁ G
  have hF₀ : 0 ≤ F₀ := norm_nonneg _
  have hF₁ : 0 ≤ F₁ := norm_nonneg _
  have hF : F₀ ≤ F₁ := norm_spatialSobolevTraceSize_monotone Q hbm
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hSum : 0 ≤ F₁+H*F₀ := add_nonneg hF₁ (mul_nonneg hH hF₀)
  have hPoint (t : I) :
      (∀ w : List (Fin 3), w.length ≤ b → ‖V (w.map axis) t‖ ≤ K₀*F₀ ∧
        ‖G (w.map axis) t‖ ≤ (1+K₀)*F₀) ∧
      (∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis) t‖ ≤ K₁*(F₁+H*F₀) ∧
        ‖G (w.map axis) t‖ ≤ (1+K₁)*(F₁+H*F₀)) := by
    obtain ⟨u,J,hu,hJ,hP,hEst⟩ := hSpatial hb hbm (hρ t) hκ (hRange t) (hAs t) (hCs t)
      (fun l => Q l t) (hQ t)
    obtain ⟨J',_,hJ',hVproj⟩ := hSol t
    have hMap : J' = J := ContinuousLinearMap.ext fun y => Lp.ext ((hJ' y).trans (hJ y).symm)
    rw [hMap] at hVproj
    have hEq : J (V [] t) = J (Q [] t-u []) := by rw [hVproj,map_sub,hP]
    have hRep := hJ (V [] t)
    rw [hEq] at hRep
    obtain ⟨k,hk⟩ := volume_le_massMeasure hκ (fun x => (hRange t x).1)
    have hBack : (volume : Measure Space) ≪ μ t := Measure.absolutelyContinuous_of_le_smul hk
    have hBase : V [] t = Q [] t-u [] := Lp.ext (hBack.ae_le (hRep.symm.trans (hJ _)))
    have hSub : HasSpatialWeakDerivativesTo m (fun l => Q l t-u l) :=
      fun l e hl => (hQ t l e hl).sub (hu l e hl)
    have hId (w : List (Fin 3)) (hw : w.length ≤ m) :
        V (w.map axis) t = Q (w.map axis) t-u (w.map axis) ∧
        G (w.map axis) t = u (w.map axis) := by
      have hl : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
      have hv := (hV t).eq_of_base hSub hBase (w.map axis) hl hl
      refine ⟨hv,?_⟩
      change Q (w.map axis) t-V (w.map axis) t = u (w.map axis)
      rw [hv,sub_sub_cancel]
    obtain ⟨hbnd,hmnd⟩ := hEst hL hH hF₀ hF (hLo t) (hHi t)
      (fun w hw => source_word_trace_bound Q w hw t) (fun w hw => source_word_trace_bound Q w hw t)
    constructor
    · intro w hw
      obtain ⟨hv,hg⟩ := hId w (hw.trans hbm)
      rw [hv,hg]
      exact hbnd w hw
    · intro w hw
      obtain ⟨hv,hg⟩ := hId w hw
      rw [hv,hg]
      exact hmnd w hw
  have hWord (n : ℕ) (W : List Space → Trace T SpatialL2) {D : ℝ} (hD : 0 ≤ D)
      (h : ∀ t : I, ∀ w : List (Fin 3), w.length ≤ n → ‖W (w.map axis) t‖ ≤ D) :
      ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^n*D := by
    apply spatialSobolevTraceSize_le_of_wordBounds n W hD
    intro k hk w
    exact (ContinuousMap.norm_le _ hD).mpr fun t => h t (List.ofFn w) (by simpa only [List.length_ofFn])
  refine ⟨hWord b V (mul_nonneg hK₀ hF₀) (fun t w hw => ((hPoint t).1 w hw).1),
    hWord b G (by positivity) (fun t w hw => ((hPoint t).1 w hw).2),
    hWord m V (mul_nonneg hK₁ hSum) (fun t w hw => ((hPoint t).2 w hw).1),
    hWord m G (by positivity) (fun t w hw => ((hPoint t).2 w hw).2),?_⟩
  intro Z
  apply hWord m (fun l => Z l+V l) (add_nonneg (norm_nonneg _) (mul_nonneg hK₁ hSum))
  intro t w hw
  exact (norm_add_le (Z (w.map axis) t) (V (w.map axis) t)).trans
    (add_le_add (source_word_trace_bound Z w hw t) (((hPoint t).2 w hw).1))

end ChaplyginBlowup.Helmholtz
