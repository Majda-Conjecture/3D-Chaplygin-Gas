import ChaplyginBlowup.MassProjectionFixedOrder
import ChaplyginBlowup.MassGradientContinuousJets
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! The mass-solenoidal part of the continuous source G₁ is continuous
in the same fixed Sobolev order, including at both time endpoints. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 9000000 in
theorem exists_massSolenoidal_fixedTrace {T κ d B : ℝ} {m : ℕ}
    (hT : 0 < T) (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (ρ : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let A (t : I) := fun l : List Space => orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    (∀ (t : I) x, κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d) →
    (∀ (t : I) (l : List Space), l.length ≤ m → MemLp (A t l) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length < m →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) →
    (∀ l : List Space, l.length ≤ m → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) →
    (∀ (t : I) (l : List (Fin 3)), l ≠ [] → l.length ≤ m →
      ∀ᵐ x ∂volume, ‖A t (l.map axis) x‖ ≤ B) →
    ∀ (Q : List Space → Trace T SpatialL2), (∀ t, HasSpatialWeakDerivativesTo m (fun l => Q l t)) →
    let C := (1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ)
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (Q [] (leftEndpoint hT.le) = 0 → V [] (leftEndpoint hT.le) = 0) ∧
      (∀ t : I, let μ := massMeasure (fun x => ρ (t,x))
        ∃ J : SpatialL2 →L[ℝ] Fields μ, (∀ u : SpatialL2, (J u : Space → Space) =ᵐ[μ] u) ∧
          J (V [] t) = J (Q [] t)-projection μ (J (Q [] t))) ∧
      ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*C*‖spatialSobolevTraceSize Q m‖ := by
  intro I A hρ hRange hA hDer hCont hCap Q hQ C
  have hMem (t : I) : MemLp (fun x => ρ (t,x)) ∞ (volume : Measure Space) :=
    memLp_top_of_bound (hρ t).continuous.aestronglyMeasurable d (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hκ.le.trans (hRange t x).1)]
      exact (hRange t x).2)
  obtain ⟨V,hV,hZero,hProj⟩ := exists_massSolenoidal_spatialTrace hT hκ hd m ρ
    (fun t => (hρ t).continuous) hRange hMem hA hDer hCont Q hQ
  refine ⟨V,hV,hZero,fun t => ?_,?_⟩
  · obtain ⟨J,_,hJ,hEq⟩ := hProj t
    exact ⟨J,hJ,hEq⟩
  let F := ‖spatialSobolevTraceSize Q m‖
  have hF : 0 ≤ F := norm_nonneg _
  have hCF : 0 ≤ C*F := by dsimp only [C]; positivity
  refine (spatialSobolevTraceSize_le_of_wordBounds _ _ hCF ?_).trans_eq (by ring)
  intro j hj i
  apply (ContinuousMap.norm_le _ hCF).mpr
  intro t
  let q (l : List Space) := Q l t
  have hqN (l : List (Fin 3)) (hl : l.length ≤ m) : ‖q (l.map axis)‖ ≤ F := by
    simpa only [q,List.ofFn_get] using ((Q (l.map axis)).norm_coe_le_norm t).trans
      (by simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize Q hl l.get)
  obtain ⟨u,J,hu,hJ,hJ₀,huNorm⟩ := exists_massProjection_fixed_word_bounds (hρ t)
    hκ (hRange t) hB (hA t) (hDer t) (hCap t) q (hQ t) hF hqN
  obtain ⟨J',_,hJ',hV₀⟩ := hProj t
  have hSame : J' = J := by
    ext1 f
    exact Lp.ext ((hJ' f).trans (hJ f).symm)
  have hUeq : J (V [] t) = J ((q-u) []) := by
    rw [hSame] at hV₀
    change J (V [] t) = J (q []-u [])
    rw [map_sub,hJ₀]
    exact hV₀
  obtain ⟨_,hComp⟩ := volume_le_massMeasure hκ (fun x => (hRange t x).1)
  have hac : (volume : Measure Space) ≪ massMeasure (fun x => ρ (t,x)) :=
    Measure.absolutelyContinuous_of_le_smul hComp
  have hvBase : V [] t = (q-u) [] := by
    have h := hJ (V [] t)
    rw [hUeq] at h
    exact Lp.ext (hac.ae_le (h.symm.trans (hJ ((q-u) []))))
  have hvWord := (hV t).eq_of_base (fun l e hl => (hQ t l e hl).sub (hu l e hl)) hvBase
    ((List.ofFn i).map axis) (by simp [hj]) (by simp [hj])
  rw [hvWord]
  exact (huNorm (List.ofFn i) (by simpa only [List.length_ofFn] using hj)).1

end ChaplyginBlowup.Acoustic
