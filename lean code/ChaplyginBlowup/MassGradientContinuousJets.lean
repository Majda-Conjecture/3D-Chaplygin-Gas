import ChaplyginBlowup.MassGradientSpatialRegularity
import ChaplyginBlowup.FixedProjectionContinuousJets
import ChaplyginBlowup.MassProjectionFixedComparison
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! The mass-weighted potential projection and its finite spatial
derivatives are continuous at every time, including both slab endpoints.
The constraints are those of the unweighted gradient subspace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev Variational
open scoped NNReal

set_option maxHeartbeats 11000000 in
theorem exists_massGradient_continuousWeakDerivatives {I : Type*} [TopologicalSpace I]
    (n : ℕ) (ρ : I → Space → ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hcbd : ∀ t, ∀ᵐ x ∂(volume : Measure Space), c ≤ ρ t x)
    (hAs : ∀ t (l : List Space), l.length ≤ n →
      MemLp (orderedDerivative l (densityOperator (ρ t))) ∞ (volume : Measure Space))
    (hCs : ∀ t (l : List Space), l.length < n →
      ContDiff ℝ 1 (orderedDerivative l (densityOperator (ρ t))) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (orderedDerivative l (densityOperator (ρ t))) x‖ ≤ D)
    (hTime : ∀ (l : List Space) (hl : l.length ≤ n),
      Continuous (fun t => spatialCoefficientL2 (hAs t l hl)))
    (q : I → List Space → SpatialL2) (hq : ∀ t, HasSpatialWeakDerivativesTo n (q t))
    (hqTime : ∀ l : List Space, l.length ≤ n → Continuous (fun t => q t l)) :
    let W := gradientSpace (volume : Measure Space)
    let B (t : I) (l : List Space) : SpatialL2 →L[ℝ] SpatialL2 :=
      if hl : l.length ≤ n then spatialCoefficientL2 (hAs t l hl) else 0
    ∃ u : I → List Space → SpatialL2, (∀ t, HasSpatialWeakDerivativesTo n (u t)) ∧
      (∀ t (φ : ScalarTest), ∫ x, ρ t x * ⟪u t [] x-q t [] x,gradient φ x⟫ = 0) ∧
      ∀ (l : List Space), l.length ≤ n → Continuous (fun t => u t l) ∧
        ∀ t, let g := B t [] (q t l)+spatialWeakCommutator (B t) (fun j => q t j-u t j) l
          u t l ∈ W ∧ W.starProjection (B t [] (u t l)) = W.starProjection g ∧
            c*‖u t l‖ ≤ ‖W.starProjection g‖ := by
  intro W B
  have hExist (t : I) := exists_massGradient_spatialWeakDerivatives n (hρ t) hc (hcbd t)
    (hAs t) (hCs t) (q t) (hq t)
  choose u hu hMass hEq using hExist
  have hB (l : List Space) (hl : l.length ≤ n) : Continuous (fun t => B t l) := by
    simpa only [B,dif_pos hl] using hTime l hl
  have hB₀ (t : I) : B t [] = spatialCoefficientL2 (densityOperator_memLp (hρ t)) :=
    dif_pos (Nat.zero_le _)
  have hCo (t : I) (z : SpatialL2) (_ : z ∈ W) : c*‖z‖^2 ≤ ⟪B t [] z,z⟫ := by
    rw [hB₀]
    exact densityOperator_coercive (hρ t) (hcbd t) z
  let G (t : I) (l : List Space) :=
    B t [] (q t l)+spatialWeakCommutator (B t) (q t) l
  have hG (l : List Space) (hl : l.length ≤ n) : Continuous (fun t => G t l) :=
    ((hB [] (Nat.zero_le _)).clm_apply (hqTime l hl)).add
      (continuous_spatialWeakCommutator l B q (fun j hj => hB j (hj.trans hl))
        (fun j hj => hqTime j (hj.le.trans hl)))
  have hSolve (t : I) (l : List Space) (hl : l.length ≤ n) :
      u t l ∈ W ∧ W.starProjection (B t [] (u t l)) =
        W.starProjection (G t l-spatialWeakCommutator (B t) (u t) l) := by
    obtain ⟨hMem,hProj,_⟩ := hEq t l hl
    refine ⟨hMem,?_⟩
    change W.starProjection (B t [] (u t l)) = W.starProjection
      (B t [] (q t l)+spatialWeakCommutator (B t) (fun j => q t j-u t j) l) at hProj
    rw [spatialWeakCommutator_sub,← add_sub_assoc] at hProj
    exact hProj
  exact ⟨u,hu,hMass,fun l hl =>
    ⟨fixedProjection_spatialJets_continuous n W B G u hB hG hc hCo hSolve l hl,
      fun t => hEq t l hl⟩⟩

set_option maxHeartbeats 13000000 in
theorem exists_massSolenoidal_spatialTrace {T m C : ℝ} (hT : 0 < T)
    (hm : 0 < m) (hC : 0 ≤ C) (n : ℕ) (ρ : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let μ (t : I) := massMeasure (fun x => ρ (t,x))
    let A (t : I) (l : List Space) := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ t : I, Continuous (fun x => ρ (t,x))) →
    (∀ (t : I) x, m ≤ ρ (t,x) ∧ ρ (t,x) ≤ C) →
    (∀ t : I, MemLp (fun x => ρ (t,x)) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length ≤ n → MemLp (A t l) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length < n →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) →
    (∀ l : List Space, l.length ≤ n → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) →
    ∀ (Q : List Space → Trace T SpatialL2),
    (∀ t : I, HasSpatialWeakDerivativesTo n (fun l => Q l t)) →
    ∃ U : List Space → Trace T SpatialL2,
      (∀ t : I, HasSpatialWeakDerivativesTo n (fun l => U l t)) ∧
      (Q [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = 0) ∧
      ∀ t : I, ∃ J : SpatialL2 →L[ℝ] Fields (μ t), ‖J‖ ≤ Real.sqrt C ∧
        (∀ u : SpatialL2, (J u : Space → Space) =ᵐ[μ t] u) ∧
        J (U [] t) = J (Q [] t)-projection (μ t) (J (Q [] t)) := by
  intro I μ A hρ hB hMem hAs hDiff hContinuous Q hQ
  have hTime (l : List Space) (hl : l.length ≤ n) :
      Continuous (fun t : I => spatialCoefficientL2 (hAs t l hl)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hContinuous l hl s (ε/2) (half_pos hε)] with t ht
    rw [dist_eq_norm,← spatialCoefficientL2_sub]
    exact (spatialCoefficientL2_norm_le _ (half_pos hε).le (Eventually.of_forall ht)).trans_lt
      (half_lt_self hε)
  have hLower (t : I) : ∀ᵐ x ∂(volume : Measure Space), m ≤ ρ (t,x) :=
    Eventually.of_forall fun x => (hB t x).1
  obtain ⟨u,hu,hMass,hSolve⟩ := exists_massGradient_continuousWeakDerivatives n
    (fun (t : I) x => ρ (t,x)) hm hMem hLower hAs hDiff hTime (fun t l => Q l t)
    hQ (fun l _ => (Q l).continuous)
  let P (l : List Space) : Trace T SpatialL2 :=
    if hl : l.length ≤ n then ⟨fun t => u t l,(hSolve l hl).1⟩ else 0
  have hP (l : List Space) (hl : l.length ≤ n) (t : I) : P l t = u t l := by
    simp only [P,dif_pos hl,ContinuousMap.coe_mk]
  let U (l : List Space) := Q l-P l
  have hU (l : List Space) (hl : l.length ≤ n) (t : I) : U l t = Q l t-u t l := by
    change Q l t-P l t = _
    rw [hP l hl t]
  refine ⟨U,?_,?_,?_⟩
  · intro t l e hl
    change IsSpatialWeakDerivative e (U l t) (U (e::l) t)
    rw [hU l hl.le t,hU (e::l) (show (e::l).length ≤ n from hl) t]
    exact (hQ t l e hl).sub (hu t l e hl)
  · intro h₀
    let t₀ : I := leftEndpoint hT.le
    have h := ((hSolve [] (Nat.zero_le _)).2 t₀).2.2
    have hN : m*‖u t₀ []‖ ≤ 0 := by
      simpa only [h₀,t₀,map_zero,spatialWeakCommutator_nil,add_zero,norm_zero] using h
    have hz : u t₀ [] = 0 := norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hN hm) (norm_nonneg _))
    rw [hU [] (Nat.zero_le _),h₀,hz,sub_zero]
  · intro t
    obtain ⟨J,hJ,hRep,hProj⟩ := exists_massProjection_fixedComparison (hρ t) hm hC
      (fun x => (hB t x).1) (fun x => (hB t x).2)
    refine ⟨J,hJ,hRep,?_⟩
    rw [hU [] (Nat.zero_le _),map_sub,hProj (Q [] t) (u t [])
      (((hSolve [] (Nat.zero_le _)).2 t).1) (hMass t)]

end ChaplyginBlowup.Helmholtz
