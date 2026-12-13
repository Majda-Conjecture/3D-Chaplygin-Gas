import ChaplyginBlowup.FiniteAcousticBesselSplits

/-! Differentiation of an actual square-integrable product by a bounded
coefficient. The identity follows by taking the same cutoff limit in all
three products. -/

noncomputable section

open MeasureTheory Filter TemperedDistribution ContinuousLinearMap LineDeriv
open scoped ContDiff ENNReal Topology SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 5800000 in
theorem lineDeriv_scalarCoefficientL2 {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (B : ℕ → ℝ) (hB : ∀ j ≤ 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ B j)
    (i : Fin 3) (u u' : SpatialL2) (hu : ∂_{axis i} (D u) = D u')
    (h₀ : MemLp a ⊤ (volume : Measure Space))
    (h₁ : MemLp (partialCoeff (axis i) a) ⊤ (volume : Measure Space)) :
    ∂_{axis i} (D (scalarCoefficientL2 h₀ u)) =
      D (scalarCoefficientL2 h₀ u' + scalarCoefficientL2 h₁ u) := by
  let A (k : ℕ) := besselCoefficientCutoff a k
  let hA (k : ℕ) := besselCoefficientCutoff_boundedSobolev ha k 1
  let P (k : ℕ) (I : List (Fin 3)) (hI : I.length ≤ 1) (w : SpatialL2) :=
    scalarCoefficientL2 (hA k I hI).2 w
  have hLim (I : List (Fin 3)) (hI : I.length ≤ 1) (w : SpatialL2)
      (hA₀ : MemLp (spatialCoefficientJet I a) ⊤ (volume : Measure Space)) :
      Tendsto (fun k => P k I hI w) atTop (𝓝 (scalarCoefficientL2 hA₀ w)) :=
    tendsto_besselCoefficientJetCutoff_apply ha I B (fun j hj => hB j (hj.trans hI)) w
  have hL := ((lineDerivOpCLM ℂ Dist (axis i)).continuous.tendsto _).comp
    (((D : SpatialL2 →L[ℂ] Dist).continuous.tendsto _).comp (hLim [] (by simp) u h₀))
  have hR := ((D : SpatialL2 →L[ℂ] Dist).continuous.tendsto _).comp ((hLim [] (by simp) u' h₀).add (hLim [i] (by simp) u h₁))
  have hEq (k : ℕ) : ∂_{axis i} (D (P k [] (by simp) u)) =
      D (P k [] (by simp) u'+P k [i] (by simp) u) := by
    have ha₀ : (A k).HasTemperateGrowth := (hA k [] (by simp)).1
    have ha₁ : (partialCoeff (axis i) (A k)).HasTemperateGrowth := (hA k [i] (by simp)).1
    have hDist (I : List (Fin 3)) (hI : I.length ≤ 1) (w : SpatialL2) :
        D (P k I hI w) = smulLeftCLM ℂ (spatialCoefficientJet I (A k)) (D w) :=
      scalarCoefficientL2_toDist (hA k I hI).1 (hA k I hI).2 w
    rw [map_add,hDist [] (by simp) u,hDist [] (by simp) u',hDist [i] (by simp) u]
    change ∂_{axis i} (smulLeftCLM ℂ (A k) (D u)) =
      smulLeftCLM ℂ (A k) (D u')+smulLeftCLM ℂ (partialCoeff (axis i) (A k)) (D u)
    rw [lineDeriv_smulDist (axis i) ha₀ ha₁ (D u),hu]
  apply tendsto_nhds_unique hL
  exact hR.congr' (Eventually.of_forall fun k => (hEq k).symm)

/-- If the physical slice has L² derivatives, its conservative transport
is the sum of the actual velocity products with those derivatives. -/
theorem besselConservativeAdvection_eq_of_derivatives {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (B : Fin 3 → ℕ → ℝ) (hB : ∀ j i, i ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ B j i)
    (h : BoundedBesselCoefficientWords v) (u : SpatialL2) (g : Fin 3 → SpatialL2)
    (hg : ∀ j, ∂_{axis j} (D u) = D (g j)) :
    besselConservativeAdvection h u = D (∑ j, scalarCoefficientL2 (h j [] (by simp)) (g j)) := by
  rw [besselConservativeAdvection,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let h₀ : MemLp (v j) ⊤ (volume : Measure Space) := h j [] (by simp)
  let h₁ : MemLp (partialCoeff (axis j) (v j)) ⊤ (volume : Measure Space) := h j [j] (by simp)
  change ∂_{axis j} (D (scalarCoefficientL2 h₀ u)) - D (scalarCoefficientL2 h₁ u) =
    D (scalarCoefficientL2 h₀ (g j))
  have hLine := lineDeriv_scalarCoefficientL2 (hv j) (B j) (hB j) j u (g j) (hg j) h₀ h₁
  rw [hLine,map_add,add_sub_cancel_right]

end ChaplyginBlowup.Sobolev
