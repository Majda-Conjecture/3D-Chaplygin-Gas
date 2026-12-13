import ChaplyginBlowup.AcousticBesselRemainderL2
import ChaplyginBlowup.BesselWeakGain

/-! Test the actual material split against the same compact spatial
test used in the weak Jacobi problem. The ordinary integrations are
against L² fields and bounded coefficient products. -/

noncomputable section

open MeasureTheory TemperedDistribution ContinuousLinearMap LineDeriv
open scoped SchwartzMap LineDeriv ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

theorem advectionDist_l2_test (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 1 (v j))
    (u : SpatialL2) (φ : 𝓢(Space,ℂ)) :
    advectionDist v (D u) φ =
      -(∑ j : Fin 3, ((∫ x, (∂_{axis j} φ) x •
        (scalarCoefficientL2 (hv j [] (by decide)).2 u) x ∂(volume : Measure Space)) +
        ∫ x, φ x • (scalarCoefficientL2 (hv j [j] (by simp)).2 u) x ∂(volume : Measure Space))) := by
  unfold boundedSobolevCoefficient at hv
  have h (j : Fin 3) :
      smulLeftCLM ℂ (v j) (∂_{axis j} (D u)) =
        ∂_{axis j} (D (scalarCoefficientL2 (hv j [] (by decide)).2 u)) -
          D (scalarCoefficientL2 (hv j [j] (by simp)).2 u) := by
    have ha : (v j).HasTemperateGrowth := (hv j [] (by decide)).1
    have hb : (partialCoeff (axis j) (v j)).HasTemperateGrowth := (hv j [j] (by simp)).1
    have hA : D (scalarCoefficientL2 (hv j [] (by decide)).2 u) = smulLeftCLM ℂ (v j) (D u) :=
      scalarCoefficientL2_toDist ha (hv j [] (by decide)).2 u
    have hB : D (scalarCoefficientL2 (hv j [j] (by simp)).2 u) =
        smulLeftCLM ℂ (partialCoeff (axis j) (v j)) (D u) :=
      scalarCoefficientL2_toDist hb (hv j [j] (by simp)).2 u
    rw [hA,hB,lineDeriv_smulDist _ ha hb]
    abel
  rw [advectionDist_apply,sum_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j]
  simp only [sub_apply,lineDerivOp_apply_apply,map_neg,Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_apply]
  abel

/-- A slice identity in tempered distributions has the precise weak
material pairing needed for the physical time integration by parts. -/
theorem materialDist_l2_test (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 1 (v j))
    (u du d : SpatialL2) (hd : D d = D du + advectionDist v (D u))
    (φ : 𝓢(Space,ℂ)) :
    (∫ x, φ x • d x ∂(volume : Measure Space)) +
      (∑ j : Fin 3, ((∫ x, (∂_{axis j} φ) x •
        (scalarCoefficientL2 (hv j [] (by decide)).2 u) x ∂(volume : Measure Space)) +
        ∫ x, φ x • (scalarCoefficientL2 (hv j [j] (by simp)).2 u) x ∂(volume : Measure Space))) =
      ∫ x, φ x • du x ∂(volume : Measure Space) := by
  have he := congrArg (fun U : Dist => U φ) hd
  change D d φ = (D du + advectionDist v (D u)) φ at he
  rw [add_apply,advectionDist_l2_test v hv u φ] at he
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply] at he
  rw [he]
  abel

theorem materialDist_l2_innerTest (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 1 (v j))
    (u du d : SpatialL2) (hd : D d = D du + advectionDist v (D u))
    (φ : 𝓢(Space,ℂ)) :
    ⟪d,φ.toLp 2 volume⟫ +
      (∑ j : Fin 3,
        (⟪scalarCoefficientL2 (hv j [] (by decide)).2 u,(∂_{axis j} φ).toLp 2 volume⟫ +
          ⟪scalarCoefficientL2 (hv j [j] (by simp)).2 u,φ.toLp 2 volume⟫)) =
      ⟪du,φ.toLp 2 volume⟫ := by
  have h := congrArg Complex.reCLM (materialDist_l2_test v hv u du d hd (conjugateSchwartz φ))
  simp only [map_add,map_sum,conjugateSchwartz_lineDeriv,← Lp.toTemperedDistribution_apply,
    schwartz_real_pairing,conjugateSchwartz_conjugate] at h
  exact h

end ChaplyginBlowup.Sobolev
