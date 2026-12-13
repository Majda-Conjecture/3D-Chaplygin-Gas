import ChaplyginBlowup.AcousticBesselRegularExpansion
import ChaplyginBlowup.AcousticBesselHessian
import ChaplyginBlowup.AcousticBesselDivergenceTime
import ChaplyginBlowup.AcousticBesselMaterialFeedback

/-! The regular acoustic feedback source uses actual bounded Fourier
operators on its slice representatives. Its distributional value is
exactly the remainder in the Jacobi material derivative formula. -/

noncomputable section

open MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap ENNReal LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

def scalarCoefficientL2 {a : Space → ℂ} (ha : MemLp a ⊤ (volume : Measure Space))
    (u : SpatialL2) : SpatialL2 :=
  (ha.toLp a) • u

theorem scalarCoefficientL2_toDist {a : Space → ℂ}
    (hA : a.HasTemperateGrowth) (ha : MemLp a ⊤ (volume : Measure Space)) (u : SpatialL2) :
    D (scalarCoefficientL2 ha u) = smulLeftCLM ℂ a (D u) :=
  Lp.toTemperedDistribution_smul_eq hA ha u

theorem scalarCoefficientL2_ae {a : Space → ℂ} (ha : MemLp a ⊤ (volume : Measure Space))
    (u : SpatialL2) :
    (scalarCoefficientL2 ha u : Space → ℂ) =ᵐ[volume] fun x => a x*u x := by
  filter_upwards [Lp.coeFn_lpSMul (r := (2:ℝ≥0∞)) (ha.toLp a) u,ha.coeFn_toLp] with x h ha'
  change (scalarCoefficientL2 ha u) x = a x*u x
  rw [show (scalarCoefficientL2 ha u) x = (ha.toLp a x) • u x from h, ha',smul_eq_mul]

set_option maxHeartbeats 4600000 in
theorem finiteCoefficientL2_toDist_of_ae {ι : Type*} [Fintype ι]
    (a : ι → Space → ℂ) (u : ι → SpatialL2) (w : SpatialL2)
    (ha : ∀ i, (a i).HasTemperateGrowth)
    (ha' : ∀ i, MemLp (a i) ⊤ (volume : Measure Space))
    (hw : ∀ᵐ x ∂(volume : Measure Space), w x = ∑ i, a i x*u i x) :
    D w = ∑ i, smulLeftCLM ℂ (a i) (D (u i)) := by
  let f (i : ι) := scalarCoefficientL2 (ha' i) (u i)
  have he : w = ∑ i, f i := by
    apply Lp.ext
    filter_upwards [hw,Lp.coeFn_fun_finsetSum Finset.univ f,
      ae_all_iff.mpr (fun i => scalarCoefficientL2_ae (ha' i) (u i))] with x hw hs hf
    rw [hw,hs]
    exact Finset.sum_congr rfl (fun i _ => (hf i).symm)
  rw [he,map_sum]
  exact Finset.sum_congr rfl (fun i _ => scalarCoefficientL2_toDist (ha i) (ha' i) (u i))

def besselAdvectionProductL2 (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    (I : List (Fin 3)) (hI : I.length ≤ 3) (G : Fin 3 → SpatialL2) : SpatialL2 :=
  ∑ j, scalarCoefficientL2 (hv j I hI).2 (G j)

private theorem besselAdvectionProductL2_toDist
    (v : Fin 3 → Space → ℂ) (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    (I : List (Fin 3)) (hI : I.length ≤ 3) (G : Fin 3 → SpatialL2) (w : Dist)
    (hG : ∀ j, D (G j) = ∂_{axis j} w) :
    D (besselAdvectionProductL2 v hv I hI G) =
      advectionDist (fun j => spatialCoefficientJet I (v j)) w := by
  rw [besselAdvectionProductL2, map_sum, advectionDist_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scalarCoefficientL2_toDist (hv j I hI).1, hG j]

private theorem besselL2_toDist (f : SpatialL2) :
    D (besselL2 f) = physicalBesselDist (D f) :=
  (physicalBesselDist_of_L2 f).symm

private theorem besselGradientL2_toDist (i : Fin 3) (f : SpatialL2) :
    D (besselGradientL2 i f) = ∂_{axis i} (physicalBesselDist (D f)) :=
  (physicalBesselGradientDist_of_L2 i f).symm

private theorem besselHessianL2_toDist (i j : Fin 3) (f : SpatialL2) :
    D (besselHessianL2 i j f) = ∂_{axis i} (∂_{axis j} (physicalBesselDist (D f))) := by
  exact (physicalBesselHessianDist_of_L2 i j f).symm.trans
    (congrArg (fun g : Dist => ∂_{axis i} g) (physicalBesselDist_lineDeriv_comm (axis j) (D f)))

def gradientBesselRemainderL2 (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    (z r : SpatialL2) (q : Fin 3 → SpatialL2) (d : Fin 3) : SpatialL2 :=
  let A := besselAdvectionProductL2 v hv
  let G := fun j => besselGradientL2 j z
  besselL2 (q d) - A [d] (by simp) G +
    besselGradientL2 d (r - ∑ i : Fin 3,
      ((2:ℂ) • A [i] (by simp) (fun j => besselHessianL2 j i z) +
        A [i,i] (by simp) G))

theorem gradientBesselRemainderL2_toDist (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    (z r : SpatialL2) (q : Fin 3 → SpatialL2) (d : Fin 3) :
    D (gradientBesselRemainderL2 v hv z r q d) =
      gradientBesselRemainder v (D z) (fun k => D (q k)) (D r) d := by
  have hP (I : List (Fin 3)) (hI : I.length ≤ 3) :
      D (besselAdvectionProductL2 v hv I hI (fun j => besselGradientL2 j z)) =
        advectionDist (fun j => spatialCoefficientJet I (v j)) (physicalBesselDist (D z)) :=
    besselAdvectionProductL2_toDist v hv I hI _ _ fun j => besselGradientL2_toDist j z
  have hQ (I : List (Fin 3)) (hI : I.length ≤ 3) (i : Fin 3) :
      D (besselAdvectionProductL2 v hv I hI (fun j => besselHessianL2 j i z)) =
        advectionDist (fun j => spatialCoefficientJet I (v j))
          (∂_{axis i} (physicalBesselDist (D z))) :=
    besselAdvectionProductL2_toDist v hv I hI _ _ fun j => besselHessianL2_toDist j i z
  rw [gradientBesselRemainder_expanded (v := v) (fun j => (hv j [] (by simp)).1)
    (fun i j => (hv j [i] (by simp)).1) (fun i j => (hv j [i,i] (by simp)).1)
    (D z) (D r) (fun k => D (q k)) d]
  simp only [gradientBesselRemainderL2, map_add, map_sub, map_smul, map_sum,
    besselL2_toDist, besselGradientL2_toDist, hP, hQ, spatialCoefficientJet]
  simp only [sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg, lineDerivOp_sum, Finset.sum_add_distrib]

def divergenceBesselRemainderL2 (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    (y : SpatialL2) (q H : Fin 3 → SpatialL2) : SpatialL2 :=
  let A := besselAdvectionProductL2 v hv
  let Q₁ k j := besselGradientL2 j (q k)
  let Q₂ i k j := besselHessianL2 j i (q k)
  besselL2 y - (∑ i : Fin 3, ∑ k : Fin 3,
    ((2:ℂ) • (besselGradientL2 k (A [i] (by simp) (Q₂ i k)) -
      besselL2 (A [i,k] (by simp) (Q₂ i k))) +
      (besselGradientL2 k (A [i,i] (by simp) (Q₁ k)) -
        besselL2 (A [i,i,k] (by simp) (Q₁ k))))) -
    (∑ i : Fin 3, ∑ j : Fin 3,
      (besselGradientL2 j (((hv j [i] (by simp)).2.toLp (partialCoeff (axis i) (v j))) • q i) -
        besselL2 (((hv j [i,j] (by simp)).2.toLp
          (partialCoeff (axis j) (partialCoeff (axis i) (v j)))) • q i))) +
    ∑ i : Fin 3, besselGradientL2 i (H i)

set_option maxHeartbeats 3500000 in
theorem divergenceBesselRemainderL2_toDist (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    (y : SpatialL2) (q H : Fin 3 → SpatialL2) :
    D (divergenceBesselRemainderL2 v hv y q H) =
      divergenceBesselRemainder v (D y) (fun k => D (q k)) (fun k => D (H k)) := by
  have hP (I : List (Fin 3)) (hI : I.length ≤ 3) (k : Fin 3) :
      D (besselAdvectionProductL2 v hv I hI (fun j => besselGradientL2 j (q k))) =
        advectionDist (fun j => spatialCoefficientJet I (v j)) (physicalBesselDist (D (q k))) :=
    besselAdvectionProductL2_toDist v hv I hI _ _ fun j => besselGradientL2_toDist j (q k)
  have hQ (I : List (Fin 3)) (hI : I.length ≤ 3) (i k : Fin 3) :
      D (besselAdvectionProductL2 v hv I hI (fun j => besselHessianL2 j i (q k))) =
        advectionDist (fun j => spatialCoefficientJet I (v j))
          (∂_{axis i} (physicalBesselDist (D (q k)))) :=
    besselAdvectionProductL2_toDist v hv I hI _ _ fun j => besselHessianL2_toDist j i (q k)
  have h₁ (i j : Fin 3) : (partialCoeff (axis i) (v j)).HasTemperateGrowth :=
    (hv j [i] (by simp)).1
  have h₂ (k i j : Fin 3) : (partialCoeff (axis k) (partialCoeff (axis i) (v j))).HasTemperateGrowth :=
    (hv j [i,k] (by simp)).1
  have h₃ (k i j : Fin 3) :
      (partialCoeff (axis k) (partialCoeff (axis i) (partialCoeff (axis i) (v j)))).HasTemperateGrowth :=
    (hv j [i,i,k] (by simp)).1
  have hM₁ (i j : Fin 3) :
      D (((hv j [i] (by simp)).2.toLp (partialCoeff (axis i) (v j))) • q i) =
        smulLeftCLM ℂ (partialCoeff (axis i) (v j)) (D (q i)) :=
    Lp.toTemperedDistribution_smul_eq (h₁ i j) (hv j [i] (by simp)).2 (q i)
  have hM₂ (i j : Fin 3) :
      D (((hv j [i,j] (by simp)).2.toLp (partialCoeff (axis j) (partialCoeff (axis i) (v j)))) • q i) =
        smulLeftCLM ℂ (partialCoeff (axis j) (partialCoeff (axis i) (v j))) (D (q i)) :=
    Lp.toTemperedDistribution_smul_eq (h₂ j i j) (hv j [i,j] (by simp)).2 (q i)
  rw [divergenceBesselRemainder]
  rw [bessel_advection_divergence_commutator_expanded (v := v) (fun j => (hv j [] (by simp)).1)
    h₁ (fun i j => h₂ i i j) h₂ h₃, bessel_advection_velocityDerivative_expanded (v := v) h₁ h₂]
  simp only [divergenceBesselRemainderL2, map_add, map_sub, map_smul, map_sum, hP, hQ,
    besselL2_toDist, besselGradientL2_toDist, hM₁, hM₂, spatialCoefficientJet,
    physicalBesselDist_lineDeriv_comm]
  abel

/-- The ordinary member of the two-source decomposition is represented
by the sum of the concrete L² fields, using the acoustic variables and
their original mass and momentum remainders on this slice. -/
def weightedJacobiRegularSourceL2 (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    {C DC : Fin 3 → Fin 3 → Space → ℂ} {g Dg : Fin 3 → Space → ℂ}
    (hC : ∀ i j, boundedSobolevCoefficient 0 (C i j))
    (hDC : ∀ i j, boundedSobolevCoefficient 0 (DC i j))
    (hg : ∀ i, boundedSobolevCoefficient 0 (g i))
    (hDg : ∀ i, boundedSobolevCoefficient 0 (Dg i))
    (z r y : SpatialL2) (q F H : Fin 3 → SpatialL2) (i : Fin 3) : SpatialL2 :=
  F i - (∑ j, (scalarCoefficientL2 (hDC i j [] (by decide)).2 (besselGradientL2 j z) +
    scalarCoefficientL2 (hC i j [] (by decide)).2 (gradientBesselRemainderL2 v hv z r q j))) -
    (scalarCoefficientL2 (hDg i [] (by decide)).2 (besselDivergenceL2 q) +
      scalarCoefficientL2 (hg i [] (by decide)).2 (divergenceBesselRemainderL2 v hv y q H))

theorem weightedJacobiRegularSourceL2_toDist (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j))
    {C DC : Fin 3 → Fin 3 → Space → ℂ} {g Dg : Fin 3 → Space → ℂ}
    (hC : ∀ i j, boundedSobolevCoefficient 0 (C i j))
    (hDC : ∀ i j, boundedSobolevCoefficient 0 (DC i j))
    (hg : ∀ i, boundedSobolevCoefficient 0 (g i))
    (hDg : ∀ i, boundedSobolevCoefficient 0 (Dg i))
    (z r y : SpatialL2) (q F H : Fin 3 → SpatialL2) (i : Fin 3) :
    D (weightedJacobiRegularSourceL2 v hv hC hDC hg hDg z r y q F H i) =
      weightedJacobiRegularSource v C DC g Dg (D z) (D r) (D y)
        (fun j => D (q j)) (fun j => D (F j)) (fun j => D (H j)) i := by
  have hDiv : D (besselDivergenceL2 q) =
      physicalBesselDist (∑ j, ∂_{axis j} (D (q j))) := besselDivergenceL2_as_distribution q
  simp only [weightedJacobiRegularSourceL2, weightedJacobiRegularSource, map_sub, map_add, map_sum,
    fun j => scalarCoefficientL2_toDist (hC i j [] (by decide)).1,
    fun j => scalarCoefficientL2_toDist (hDC i j [] (by decide)).1,
    scalarCoefficientL2_toDist (hg i [] (by decide)).1,
    scalarCoefficientL2_toDist (hDg i [] (by decide)).1,
    besselGradientL2_toDist, hDiv,
    gradientBesselRemainderL2_toDist, divergenceBesselRemainderL2_toDist] <;> rfl

end ChaplyginBlowup.Sobolev
