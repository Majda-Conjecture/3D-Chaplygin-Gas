import ChaplyginBlowup.SeedBaseCauchyData
import ChaplyginBlowup.SeedBaseFourierSobolev
import ChaplyginBlowup.CompactSmoothL2Jets
import ChaplyginBlowup.SoundCauchySobolevEnergy
import ChaplyginBlowup.HarmonicScaling

/-! The weak jets of the actual prepared datum have the exact integer
Sobolev energy of the manuscript, with the Mach scaling squared. -/

noncomputable section

open Set Filter MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

private def seedBaseCauchyTest (μ X : ℝ) : SpatialTest AcousticFibre :=
  ⟨seedBaseCauchyPerturbation μ X,seedBaseCauchyPerturbation_contDiff μ X,
    seedBaseCauchyPerturbation_compactSupport μ X,fun _ _ => trivial⟩

def seedBaseCauchyJet (μ X : ℝ) (l : List Space) : HilbertSpatialL2 AcousticFibre :=
  spatialTestL2 (spatialTestJet (seedBaseCauchyTest μ X) l)

theorem seedBaseCauchyJet_weakDerivative (μ X : ℝ) (l : List Space) (e : Space) :
    IsSpatialWeakDerivative e (seedBaseCauchyJet μ X l) (seedBaseCauchyJet μ X (e::l)) :=
  spatialTestJet_hasWeakDerivative (seedBaseCauchyTest μ X) l e

theorem seedBaseCauchyJet_ae (μ X : ℝ) (l : List Space) :
    (seedBaseCauchyJet μ X l : Space → AcousticFibre) =ᵐ[volume]
      orderedDerivative l (seedBaseCauchyPerturbation μ X) :=
  (spatialTestL2_ae (spatialTestJet (seedBaseCauchyTest μ X) l)).trans
    (EventuallyEq.of_eq (spatialTestJet_coe (seedBaseCauchyTest μ X) l))

theorem seedBaseCauchyJet_nil (μ X : ℝ) : seedBaseCauchyJet μ X [] = seedBaseCauchyL2 μ X :=
  Lp.ext ((seedBaseCauchyJet_ae μ X []).trans (seedBaseCauchyL2_ae μ X).symm)

theorem seedBaseCauchyPerturbation_ordered (μ X : ℝ) (l : List Space) (x : Space) :
    orderedDerivative l (seedBaseCauchyPerturbation μ X) x =
      energyPairMap (0,μ • orderedDerivative l (seedBaseField X) x) := by
  let A := energyPairMap.comp ((inr ℝ ℝ Space).comp (μ • ContinuousLinearMap.id ℝ Space))
  exact orderedDerivative_map isOpen_univ l A (seedBaseField_contDiff X).contDiffOn (mem_univ x)

set_option maxHeartbeats 7500000 in
theorem seedBaseCauchyJet_norm_sq (μ X : ℝ) (hX : 2 ≤ X) {k : ℕ} (w : Fin k → Fin 3) :
    ‖seedBaseCauchyJet μ X ((List.ofFn w).map axis)‖^2 =
      μ^2*∑ i : Fin 3, (lpNorm (fun x => (iteratedFDeriv ℝ k (fun y => seedBaseField X y i) x)
        (fun j => axis (w j))) 2 (volume : Measure Space))^2 := by
  let l := (List.ofFn w).map axis
  let f (i : Fin 3) (x : Space) := (iteratedFDeriv ℝ k (fun y => seedBaseField X y i) x)
    (fun j => axis (w j))
  obtain ⟨_,_,_,_,hLp⟩ := exists_seedBaseField_spatialDerivativeL2_uniform
  have hMem (i : Fin 3) : MemLp (f i) 2 (volume : Measure Space) := (hLp X hX i k w).1
  have hF (i : Fin 3) (x : Space) : f i x = orderedDerivative l (seedBaseField X) x i := by
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := orderedDerivative_map isOpen_univ l P (seedBaseField_contDiff X).contDiffOn (mem_univ x)
    change orderedDerivative l (fun y => seedBaseField X y i) x = _ at h
    rw [show f i x = orderedDerivative l (fun y => seedBaseField X y i) x by
      exact iteratedFDeriv_apply_coordinateWord _ _ (P.contDiff.comp (seedBaseField_contDiff X)) x]
    exact h
  have hPoint (x : Space) : ‖orderedDerivative l (seedBaseCauchyPerturbation μ X) x‖^2 =
      μ^2*∑ i : Fin 3, ‖f i x‖^2 := by
    rw [seedBaseCauchyPerturbation_ordered,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:ℝ)‖^2+‖μ • orderedDerivative l (seedBaseField X) x‖^2 = _
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs]
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    exact sum_congr rfl fun i _ => by rw [hF i x]
  have hInt (i : Fin 3) : Integrable (fun x => ‖f i x‖^2) (volume : Measure Space) :=
    (hMem i).integrable_norm_pow (by decide : 2 ≠ 0)
  change ‖spatialTestL2 (spatialTestJet (seedBaseCauchyTest μ X) l)‖^2 = _
  rw [spatialTestJet_norm_sq]
  change (∫ x, ‖orderedDerivative l (seedBaseCauchyPerturbation μ X) x‖^2) =
    μ^2*∑ i : Fin 3,(lpNorm (f i) 2 (volume : Measure Space))^2
  simp_rw [hPoint,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  congr 1
  exact sum_congr rfl fun i _ => (LocalHarmonic.lpNorm_sq_eq_integral_norm_sq (f i) (hMem i)).symm

theorem soundCauchySobolevEnergy_seedBase (μ X : ℝ) (hX : 2 ≤ X) (m : ℕ) :
    soundCauchySobolevEnergy m (seedBaseCauchyJet μ X) =
      μ^2*(seedBaseArraySobolevSize X m 0)^2 := by
  let F (k : ℕ) := ∑ w : Fin k → Fin 3, ∑ i : Fin 3,
    (lpNorm (fun x => (iteratedFDeriv ℝ k (fun y => seedBaseField X y i) x)
      (fun j => axis (w j))) 2 (volume : Measure Space))^2
  change _ = μ^2*(Real.sqrt (∑ k ∈ range (m+1),(m.choose k:ℝ)*F (0+k)))^2
  have hNon : 0 ≤ ∑ k ∈ range (m+1),(m.choose k:ℝ)*F (0+k) := by
    dsimp only [F]
    positivity
  rw [Real.sq_sqrt hNon,mul_sum]
  unfold soundCauchySobolevEnergy
  apply sum_congr rfl
  intro k _
  have hF : F (0+k) = F k := congrArg F (Nat.zero_add k)
  rw [hF]
  simp_rw [seedBaseCauchyJet_norm_sq μ X hX,← mul_sum]
  change (m.choose k:ℝ)*(μ^2*F k) = _
  ring

theorem exists_seedBaseCauchySobolevEnergy_uniform (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ X : ℝ, 2 ≤ X →
      soundCauchySobolevEnergy m (seedBaseCauchyJet μ X) ≤ (μ*A)^2 := by
  obtain ⟨A,R,hA,_,hNorm⟩ := exists_seedBaseArraySobolevSize_gevrey m
  refine ⟨A+1,by positivity,fun μ X hX => ?_⟩
  have h : seedBaseArraySobolevSize X m 0 ≤ A := by simpa using hNorm X hX 0
  rw [soundCauchySobolevEnergy_seedBase μ X hX,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans (le_add_of_nonneg_right zero_le_one)) 2) (sq_nonneg _)

end ChaplyginBlowup.Seed
