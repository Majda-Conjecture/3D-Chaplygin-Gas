import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.SymmetricSlabWeakTimeGraph

/-! Use the actual continuous spatial derivatives to read the local weak
evolution as a Bochner time graph of the same trajectory. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 4000000 in
theorem exists_H1_of_weakEvolution_traceDerivatives {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K) (U : Trace T L²) (D : Fin 3 → Trace T L²)
    (hD : ∀ (t : Icc (0:ℝ) T) i, IsSpatialWeakDerivative (axis i) (U t) (D i t))
    (F : TimeL2 T L²) {x : L²} (hY : S.IsWeakEvolution ⊤ x F (traceToLp hT.le U)) :
    ∃ w : H1 (E := L²) T, trace hT w = U ∧
      ∀ᵐ t ∂timeMeasure T, (w : Graph T L²).snd t =
        (∑ i, S.principalOperator t i (traceToLp hT.le (D i) t)) +
        S.lower t (traceToLp hT.le U t) + F t := by
  let τ := timeMeasure T
  let y := traceToLp hT.le U
  let d (i : Fin 3) := traceToLp hT.le (D i)
  let u := traceExtension hT.le U
  let dExt (i : Fin 3) := traceExtension hT.le (D i)
  let G (t : ℝ) := (∑ i, S.principalOperator t i (dExt i t)) + S.lower t (u t)
  have hG : ContinuousOn G (Icc 0 T) :=
    (continuousOn_finsetSum _ fun i _ => (S.principalContinuous i).clm_apply
      ((D i).continuous.comp continuous_projIcc).continuousOn).add
      (S.lowerContinuous.clm_apply (U.continuous.comp continuous_projIcc).continuousOn)
  let A := continuousTimeL2 hG
  let R := A+F
  have hDec : ∀ᵐ t ∂τ, ∀ i, d i t = dExt i t := ae_all_iff.mpr fun i => traceToLp_ae hT.le (D i)
  have hWeak : ∀ᵐ t ∂τ, ∀ i, IsSpatialWeakDerivative (axis i) (y t) (d i t) := by
    filter_upwards [traceToLp_ae hT.le U,hDec] with t hU hDir
    intro i
    change y t = U (projIcc 0 T hT.le t) at hU
    change ∀ i, d i t = D i (projIcc 0 T hT.le t) at hDir
    rw [hU,hDir i]
    exact hD (projIcc 0 T hT.le t) i
  have hR : ∀ᵐ t ∂τ, R t = (∑ i, S.principalOperator t i (d i t))+S.lower t (y t)+F t := by
    filter_upwards [Lp.coeFn_add A F,continuousTimeL2_ae hG,traceToLp_ae hT.le U,hDec]
      with t hSum hA hu hd
    change R t = A t+F t at hSum
    change A t = G t at hA
    change y t = u t at hu
    simp only [hSum,hA,G,hu,hd]
  let w : H1 (E := L²) T := ⟨WithLp.toLp 2 (y,R),hY.mem_H1_of_spatialDerivatives hT d hWeak hR⟩
  have hTrace : trace hT w = U := (traceToLp_injective_of_pos hT) (trace_toLp hT w)
  exact ⟨w,hTrace,hR⟩

end ChaplyginBlowup.SymmetricSlabCoefficients
