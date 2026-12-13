import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.SymmetricSlabWeakExistence
import ChaplyginBlowup.SymmetricWeakUnprojected
import ChaplyginBlowup.TimeInnerParts

/-! A Bochner graph with the actual generator and time L² source gives
the original four-component weak Cauchy equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 1200000 in
/-- The same `H¹` path satisfies the original weak evolution with the
prescribed forcing. Integration by parts uses its closed initial trace. -/
theorem IsWeakEvolution.of_timeGraph_and_spatialDerivatives {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K) (U : Trace T L²) (F R : TimeL2 T L²)
    (D : Fin 3 → TimeL2 T L²)
    (hRGraph : WithLp.toLp 2 (traceToLp hT.le U,R) ∈ H1 (E := L²) T)
    (hD : ∀ᵐ t ∂timeMeasure T, ∀ i,
      IsSpatialWeakDerivative (axis i) (traceToLp hT.le U t) (D i t))
    (hR : ∀ᵐ t ∂timeMeasure T, R t = (∑ i, S.principalOperator t i (D i t)) +
      S.lower t (traceToLp hT.le U t) + F t) :
    S.IsWeakEvolution ⊤ (U (leftEndpoint hT.le)) F (traceToLp hT.le U) := by
  let μ := timeMeasure T
  let y := traceToLp hT.le U
  let w : H1 (E := L²) T := ⟨WithLp.toLp 2 (y,R),hRGraph⟩
  have hTrace : trace hT w = U := (traceToLp_injective_of_pos hT)
    (show traceToLp hT.le (trace hT w) = (w : Graph T L²).fst from trace_toLp hT w)
  refine ⟨(mem_timeSubspace_iff ⊤ y).mpr (Eventually.of_forall fun _ => Submodule.mem_top),?_⟩
  intro φ φ' dφ hφ hφ' hφT hφTop hφD hφDC
  have hφc : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  obtain ⟨ψ,hψ,hψ',hψTrace⟩ := exists_timeTestGraph hT hφc hφ' hφ
  have hψR : trace hT ψ (rightEndpoint hT.le) = 0 := (hψTrace (rightEndpoint hT.le)).trans hφT
  have hψL : trace hT ψ (leftEndpoint hT.le) = φ 0 := hψTrace (leftEndpoint hT.le)
  have hParts : ⟪R,continuousTimeL2 hφc⟫ + ⟪y,continuousTimeL2 hφ'⟫ =
      -⟪U (leftEndpoint hT.le),φ 0⟫ := by
    have h := H1_inner_time_parts hT w ψ
    change ⟪R,(ψ : Graph T L²).fst⟫ + ⟪y,(ψ : Graph T L²).snd⟫ = _ at h
    simpa only [hψ,hψ',hTrace,hψR,hψL,inner_zero_right,zero_sub] using h
  have hTop (z : Space) (r : L²) :
      (⊤ : Submodule ℝ L²).starProjection (translateSpatialL2 z r) =
        translateSpatialL2 z ((⊤ : Submodule ℝ L²).starProjection r) := by
    simp only [Submodule.starProjection_top,id_apply]
  let B (t : ℝ) := (∑ i, (S.principalBound i * ‖dφ t i‖ +
    S.derivativeBound i*‖axis i‖*‖φ t‖))+S.lowerBound*‖φ t‖
  have hBc : ContinuousOn B (Icc 0 T) := (continuousOn_finsetSum _ fun i _ =>
    ((hφDC i).norm.const_mul (S.principalBound i)).add
      (hφc.norm.const_mul (S.derivativeBound i*‖axis i‖))).add (hφc.norm.const_mul S.lowerBound)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  obtain ⟨a,ha,_⟩ := exists_continuousTimeL2_limit_of_bounded
    (fun n => continuousOn_adjoint_path (S.regularised_continuousOn ⊤ n) hφc) (C := M)
    (fun n t ht => (S.regularisedAdjoint_norm_le ⊤ hTop n ht (hφTop t ht) (dφ t) (hφD t ht)).trans
      ((le_abs_self (B t)).trans (hM t ht)))
    (fun t ht => S.tendsto_regularisedAdjoint ⊤ hTop ht (hφTop t ht) (dφ t) (hφD t ht))
  refine ⟨a,ha,?_⟩
  let φL := continuousTimeL2 hφc
  have hTime : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht =>
      Ioc_subset_Icc_self ht
  have hGen : ⟪y,a⟫ + ⟪F,φL⟫ = ⟪R,φL⟫ := by
    simp only [L2.inner_def]
    rw [← integral_add (L2.integrable_inner y a) (L2.integrable_inner F φL)]
    apply integral_congr_ae
    filter_upwards [hTime,hD,hR,ha,continuousTimeL2_ae hφc] with t ht hd hr ha' hφl
    change a t = S.onSobolevTest ⊤ t (φ t) (dφ t) at ha'
    change φL t = φ t at hφl
    have hm : ⟪y t, S.onSobolevTest ⊤ t (φ t) (dφ t)⟫ =
        ⟪(∑ i, S.principalOperator t i (D i t)) + S.lower t (y t), φ t⟫ :=
      S.inner_generator_eq ⊤ ht (by simp) (fun i => D i t) (dφ t) hd (hφD t ht)
    calc
      _ = ⟪y t,S.onSobolevTest ⊤ t (φ t) (dφ t)⟫ + ⟪F t,φ t⟫ :=
        congrArg₂ (· + ·) (congrArg (fun x : L² => ⟪y t,x⟫) ha')
          (congrArg (fun x : L² => ⟪F t,x⟫) hφl)
      _ = ⟪R t,φ t⟫ := by rw [hm,← inner_add_left,← hr]
      _ = _ := congrArg (fun x : L² => ⟪R t,x⟫) hφl.symm
  change ⟪y,continuousTimeL2 hφ'⟫ + ⟪y,a⟫ +
    ⟪F,φL⟫ + ⟪U (leftEndpoint hT.le),φ 0⟫ = 0
  rw [add_assoc ⟪y,continuousTimeL2 hφ'⟫,add_comm ⟪y,continuousTimeL2 hφ'⟫,
    hGen,hParts,neg_add_cancel]

end ChaplyginBlowup.SymmetricSlabCoefficients
