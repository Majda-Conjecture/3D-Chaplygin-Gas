import ChaplyginBlowup.SpatialCoefficientTimeContinuity
import ChaplyginBlowup.SoundCauchyFluxRepresentation
import ChaplyginBlowup.TimeDerivativeSpatialPairing

/-! Represent the closed-slab differentiated physical equation in the
same spatial Hilbert space as the exact Friedrichs limit. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

private theorem soundPrincipalField_memLp (e : Space) (R : AcousticFibre) (U : Cᵇ) :
    MemLp (fun x => soundPrincipal e (R+U x)) ∞ (volume : Measure Space) := by
  apply memLp_top_of_bound
    ((soundPrincipal e).continuous.comp (U.continuous.const_add R)).aestronglyMeasurable
    (‖soundPrincipal e‖*(‖R‖+‖U‖))
  exact Eventually.of_forall fun x => ((soundPrincipal e).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (U.norm_coe_le_norm x)))
      (norm_nonneg _))

private def soundPhysicalMultiplier (e : Space) (R : AcousticFibre) (U : Cᵇ) : L² →L[ℝ] L² :=
  spatialCoefficientL2 (soundPrincipalField_memLp e R U)

private theorem soundPhysicalMultiplier_continuous (e : Space) (R : AcousticFibre) :
    Continuous (soundPhysicalMultiplier e R) := by
  let K : ℝ≥0 := ⟨‖soundPrincipal e‖,norm_nonneg (soundPrincipal e)⟩
  apply (show LipschitzWith K (soundPhysicalMultiplier e R) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [dist_eq_norm,dist_eq_norm]
  unfold soundPhysicalMultiplier
  rw [← spatialCoefficientL2_sub]
  change _ ≤ ‖soundPrincipal e‖ * ‖U - V‖
  apply spatialCoefficientL2_norm_le _ (mul_nonneg (soundPrincipal e).opNorm_nonneg (norm_nonneg (U-V)))
  apply Eventually.of_forall
  intro x
  simp only [Pi.sub_apply,← map_sub,add_sub_add_left_eq_sub]
  exact ((soundPrincipal e).le_opNorm (U x-V x)).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [BoundedContinuousFunction.sub_apply] using (U-V).norm_coe_le_norm x)
      (norm_nonneg _))

private def soundPhysicalL2Product (Z : List (Fin 3) → Cᵇ) (V : List (Fin 3) → L²)
    (i : Fin 3) (a b : List (Fin 3)) : L² :=
  soundPhysicalMultiplier (axis i) (if a = [] then soundRest else 0) (Z a) (V (b++[i]))

/-- The physical equation evaluated in the genuine Hilbert space. -/
def soundPhysicalRHS_L2 (l : List (Fin 3)) (Z : List (Fin 3) → Cᵇ) (V : List (Fin 3) → L²) : L² :=
  ∑ i : Fin 3, (soundPhysicalL2Product Z V i [] l+
    ((commutatorPartitions l).map fun p => soundPhysicalL2Product Z V i p.1 p.2).sum)

set_option maxHeartbeats 5000000 in
theorem soundPhysicalRHS_L2_ae (l : List (Fin 3))
    (Z : List (Fin 3) → Cᵇ) (V : List (Fin 3) → L²)
    (hV : ∀ l, (V l : Space → AcousticFibre) =ᵐ[volume] Z l) :
    (soundPhysicalRHS_L2 l Z V : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPhysicalRHS l (fun j => Z j x) := by
  let Q := soundPhysicalL2Product Z V
  have hQ (i : Fin 3) (a b : List (Fin 3)) :
      (Q i a b : Space → AcousticFibre) =ᵐ[volume] fun x => soundJetProduct i a b (fun j => Z j x) := by
    let A := if a = [] then soundRest else 0
    filter_upwards [spatialCoefficientL2_ae (soundPrincipalField_memLp (axis i) A (Z a)) (V (b++[i])),
      hV (b++[i])] with x hx hv
    change Q i a b x = _
    change Q i a b x = _ at hx
    rw [hx,hv] <;> rfl
  let P (i : Fin 3) := Q i [] l+((commutatorPartitions l).map fun p => Q i p.1 p.2).sum
  have hP (i : Fin 3) : (P i : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPhysicalDirection i l (fun j => Z j x) :=
    (Lp.coeFn_add _ _).trans ((hQ i [] l).add (soundL2_coeFn_listSum (commutatorPartitions l)
      (fun p => Q i p.1 p.2) (fun p x => soundJetProduct i p.1 p.2 (fun j => Z j x))
      (fun p _ => hQ i p.1 p.2)))
  change ((∑ i : Fin 3, P i) : L²) =ᵐ[volume] _
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  filter_upwards [ae_all_iff.2 hP] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

private theorem continuous_soundPhysicalRHS_L2 {X : Type*} [TopologicalSpace X]
    (l : List (Fin 3)) (Z : List (Fin 3) → X → Cᵇ) (V : List (Fin 3) → X → L²)
    (hZ : ∀ l, Continuous (Z l)) (hV : ∀ l, Continuous (V l)) :
    Continuous (fun t => soundPhysicalRHS_L2 l (fun j => Z j t) (fun j => V j t)) := by
  let Q (i : Fin 3) (a b : List (Fin 3)) (t : X) :=
    soundPhysicalL2Product (fun j => Z j t) (fun j => V j t) i a b
  have hQ (i : Fin 3) (a b : List (Fin 3)) : Continuous (Q i a b) :=
    ((soundPhysicalMultiplier_continuous (axis i) _).comp (hZ a)).clm_apply (hV (b++[i]))
  have hList (i : Fin 3) (L : List (List (Fin 3) × List (Fin 3))) :
      Continuous (fun t => (L.map fun p => Q i p.1 p.2 t).sum) := by
    induction L with
    | nil => simpa only [List.map_nil,List.sum_nil] using continuous_const
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hQ i p.1 p.2).add ih
  exact continuous_finsetSum _ (fun i _ => (hQ i [] l).add (hList i (commutatorPartitions l)))

set_option maxHeartbeats 1800000 in
theorem tendsto_soundPhysicalRHS_L2 {A : Type*} {L : Filter A}
    (l : List (Fin 3)) (Z : A → List (Fin 3) → Cᵇ) (V : A → List (Fin 3) → L²)
    (z : List (Fin 3) → Cᵇ) (v : List (Fin 3) → L²)
    (hZ : ∀ j, Tendsto (fun n => Z n j) L (𝓝 (z j)))
    (hV : ∀ j, Tendsto (fun n => V n j) L (𝓝 (v j))) :
    Tendsto (fun n => soundPhysicalRHS_L2 l (Z n) (V n)) L (𝓝 (soundPhysicalRHS_L2 l z v)) := by
  have hTerm (i : Fin 3) (a b : List (Fin 3)) :
      Tendsto (fun n => soundPhysicalL2Product (Z n) (V n) i a b) L
        (𝓝 (soundPhysicalL2Product z v i a b)) := by
    let M := soundPhysicalMultiplier (axis i) (if a = [] then soundRest else 0)
    have hM : Continuous M := soundPhysicalMultiplier_continuous _ _
    have hA : Tendsto (fun n => M (Z n a)) L (𝓝 (M (z a))) :=
      (hM.tendsto (z a)).comp (hZ a)
    let Pair := (L² →L[ℝ] L²) × L²
    have hEval : Continuous (fun p : Pair => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hPair : Tendsto (fun n => ((M (Z n a),V n (b++[i])) : Pair)) L
        (𝓝 ((M (z a),v (b++[i])) : Pair)) := hA.prodMk_nhds (hV (b++[i]))
    exact (hEval.tendsto ((M (z a),v (b++[i])) : Pair)).comp hPair
  have hList (i : Fin 3) (J : List (List (Fin 3) × List (Fin 3))) :
      Tendsto (fun n => (J.map fun p => soundPhysicalL2Product (Z n) (V n) i p.1 p.2).sum) L
        (𝓝 ((J.map fun p => soundPhysicalL2Product z v i p.1 p.2).sum)) := by
    induction J with
    | nil => simp only [List.map_nil,List.sum_nil]; exact tendsto_const_nhds
    | cons p J ih =>
      simpa only [List.map_cons,List.sum_cons] using (hTerm i p.1 p.2).add ih
  unfold soundPhysicalRHS_L2
  exact tendsto_finsetSum _ fun i _ => (hTerm i [] l).add (hList i (commutatorPartitions l))

theorem exists_soundPhysicalRHS_spatialL2_trace {T : ℝ}
    (Z : List (Fin 3) → TimeSobolev.Trace T Cᵇ) (V : List (Fin 3) → TimeSobolev.Trace T L²)
    (hV : ∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) (l : List (Fin 3)) :
    ∃ Y : TimeSobolev.Trace T L², ∀ t : Icc (0:ℝ) T,
      (Y t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPhysicalRHS l (fun j => Z j t x) := by
  refine ⟨⟨fun t => soundPhysicalRHS_L2 l (fun j => Z j t) (fun j => V j t),
    continuous_soundPhysicalRHS_L2 l _ _ (fun j => (Z j).continuous) (fun j => (V j).continuous)⟩,
    fun t => soundPhysicalRHS_L2_ae l _ _ (fun j => hV j t)⟩

theorem soundPhysicalRHS_timeDerivative_spatialL2 {T : ℝ} (hT : 0 ≤ T)
    (Z : List (Fin 3) → TimeSobolev.Trace T Cᵇ) (V : List (Fin 3) → TimeSobolev.Trace T L²)
    (hV : ∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t)
    (hTime : ∀ l, ∃ D : Icc (0:ℝ) T → Cᵇ,
      (∀ t x, D t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (TimeSobolev.traceExtension hT (Z l)) (D t) (Icc 0 T) t)
    (l : List (Fin 3)) :
    ∃ Y : TimeSobolev.Trace T L²,
      (∀ t : Icc (0:ℝ) T, (Y t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (TimeSobolev.traceExtension hT (V l)) (Y t) (Icc 0 T) t := by
  obtain ⟨Y,hY⟩ := exists_soundPhysicalRHS_spatialL2_trace Z V hV l
  obtain ⟨D,hD,hDeriv⟩ := hTime l
  exact ⟨Y,hY,TimeSobolev.hasDerivWithinAt_L2_of_uniform_representatives hT (Z l) D (V l) Y
    (hV l) (fun t => (hY t).trans (Eventually.of_forall fun x => (hD t x).symm)) hDeriv⟩

end ChaplyginBlowup.Acoustic
