import ChaplyginBlowup.TransversePhysicalJointRegularity
import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator
import ChaplyginBlowup.LinearEvolutionSmoothParameterTrace

/-! Smooth continuation of the same leading amplitude with its actual
activation trace. The anchor may come from the positive-history problem
or from the constant initial ray in the zero-history case. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 18500000 in
theorem leadingAmplitude_joint_contDiffOn_of_anchoredTrace
    {T Kf : ℝ} (hT : 0 < T) (hKf : 0 < Kf) (s : Icc (0:ℝ) T) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] Space)) (W : D → Trace T E) (u : D → ℝ → Space)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hJQ : ContDiffOn ℝ ∞ (fun a : ℝ × D => traceExtension hT.le (Q a.2) a.1) (Icc 0 T ×ˢ O))
    (hJQ₁ : ContDiffOn ℝ ∞ (fun a : ℝ × D => traceExtension hT.le (Q₁ a.2) a.1) (Icc 0 T ×ˢ O))
    (hInit : ContDiffOn ℝ ∞ (fun a => W a s) O)
    (hFiber : ∀ a ∈ O, ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q a t y‖)
    (hRead : ∀ a ∈ O, ∀ t : Icc (0:ℝ) T, Q a t (W a t) = u a t)
    (hRate : ∀ a ∈ O, ∀ t : Icc (0:ℝ) T,
      let P := (Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint
      HasDerivWithinAt (traceExtension hT.le (W a))
        (-(2:ℝ) • P (Q₁ a t (W a t))) (Icc 0 T) (t:ℝ)) :
    ContDiffOn ℝ ∞ W O ∧ ContDiffOn ℝ ∞ (fun a : ℝ × D => u a.2 a.1) (Icc 0 T ×ˢ O) := by
  let f : D → Trace T Space := fun _ => 0
  let g : D → Trace T E := fun _ => 0
  obtain ⟨B,_,hB,_,hData⟩ := exists_transverseHistory_normalizedTraceData hKf
    Q Q₁ f hQ hQ₁ contDiffOn_const hFiber
  choose U _ using fun a : D => Evolution.exists_of_continuousGenerator hT.le (B a)
  have hLaw (a : D) (ha : a ∈ O) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (W a)) (B a t (W a t)+g a t) (Icc 0 T) (t:ℝ) := by
    rw [((hData a ha).2.2 t).1]
    simpa only [g,ContinuousMap.zero_apply,add_zero,smul_apply,comp_apply] using hRate a ha t
  have hSmooth := Evolution.contDiffOn_of_anchoredForcedTrace hO s B (fun a => W a s) g W
    hB hInit contDiffOn_const U (fun _ _ => rfl) hLaw
  have hJf : ContDiffOn ℝ ∞ (fun a : ℝ × D => traceExtension hT.le (f a.2) a.1) (Icc 0 T ×ˢ O) := by
    change ContDiffOn ℝ ∞ (fun _ : ℝ × D => (0 : Space)) (Icc 0 T ×ˢ O)
    exact contDiffOn_const
  have hj := transversePhysical_joint_contDiffOn_of_normalizedRate hT hKf hO Q Q₁ f W
    hQ hQ₁ contDiffOn_const hSmooth hJQ hJQ₁ hJf hFiber (fun a ha t => by
      simpa only [f,ContinuousMap.zero_apply,map_zero,add_zero,smul_apply,comp_apply] using hRate a ha t)
  refine ⟨hSmooth,hj.2.congr ?_⟩
  intro a ha
  simpa only [traceExtension,projIcc_of_mem hT.le ha.1] using (hRead a.2 ha.2 ⟨a.1,ha.1⟩).symm

end ChaplyginBlowup.Ray
