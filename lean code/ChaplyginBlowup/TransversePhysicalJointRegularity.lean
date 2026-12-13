import ChaplyginBlowup.SmoothLinearPathLocal
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData
import ChaplyginBlowup.GramInverseFrameBound

/-! Joint regularity of the actual normalized and physical transverse
amplitudes on the closed slab, from the original frame and force. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 16500000 in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem exists_transversePhysical_joint_normalizedTraceData {T Kf : ℝ}
    (hT : 0 < T) (hKf : 0 < Kf) {O : Set D}
    (Q Q₁ : D → Trace T (E →L[ℝ] Space)) (f : D → Trace T Space)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q x t y‖) :
    let S := Icc (0:ℝ) T ×ˢ O
    let q (z : ℝ × D) := traceExtension hT.le (Q z.2) z.1
    let q₁ (z : ℝ × D) := traceExtension hT.le (Q₁ z.2) z.1
    let F (z : ℝ × D) := traceExtension hT.le (f z.2) z.1
    ContDiffOn ℝ ∞ q S → ContDiffOn ℝ ∞ q₁ S → ContDiffOn ℝ ∞ F S →
    ∃ (B : D → Trace T (E →L[ℝ] E)) (g : D → Trace T E),
      ContDiffOn ℝ ∞ B O ∧ ContDiffOn ℝ ∞ g O ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (B z.2) z.1) S ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (g z.2) z.1) S ∧
      ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
        let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
        B x t = -(2:ℝ) • P.comp (Q₁ x t) ∧ g x t = P (f x t) := by
  intro S q q₁ F hq hq₁ hF
  obtain ⟨B,g,hB,hg,hData⟩ := exists_transverseHistory_normalizedTraceData hKf Q Q₁ f hQ hQ₁ hf hFiber
  let adj : (E →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContDiffOn ℝ ∞ (fun z => (q z).adjoint) S :=
    adj.contDiff.comp_contDiffOn hq
  have hGram : ContDiffOn ℝ ∞ (fun z => gramOperator (q z)) S := hAdj.clm_comp hq
  have hGramInv : ContDiffOn ℝ ∞ (fun z => Ring.inverse (gramOperator (q z))) S := by
    intro z hz
    let t : Icc (0:ℝ) T := ⟨z.1,hz.1⟩
    have hqVal : q z = Q z.2 t := by
      simp only [q,traceExtension,projIcc_of_mem hT.le hz.1,t]
    obtain ⟨U,hU⟩ := (gramOperator_isUnit_and_inverse_norm_le_of_frameBound
      (Q z.2 t) hKf (hFiber z.2 hz.2 t)).1
    have hi : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
        (gramOperator (q z)) := by
      rw [hqVal,← hU]
      exact contDiffAt_ringInverse (𝕜 := ℝ) (R := E →L[ℝ] E) (n := ∞) U
    exact hi.comp_contDiffWithinAt z (hGram z hz)
  let P (z : ℝ × D) := (Ring.inverse (gramOperator (q z))).comp (q z).adjoint
  have hP : ContDiffOn ℝ ∞ P S := hGramInv.clm_comp hAdj
  have hBVal (z : ℝ × D) (hz : z ∈ S) :
      traceExtension hT.le (B z.2) z.1 = -(2:ℝ) • (P z).comp (q₁ z) := by
    simpa only [P,q,q₁,traceExtension,projIcc_of_mem hT.le hz.1] using
      ((hData z.2 hz.2).2.2 ⟨z.1,hz.1⟩).1
  have hgVal (z : ℝ × D) (hz : z ∈ S) :
      traceExtension hT.le (g z.2) z.1 = P z (F z) := by
    simpa only [P,q,F,traceExtension,projIcc_of_mem hT.le hz.1] using
      ((hData z.2 hz.2).2.2 ⟨z.1,hz.1⟩).2
  have hBJoint : ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (B z.2) z.1) S :=
    ((hP.clm_comp hq₁).const_smul (-(2:ℝ))).congr hBVal
  have hgJoint : ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (g z.2) z.1) S :=
    (hP.clm_apply hF).congr hgVal
  exact ⟨B,g,hB,hg,hBJoint,hgJoint,fun x hx => (hData x hx).2.2⟩

set_option maxHeartbeats 12500000 in
theorem transversePhysical_joint_contDiffOn_of_normalizedRate {T Kf : ℝ}
    (hT : 0 < T) (hKf : 0 < Kf) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] Space)) (f : D → Trace T Space) (W : D → Trace T E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
    (hW : ContDiffOn ℝ ∞ W O) :
    let S := Icc (0:ℝ) T ×ˢ O
    let q (z : ℝ × D) := traceExtension hT.le (Q z.2) z.1
    let q₁ (z : ℝ × D) := traceExtension hT.le (Q₁ z.2) z.1
    let F (z : ℝ × D) := traceExtension hT.le (f z.2) z.1
    let w (z : ℝ × D) := traceExtension hT.le (W z.2) z.1
    ContDiffOn ℝ ∞ q S → ContDiffOn ℝ ∞ q₁ S → ContDiffOn ℝ ∞ F S →
    (∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q x t y‖) →
    (∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
      HasDerivWithinAt (traceExtension hT.le (W x))
        ((-(2:ℝ) • P.comp (Q₁ x t)) (W x t)+P (f x t)) (Icc 0 T) (t:ℝ)) →
    ContDiffOn ℝ ∞ w S ∧ ContDiffOn ℝ ∞ (fun z => q z (w z)) S := by
  intro S q q₁ F w hq hq₁ hF hFiber hRate
  obtain ⟨B,g,hB,hg,hBJoint,hgJoint,hData⟩ :=
    exists_transversePhysical_joint_normalizedTraceData hT hKf Q Q₁ f hQ hQ₁ hf hFiber hq hq₁ hF
  have hODE (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (W x)) (B x t (W x t)+g x t) (Icc 0 T) (t:ℝ) := by
    obtain ⟨h₁,h₂⟩ := hData x hx t
    simpa only [h₁,h₂] using hRate x hx t
  have hw : ContDiffOn ℝ ∞ w S :=
    smoothLinearPath_contDiffOn_label_chart hT hO hB hW hg hBJoint hgJoint hODE
  exact ⟨hw,hq.clm_apply hw⟩

end ChaplyginBlowup.Ray
