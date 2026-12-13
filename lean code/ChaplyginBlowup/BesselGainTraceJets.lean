import ChaplyginBlowup.BesselWeakGain
import ChaplyginBlowup.SpatialWeakCoordinateWords
import ChaplyginBlowup.SpatialWeakCommutator

/-! The Bessel term in the Jacobi source gains a spatial derivative
on the closed time interval, with its initial value preserved. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

local notation "Jet" => List Space

private def applyTraceMap {T : ℝ} (L : SpatialL2 →L[ℝ] SpatialL2) :
    Trace T SpatialL2 →L[ℝ] Trace T SpatialL2 :=
  L.compLeftContinuous ℝ (Icc (0 : ℝ) T)

private def besselGradientJets {T : ℝ} (m : ℕ) (i : Fin 3)
    (U : Jet → Trace T SpatialL2) (l : Jet) : Trace T SpatialL2 :=
  if l.length ≤ m then applyTraceMap (besselGradientL2 i) (U l)
  else
    match l with
    | [] => 0
    | e::j => ∑ k : Fin 3, e k • applyTraceMap (besselHessianL2 k i) (U j)

private theorem besselGradientJets_apply_le {T : ℝ} {m : ℕ} (i : Fin 3)
    (U : Jet → Trace T SpatialL2) {l : Jet} (hl : l.length ≤ m) (t : Icc (0 : ℝ) T) :
    besselGradientJets m i U l t = besselGradientL2 i (U l t) := by
  unfold besselGradientJets
  rw [if_pos hl] <;> rfl

private theorem besselGradientJets_apply_top {T : ℝ} {m : ℕ} (i : Fin 3)
    (U : Jet → Trace T SpatialL2) {l : Jet} (hl : l.length = m)
    (e : Space) (t : Icc (0 : ℝ) T) :
    besselGradientJets m i U (e::l) t = ∑ k : Fin 3, e k • besselHessianL2 k i (U l t) := by
  unfold besselGradientJets
  rw [if_neg (by simp [hl])]
  change (ContinuousMap.evalCLM ℝ t)
    (∑ k : Fin 3, e k • applyTraceMap (besselHessianL2 k i) (U l)) = _
  rw [map_sum] <;> rfl

/-- At the gained order only the tail of the word differentiates the source. -/
def besselGradientInputWord (m : ℕ) (l : Jet) : Jet :=
  if l.length ≤ m then l else l.tail

/-- Norm cost of applying the Bessel gradient to a known jet, or its Hessian
to a jet one derivative below the requested order. -/
def besselGradientJetCost (m : ℕ) (i : Fin 3) (l : Jet) : ℝ :=
  if l.length ≤ m then ‖besselGradientL2 i‖
  else ‖l.headD 0‖ * ∑ k : Fin 3, ‖besselHessianL2 k i‖

private theorem norm_besselGradientJets_le {T : ℝ} {m : ℕ} (i : Fin 3)
    (U : Jet → Trace T SpatialL2) {l : Jet} (hl : l.length ≤ m+1) (t : Icc (0:ℝ) T) :
    ‖besselGradientJets m i U l t‖ ≤
      besselGradientJetCost m i l * ‖U (besselGradientInputWord m l) t‖ := by
  by_cases h : l.length ≤ m
  · rw [besselGradientJets_apply_le i U h t,besselGradientJetCost,if_pos h,
      besselGradientInputWord,if_pos h]
    exact (besselGradientL2 i).le_opNorm _
  · cases l with
    | nil => simp at h
    | cons e l =>
      have hm : l.length = m := by simp only [List.length_cons] at hl h; omega
      rw [besselGradientJets_apply_top i U hm e t,besselGradientJetCost,if_neg h,
        besselGradientInputWord,if_neg h]
      change ‖∑ k : Fin 3, e k • besselHessianL2 k i (U l t)‖ ≤
        (‖e‖ * ∑ k : Fin 3, ‖besselHessianL2 k i‖) * ‖U l t‖
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_smul]
        calc
          _ ≤ ‖e k‖ * (‖besselHessianL2 k i‖ * ‖U l t‖) :=
            mul_le_mul_of_nonneg_left ((besselHessianL2 k i).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖e‖ * (‖besselHessianL2 k i‖ * ‖U l t‖) :=
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le e k) (by positivity)
          _ = _ := by ring)

set_option maxHeartbeats 2000000 in
theorem exists_besselGradient_traceJets {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (i : Fin 3)
    (U : Jet → Trace T SpatialL2)
    (hU : ∀ t : Icc (0 : ℝ) T, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (h₀ : U [] (leftEndpoint hT) = 0) :
    ∃ V : Jet → Trace T SpatialL2,
      (∀ t : Icc (0 : ℝ) T, HasSpatialWeakDerivativesTo (m+1) (fun l => V l t)) ∧
      (∀ l, l.length ≤ m → ∀ t, V l t = besselGradientL2 i (U l t)) ∧
      (∀ l, l.length = m → ∀ e t,
        V (e::l) t = ∑ k : Fin 3, e k • besselHessianL2 k i (U l t)) ∧
      V [] (leftEndpoint hT) = 0 ∧
      (∀ l, l.length ≤ m+1 → ∀ t, ‖V l t‖ ≤
        besselGradientJetCost m i l * ‖U (besselGradientInputWord m l) t‖) := by
  let V := besselGradientJets m i U
  have hV {l : Jet} (hl : l.length ≤ m) (t : Icc (0:ℝ) T) :
      V l t = besselGradientL2 i (U l t) := besselGradientJets_apply_le i U hl t
  refine ⟨V,?_,fun _ hl t => hV hl t,
    fun _ hl e t => besselGradientJets_apply_top i U hl e t,?_,
    fun _ hl t => norm_besselGradientJets_le i U hl t⟩
  · intro t l e hl
    have hle : l.length ≤ m := by omega
    change IsSpatialWeakDerivative e (V l t) (V (e::l) t)
    rw [show V l t = _ from hV hle t]
    by_cases hlt : l.length < m
    · rw [show V (e::l) t = _ from hV (by simpa using Nat.succ_le_iff.mpr hlt) t]
      exact besselGradientL2_preserves_weakDerivative (hU t l e hlt) i
    · rw [show V (e::l) t = _ from besselGradientJets_apply_top i U (by omega) e t]
      exact spatialWeakDerivative_of_axis_family (fun k => besselHessianL2 k i (U l t))
        (fun k => besselGradientL2_hasWeakDerivative (U l t) k i) e
  · rw [hV (l := []) (by simp) (leftEndpoint hT),h₀,map_zero]

end ChaplyginBlowup.Sobolev
