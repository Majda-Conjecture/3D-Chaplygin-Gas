import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! Extend a twice continuously differentiable curve across both ends of a
closed time interval using its actual second-order endpoint data. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*}

private def extendTimePieces (T : ℝ) (f left right : ℝ → E) (t : ℝ) : E :=
  if t < 0 then left t else if T < t then right t else f t

private theorem extendTimePieces_eqOn {T : ℝ} (hT : 0 < T) (f l r : ℝ → E)
    (hl : l 0 = f 0) (hr : r T = f T) :
    EqOn (extendTimePieces T f l r) l (Iic 0) ∧
    EqOn (extendTimePieces T f l r) f (Icc 0 T) ∧
    EqOn (extendTimePieces T f l r) r (Ici T) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases lt_or_eq_of_le (show t ≤ 0 from ht) with h | rfl
    · simp [extendTimePieces,h]
    · simp [extendTimePieces,not_lt_of_gt hT,hl]
  · intro t ht
    simp [extendTimePieces,not_lt_of_ge ht.1,not_lt_of_ge ht.2]
  · intro t ht
    rcases lt_or_eq_of_le (show T ≤ t from ht) with h | h
    · simp [extendTimePieces,not_lt_of_ge (hT.trans h).le,h]
    · subst t
      simp [extendTimePieces,not_lt_of_ge hT.le,hr]

private theorem timePieces_cover (T : ℝ) :
    (Iic (0:ℝ) ∪ Icc 0 T) ∪ Ici T = univ := by
  apply eq_univ_of_forall
  intro t
  by_cases ht : t ≤ 0
  · exact Or.inl (Or.inl ht)
  by_cases hT : T ≤ t
  · exact Or.inr hT
  · exact Or.inl (Or.inr ⟨(lt_of_not_ge ht).le,(lt_of_not_ge hT).le⟩)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_of_closed_time_pieces {T : ℝ} {F : ℝ → E} {g : E} {t : ℝ}
    (hl : t ∈ Iic (0:ℝ) → HasDerivWithinAt F g (Iic 0) t)
    (hm : t ∈ Icc (0:ℝ) T → HasDerivWithinAt F g (Icc 0 T) t)
    (hr : t ∈ Ici T → HasDerivWithinAt F g (Ici T) t) : HasDerivAt F g t := by
  have onPiece (s : Set ℝ) (hs : IsClosed s)
      (h : t ∈ s → HasDerivWithinAt F g s t) : HasDerivWithinAt F g s t := by
    by_cases ht : t ∈ s
    · exact h ht
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq])
  have h := ((onPiece _ isClosed_Iic hl).union (onPiece _ isClosed_Icc hm)).union
    (onPiece _ isClosed_Ici hr)
  rw [timePieces_cover] at h
  exact hasDerivWithinAt_univ.mp h

/-- The canonical second-order extension of a closed time curve. -/
def closedTimeValueExtension (T : ℝ) (f v a : ℝ → E) : ℝ → E :=
  let p (b t : ℝ) := f b + (t-b) • v b + ((t-b)^2/2) • a b
  extendTimePieces T f (p 0) (p T)

/-- First derivative of `closedTimeValueExtension`. -/
def closedTimeRateExtension (T : ℝ) (v a : ℝ → E) : ℝ → E :=
  let q (b t : ℝ) := v b + (t-b) • a b
  extendTimePieces T v (q 0) (q T)

/-- Second derivative of `closedTimeValueExtension`. -/
def closedTimeAccelerationExtension (T : ℝ) (a : ℝ → E) : ℝ → E :=
  extendTimePieces T a (fun _ => a 0) (fun _ => a T)

theorem closedTimeValueExtension_of_lt_zero (T : ℝ) (f v a : ℝ → E)
    {t : ℝ} (ht : t < 0) :
    closedTimeValueExtension T f v a t = f 0+(t-0) • v 0+((t-0)^2/2) • a 0 := by
  simp only [closedTimeValueExtension,extendTimePieces,if_pos ht]

theorem closedTimeValueExtension_of_lt_end {T t : ℝ} (f v a : ℝ → E)
    (h₀ : ¬t < 0) (ht : T < t) :
    closedTimeValueExtension T f v a t = f T+(t-T) • v T+((t-T)^2/2) • a T := by
  simp only [closedTimeValueExtension,extendTimePieces,if_neg h₀,if_pos ht]

theorem closedTimeRateExtension_of_lt_zero (T : ℝ) (v a : ℝ → E)
    {t : ℝ} (ht : t < 0) :
    closedTimeRateExtension T v a t = v 0+(t-0) • a 0 := by
  simp only [closedTimeRateExtension,extendTimePieces,if_pos ht]

theorem closedTimeRateExtension_of_lt_end {T t : ℝ} (v a : ℝ → E)
    (h₀ : ¬t < 0) (ht : T < t) :
    closedTimeRateExtension T v a t = v T+(t-T) • a T := by
  simp only [closedTimeRateExtension,extendTimePieces,if_neg h₀,if_pos ht]

/-- Extend the value and both time derivatives using the given endpoint
jets. The extension agrees with all three curves on the closed interval. -/
theorem contDiffTwo_closedTimeValueExtension {T : ℝ} (hT : 0 < T)
    (f v a : ℝ → E)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (a t) (Icc 0 T) t)
    (ha : ContinuousOn a (Icc 0 T)) :
    let F := closedTimeValueExtension T f v a
    let V := closedTimeRateExtension T v a
    let A := closedTimeAccelerationExtension T a
    EqOn F f (Icc 0 T) ∧ EqOn V v (Icc 0 T) ∧ EqOn A a (Icc 0 T) ∧
      (∀ t, HasDerivAt F (V t) t) ∧ (∀ t, HasDerivAt V (A t) t) ∧
      Continuous A ∧ ContDiff ℝ 2 F := by
  intro F V A
  let p (b t : ℝ) := f b + (t-b) • v b + ((t-b)^2/2) • a b
  let q (b t : ℝ) := v b + (t-b) • a b
  obtain ⟨hFl,hFm,hFr⟩ := extendTimePieces_eqOn hT f (p 0) (p T) (by simp [p]) (by simp [p])
  obtain ⟨hVl,hVm,hVr⟩ := extendTimePieces_eqOn hT v (q 0) (q T) (by simp [q]) (by simp [q])
  obtain ⟨hAl,hAm,hAr⟩ := extendTimePieces_eqOn hT a (fun _ => a 0) (fun _ => a T) rfl rfl
  have hp (b t : ℝ) : HasDerivAt (p b) (q b t) t := by
    have hd : HasDerivAt (fun s : ℝ => s - b) 1 t :=
      (hasDerivAt_id t).sub_const b
    have hSquare : HasDerivAt (fun s => (s-b)^2) (2*(t-b)) t := by
      simpa using HasDerivAt.fun_pow hd 2
    have hScalar : (2*(t-b))/2 = t-b := by ring
    have hs : HasDerivAt (fun s => (s-b)^2/2) (t-b) t :=
      hScalar ▸ HasDerivAt.div_const hSquare 2
    have hLinear : HasDerivAt (fun s => f b + (s-b) • v b) (v b) t := by
      simpa only [one_smul] using
        (hasDerivAt_const_add_iff (f b)).2 (hd.smul_const (v b))
    exact HasDerivAt.add hLinear (hs.smul_const (a b))
  have hq (b t : ℝ) : HasDerivAt (q b) (a b) t := by
    have hd : HasDerivAt (fun s : ℝ => s - b) 1 t :=
      (hasDerivAt_id t).sub_const b
    simpa only [q,one_smul] using
      (hasDerivAt_const_add_iff (v b)).2 (hd.smul_const (a b))
  have hF (t : ℝ) : HasDerivAt F (V t) t := by
    apply hasDerivAt_of_closed_time_pieces (T := T)
    · intro ht
      rw [show V t = q 0 t from hVl ht]
      exact (hp 0 t).hasDerivWithinAt.congr_of_mem hFl ht
    · intro ht
      rw [show V t = v t from hVm ht]
      exact (hf t ht).congr_of_mem hFm ht
    · intro ht
      rw [show V t = q T t from hVr ht]
      exact (hp T t).hasDerivWithinAt.congr_of_mem hFr ht
  have hV (t : ℝ) : HasDerivAt V (A t) t := by
    apply hasDerivAt_of_closed_time_pieces (T := T)
    · intro ht
      rw [show A t = a 0 from hAl ht]
      exact (hq 0 t).hasDerivWithinAt.congr_of_mem hVl ht
    · intro ht
      rw [show A t = a t from hAm ht]
      exact (hv t ht).congr_of_mem hVm ht
    · intro ht
      rw [show A t = a T from hAr ht]
      exact (hq T t).hasDerivWithinAt.congr_of_mem hVr ht
  have hA₁ : ContinuousOn A (Iic 0) := continuousOn_const.congr hAl
  have hA₂ : ContinuousOn A (Icc 0 T) := ha.congr hAm
  have hA₃ : ContinuousOn A (Ici T) := continuousOn_const.congr hAr
  have hA := (hA₁.union_of_isClosed hA₂ isClosed_Iic isClosed_Icc).union_of_isClosed hA₃
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [timePieces_cover,continuousOn_univ] at hA
  have hV₁ : ContDiff ℝ 1 V :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hV t).differentiableAt,
      (show deriv V = A from funext fun t => (hV t).deriv).symm ▸ hA⟩
  refine ⟨hFm,hVm,hAm,hF,hV,hA,?_⟩
  rw [show (2:ℕ∞ω) = 1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t => (hF t).differentiableAt,by simp,?_⟩
  rwa [show deriv F = V from funext fun t => (hF t).deriv]

end ChaplyginBlowup.TimeSobolev
