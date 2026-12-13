import ChaplyginBlowup.ScaledSpatialWeakWordRead
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! Read the ordinary strong time derivatives from the normalized graph.
Every spatial word and each adjacent time rate come from the same input. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option synthInstance.maxHeartbeats 450000 in
def scaledSlabSobolevWordTrace {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q m : ℕ) (i : Fin (q+1)) (w : List Space) :
    scaledSlabSobolevGraph E hT hf q m →L[ℝ] Trace T (HilbertSpatialL2 E) := by
  let H (k : Fin (q+1)) : Type _ := scaledSpatialJetGraph (K := E) freq (m-k.val)
  let A : H i →L[ℝ] HilbertSpatialL2 E := freq^i.val • scaledSpatialWordRead freq (m-i.val) w
  let Q : (∀ k : Fin (q+1), Trace T (H k)) →L[ℝ] Trace T (H i) := ContinuousLinearMap.proj i
  exact (A.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp (Q.comp (scaledSlabSobolevGraph E hT hf q m).subtypeL)

omit [CompleteSpace E] in
set_option maxHeartbeats 5500000 in
theorem scaledSlabSobolevWordTrace_apply {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q m : ℕ) (i : Fin (q+1)) (w : List Space)
    (U : scaledSlabSobolevGraph E hT hf q m) (t : Icc (0:ℝ) T) :
    scaledSlabSobolevWordTrace (E := E) hT hf q m i w U t =
      freq^i.val • scaledSpatialWordRead freq (m-i.val) w (U.1 i t) :=
  rfl

omit [CompleteSpace E] in
set_option maxHeartbeats 4600000 in
theorem scaledSlabSobolevWordTrace_zero_nil {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q m : ℕ) (U : scaledSlabSobolevGraph E hT hf q m) :
    scaledSlabSobolevWordTrace (E := E) hT hf q m 0 [] U =
      scaledSlabSobolevBaseTrace (E := E) hT hf q m U := by
  apply ContinuousMap.ext
  intro t
  rw [scaledSlabSobolevWordTrace_apply,scaledSlabSobolevBaseTrace_apply]
  change freq^0 • scaledSpatialWordRead freq m [] (U.1 0 t) = spatialJetRead freq m ⟨0,Fin.elim0⟩ (U.1 0 t).1
  rw [pow_zero,one_smul]
  exact scaledSpatialWordRead_nil (E := E) freq m (U.1 0 t)

omit [CompleteSpace E] in
set_option maxHeartbeats 5500000 in
theorem scaledSlabSobolevWordTrace_weak {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q m : ℕ) (U : scaledSlabSobolevGraph E hT hf q m) (i : Fin (q+1)) (t : Icc (0:ℝ) T) :
    HasSpatialWeakDerivativesTo (m-i.val)
      (fun w => scaledSlabSobolevWordTrace (E := E) hT hf q m i w U t) := by
  intro w e hw φ
  simp only [scaledSlabSobolevWordTrace_apply,real_inner_smul_left]
  rw [scaledSpatialWordRead_weak freq (m-i.val) (U.1 i t) w e hw φ,mul_neg]

set_option maxHeartbeats 12000000 in
theorem scaledSlabSobolevWordTrace_hasDerivWithinAt
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (q m : ℕ)
    (U : scaledSlabSobolevGraph E hT hf q m) (i : Fin q) (w : List Space)
    (hw : w.length ≤ m-i.succ.val) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT (scaledSlabSobolevWordTrace (E := E) hT hf q m i.castSucc w U))
      (scaledSlabSobolevWordTrace (E := E) hT hf q m i.succ w U t) (Icc 0 T) t := by
  let H (k : Fin (q+1)) : Type _ := scaledSpatialJetGraph (K := E) freq (m-k.val)
  let L : H i.succ →L[ℝ] HilbertSpatialL2 E := scaledSpatialWordRead freq (m-i.succ.val) w
  let A : H i.succ →L[ℝ] HilbertSpatialL2 E := freq^i.val • L
  let P := slabSobolevSpatialStep E hf m q
  let G : scaledSlabTimeJetGraph (q := q) (H := H) hT freq P := U
  have h := hasDerivWithinAt_of_scaledSlabTimeJetGraph (q := q) (H := H) hT freq P G i t
  have hD := A.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) h
  have hFun : (A ∘ fun s => P i (traceExtension hT (U.1 i.castSucc) s)) =
    traceExtension hT (scaledSlabSobolevWordTrace (E := E) hT hf q m i.castSucc w U) := by
    funext s
    rw [show traceExtension hT (scaledSlabSobolevWordTrace (E := E) hT hf q m i.castSucc w U) s =
      scaledSlabSobolevWordTrace (E := E) hT hf q m i.castSucc w U (projIcc 0 T hT s) from rfl,
      scaledSlabSobolevWordTrace_apply]
    change freq^i.val • scaledSpatialWordRead freq (m-i.succ.val) w
      (lowerScaledSpatialJetGraph hf (Nat.sub_le_sub_left (Nat.le_succ i.val) m)
        (U.1 i.castSucc (projIcc 0 T hT s))) = _
    rw [scaledSpatialWordRead_lower hf _ w hw] <;> rfl
  have hRate : A (freq • U.1 i.succ t) =
      scaledSlabSobolevWordTrace (E := E) hT hf q m i.succ w U t := by
    rw [scaledSlabSobolevWordTrace_apply]
    change freq^i.val • L (freq • U.1 i.succ t) = freq^(i.val+1) • L (U.1 i.succ t)
    rw [map_smul,smul_smul,pow_succ]
  change HasDerivWithinAt (A ∘ fun s => P i (traceExtension hT (U.1 i.castSucc) s))
    (A (freq • U.1 i.succ t)) (Icc 0 T) t at hD
  rw [hFun,hRate] at hD
  exact hD

end ChaplyginBlowup.Acoustic
