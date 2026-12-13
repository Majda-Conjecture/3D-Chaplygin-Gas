import ChaplyginBlowup.SlabLinearJetEquation

/-! Exact equation and initial data of the rescaled time derivative
of the zero-initial-data mean solution in the seed construction. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 5300000 in
theorem slabLinear_scaled_time_equation {T μ : ℝ} (hT : 0 ≤ T)
    (A A' : Fin 3 → Word → Trace T (L² →L[ℝ] L²))
    (B B' : Word → Trace T (L² →L[ℝ] L²)) (F F' U : Word → Trace T L²)
    (hU₀ : ∀ l, U l (leftEndpoint hT) = 0)
    (hA : ∀ i (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (A i []))
      (A' i [] t) (Icc 0 T) t)
    (hB : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (B []))
      (B' [] t) (Icc 0 T) t)
    (hF : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (F []))
      (F' [] t) (Icc 0 T) t)
    (hU : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U l))
      (slabLinearJetRhs A B F U l t) (Icc 0 T) t)
    (hUmix : ∀ l i (t : Icc (0:ℝ) T), IsSpatialWeakDerivative (axis i)
      (slabLinearJetRhs A B F U l t) (slabLinearJetRhs A B F U (i::l) t)) :
    let D (l : Word) := μ⁻¹ • slabLinearJetRhs A B F U l
    let G (l : Word) := μ⁻¹ • slabLinearJetRhs A' B' F' U l
    (∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (fun s => μ⁻¹ • traceExtension hT (U l) s)
      (D l t) (Icc 0 T) t) ∧
    (∀ l, D l (leftEndpoint hT) = μ⁻¹ • F l (leftEndpoint hT)) ∧
    (∀ t l i, IsSpatialWeakDerivative (axis i) (D l t) (D (i::l) t)) ∧
    ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (D []))
      ((∑ i, A i [] t (D [i] t)) + B [] t (D [] t) + G [] t) (Icc 0 T) t := by
  intro D G
  refine ⟨fun l t => (hU l t).const_smul μ⁻¹,?_,?_,?_⟩
  · intro l
    have hZero (P : List (Word × Word)) : (P.map (fun _ => (0:L²))).sum = 0 := by
      induction P with
      | nil => rfl
      | cons p q ih => simp only [List.map_cons,List.sum_cons,ih,add_zero]
    simp only [D,ContinuousMap.smul_apply,slabLinearJetRhs_apply,orderedJetProduct,hU₀,map_zero,
      hZero,Finset.sum_const_zero,zero_add]
  · intro t l i φ
    simp only [D,ContinuousMap.smul_apply,real_inner_smul_left,hUmix l i t φ,mul_neg]
  · intro t
    let V := slabLinearJetRhs A B F U
    let AA (i : Fin 3) (s : ℝ) := A i [] (projIcc 0 T hT s) (U [i] (projIcc 0 T hT s))
    let BB (s : ℝ) := B [] (projIcc 0 T hT s) (U [] (projIcc 0 T hT s))
    have he : traceExtension hT (D []) =
        fun s => μ⁻¹ • ((∑ i, AA i s) + BB s + traceExtension hT (F []) s) := by
      funext s
      exact congrArg (fun v : L² => μ⁻¹ • v)
        (slabLinearJetRhs_nil A B F U (projIcc 0 T hT s))
    have hA' (i : Fin 3) :
        HasDerivWithinAt (AA i) (A' i [] t (U [i] t) + A i [] t (V [i] t)) (Icc 0 T) t := by
      simpa only [AA,V,traceExtension,projIcc_of_mem hT t.property] using (hA i t).clm_apply (hU [i] t)
    have hB' : HasDerivWithinAt BB (B' [] t (U [] t) + B [] t (V [] t)) (Icc 0 T) t := by
      simpa only [BB,V,traceExtension,projIcc_of_mem hT t.property] using (hB t).clm_apply (hU [] t)
    have hSum := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hA' i)
    have h := ((hSum.add hB').add (hF t)).const_smul μ⁻¹
    rw [he]
    apply h.congr_deriv
    simp only [D,G,V,ContinuousMap.smul_apply,slabLinearJetRhs_nil,Finset.sum_add_distrib,
      map_smul,map_add,map_sum,Finset.smul_sum,smul_add]
    abel

end ChaplyginBlowup.TimeSobolev
