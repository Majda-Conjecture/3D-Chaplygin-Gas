import ChaplyginBlowup.PiolaPhysicalVelocityTrace
import ChaplyginBlowup.WeightedPhysicalSobolevTrace
import ChaplyginBlowup.WeakMultiplierTameNorm

/-! At order `m`, the kinetic commutator of the continuous velocity
trace uses only orders up to `m-1` of that trace. The drift
commutator, which is integrated in time, uses the slab solution. -/

noncomputable section

open Finset Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem piolaTrace_wordSum_le_of_top {T κ F : ℝ} {m : ℕ} (hm : 0 < m)
    (Y : List Space → Trace T SpatialL2)
    (hPoint : ∀ i : Fin m → Fin 3, κ*‖Y ((List.ofFn i).map axis)‖ ≤ F) :
    κ*spatialWordNormSum Y m ≤ κ*spatialWordNormSum Y (m-1)+(3:ℝ)^m*F := by
  let U := spatialWordNormSum Y
  have hSum : κ*Seed.coordinateWordSum (fun l => ‖Y (l.map axis)‖) m ≤ (3:ℝ)^m*F := by
    simp only [Seed.coordinateWordSum,Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin m → Fin 3, F := sum_le_sum fun i _ => hPoint i
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hTop : U m = U (m-1)+Seed.coordinateWordSum (fun l => ‖Y (l.map axis)‖) m := by
    dsimp only [U,spatialWordNormSum]
    rw [sum_range_succ,Nat.sub_add_cancel hm]
  change κ*U m ≤ _
  rw [hTop,mul_add]
  exact add_le_add le_rfl hSum

set_option maxHeartbeats 6500000 in
theorem piolaVelocity_traceOrder_step_of_operatorBound {T κ B E : ℝ} {m : ℕ}
    (hm : 0 < m) (hB : 0 ≤ B)
    (K : Icc (0:ℝ) T → List Space → SpatialL2 →L[ℝ] SpatialL2)
    (Y : List Space → Trace T SpatialL2)
    (hK : ∀ t (l : List (Fin 3)), l ≠ [] → l.length ≤ m → ‖K t (l.map axis)‖ ≤ B)
    (hPoint : ∀ i : Fin m → Fin 3, let l := (List.ofFn i).map axis
      ∃ R : Trace T SpatialL2,
        (∀ t, R t = spatialWeakCommutator (K t) (fun j => Y j t) l) ∧
        κ*‖Y l‖ ≤ E+2*‖R‖) :
    let U := spatialWordNormSum Y
    κ*U m ≤ (κ+2*(6:ℝ)^m*B)*U (m-1)+(3:ℝ)^m*E := by
  intro U
  let C := (2:ℝ)^m*B*U (m-1)
  have hU : 0 ≤ U (m-1) := spatialWordNormSum_nonneg _ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hWord (i : Fin m → Fin 3) : κ*‖Y ((List.ofFn i).map axis)‖ ≤ E+2*C := by
    obtain ⟨R,hR,hStep⟩ := hPoint i
    have hNorm : ‖R‖ ≤ C := (ContinuousMap.norm_le _ hC).mpr fun t => by
      rw [hR t]
      have hMax (j : ℕ) (hj : j < (List.ofFn i).length) :
          spatialWordMaximum (fun l => Y l t) j ≤ U (m-1) := by
        apply sup'_le
        intro w _
        have hj' : j ≤ m-1 := by rw [List.length_ofFn] at hj; omega
        exact ((Y ((List.ofFn w).map axis)).norm_coe_le_norm t).trans
          (norm_coordinateWord_le_spatialWordNormSum Y hj' w)
      simpa only [List.length_ofFn,C] using norm_spatialWeakCommutator_le_of_operatorBound
        (K t) (fun l => Y l t) (List.ofFn i) hB hU
        (fun l hne hl => hK t l hne (by simpa only [List.length_ofFn] using hl)) hMax
    exact hStep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm (by norm_num)))
  refine (piolaTrace_wordSum_le_of_top hm Y hWord).trans_eq ?_
  dsimp only [C]
  rw [show (6:ℝ)^m = 3^m*2^m by rw [← mul_pow]; norm_num]
  ring

set_option maxHeartbeats 12500000 in
theorem exists_piolaVelocity_traceOrder_step :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b < m → m ≤ n →
    ∀ (K : Icc (0:ℝ) T → List Space → SpatialL2 →L[ℝ] SpatialL2)
      (Y Q : List Space → Trace T SpatialL2) (p d₁ : List Space → spaceFirstL2 T)
      (N M : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (a : Icc (0:ℝ) T → List Space → Space → SpatialMatrixEntries)
      (A : Icc (0:ℝ) T → List Space → HilbertSpatialL2 SpatialMatrixEntries),
    (∀ t l, ContDiff ℝ ∞ (a t l)) →
    (∀ t l i x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) →
    (∀ t l, l.length ≤ m → (A t l : Space → SpatialMatrixEntries) =ᵐ[volume] a t l) →
    (∀ t l, l.length < m → ∀ e, IsSpatialWeakDerivative e (A t l) (A t (e::l))) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => Y l t)) →
    (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t
      ∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → ∀ u : SpatialL2,
        (K s (l.map axis) u : Space → Space) =ᵐ[volume]
          fun x => spatialMatrixAction (a s (l.map axis) x) (u x)) →
    (∀ l : List Space, l.length ≤ n → ∃ R : Trace T SpatialL2,
      (∀ t, R t = spatialWeakCommutator (K t) (fun d => Y d t) l) ∧
      κ*‖Y l‖ ≤ 2*(‖Q l‖+‖R‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+
        ‖M []‖*‖p l‖))+(T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖)) →
    ∀ {A₀ A₁ L E : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 < L → 0 ≤ E →
    (∀ t j, j ≤ b → spatialWordMaximum (A t) j ≤ A₀) →
    (∀ t j, j ≤ m → spatialWordMaximum (A t) j ≤ A₁) →
    spatialWordNormSum Y b ≤ L →
    (∀ i : Fin m → Fin 3,
      let l := (List.ofFn i).map axis
      2*(‖Q l‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖))+
        (T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖) ≤ E) →
    let U := spatialWordNormSum Y
    let D := (3:ℝ)^m*2*(2:ℝ)^m*C
    κ*U m ≤ (κ+D*A₀)*U (m-1)+(3:ℝ)^m*E+D*A₁*L := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_piolaTraceCommutator_bound
  let C' := C*(1+‖spatialMatrixAction‖)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C',hC',?_⟩
  intro T κ hT hκ b m n hb hbm hmn K Y Q p d₁ N M a A ha hd hRep hA hY hK hEq
    A₀ A₁ L E hA₀ hA₁ hL hE hLowA hHighA hLow hRhs U D
  have hUn (j : ℕ) : 0 ≤ U j := spatialWordNormSum_nonneg _ _
  have hMaximum (t : Icc (0:ℝ) T) (j k : ℕ) (hjk : j ≤ k) :
      spatialWordMaximum (fun l => Y l t) j ≤ U k := by
    apply sup'_le
    intro i _
    exact ((Y ((List.ofFn i).map axis)).norm_coe_le_norm t).trans
      (norm_coordinateWord_le_spatialWordNormSum Y hjk i)
  let B := (2:ℝ)^m*C'
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCnorm : C*‖spatialMatrixAction‖ ≤ C' := by
    dsimp only [C']
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le
  let F := E+2*B*(A₁*L+A₀*U (m-1))
  have hPoint (i : Fin m → Fin 3) : κ*‖Y ((List.ofFn i).map axis)‖ ≤ F := by
    let I := List.ofFn i
    let l := I.map axis
    have hI : I.length = m := List.length_ofFn
    have hl : l.length ≤ n := by simpa only [l,List.length_map,hI] using hmn
    obtain ⟨R,hR,hRnorm⟩ := hEq l hl
    have hComm := hTame hT I b hb (by rwa [hI]) K Y a A ha hd
      (fun t j hj => hRep t j (by simpa only [hI] using hj))
      (fun t j hj e => hA t j (by simpa only [hI] using hj) e)
      (fun t j e hj => hY t j e (by rw [hI] at hj; omega))
      (hK.mono fun t ht j hne hj u => ht j hne (by simpa only [hI] using hj) u)
      hA₀ hA₁ hL (hUn (m-1)) hLowA
      (fun t k hk => hHighA t k (by simpa only [hI] using hk))
      (fun t k hk => (hMaximum t k b hk).trans hLow)
      (fun t k hk => hMaximum t k (m-1) (by simpa only [hI] using hk)) R hR
    have hComm' : ‖R‖ ≤ B*(A₁*L+A₀*U (m-1)) := by
      rw [hI] at hComm
      have hPos₁ : 0 ≤ A₁*L := mul_nonneg hA₁ hL.le
      have hPos₀ : 0 ≤ A₀*U (m-1) := mul_nonneg hA₀.le (hUn _)
      have hMax := max_le (le_add_of_nonneg_right hPos₀) (le_add_of_nonneg_left hPos₁)
      exact hComm.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul hCnorm hMax (hPos₁.trans (le_max_left _ _)) hC'.le)
        (by positivity)).trans_eq (mul_assoc _ _ _).symm)
    have hc := hRhs i
    change κ*‖Y l‖ ≤ F
    refine hRnorm.trans ?_
    dsimp only [F]
    calc
      _ = (2*(‖Q l‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖))+
        (T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖))+2*‖R‖ := by ring
      _ ≤ E+2*(B*(A₁*L+A₀*U (m-1))) := add_le_add hc
        (mul_le_mul_of_nonneg_left hComm' (by norm_num))
      _ = _ := by ring
  exact (piolaTrace_wordSum_le_of_top (by omega : 0 < m) Y hPoint).trans_eq (by dsimp only [D,F,B]; ring)

end ChaplyginBlowup.Acoustic
