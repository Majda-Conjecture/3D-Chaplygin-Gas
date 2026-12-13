import ChaplyginBlowup.WeakSobolevCommutatorProduct
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Sum the actual ordered Leibniz terms of a sound product. A fixed
spatial derivative may fall on either factor, with only one high norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup

open Acoustic Newtonian

variable {K L E : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_list_sum_le_mul_of_bound {H : Type*} [NormedAddCommGroup H]
    (l : List H) (B : ℝ) (h : ∀ x ∈ l, ‖x‖ ≤ B) : ‖l.sum‖ ≤ (l.length:ℝ)*B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans ((add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).trans_eq (add_comm _ _))

set_option maxHeartbeats 23000000 in
theorem exists_tame_spatialLeibnizSum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
        (U : List Space → HilbertSpatialL2 L),
      (∀ w, ContDiff ℝ ∞ (a w)) →
      (∀ w (i : Fin 3) x, fderiv ℝ (a w) x (axis i) = a (axis i::w) x) →
      ∀ {b mA mU : ℕ}, 3 ≤ b → b ≤ mU → mU ≤ mA →
      (∀ w, w.length ≤ mA → (A w : Space → K) =ᵐ[volume] a w) →
      HasSpatialWeakDerivativesTo mA A → HasSpatialWeakDerivativesTo mU U →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ r ≤ b, spatialWordMaximum A r ≤ A₀) → (∀ r ≤ b, spatialWordMaximum U r ≤ U₀) →
      (∀ r ≤ mA, spatialWordMaximum A r ≤ A₁) → (∀ r ≤ mU, spatialWordMaximum U r ≤ U₁) →
      ∀ (w tailA tailU : List (Fin 3)), w.length+tailA.length+tailU.length ≤ mU →
      ∀ (P : K →L[ℝ] L →L[ℝ] E) (N : List (Fin 3) × List (Fin 3) → HilbertSpatialL2 E),
      (∀ p ∈ derivativePartitions w, (N p : Space → E) =ᵐ[volume] fun x =>
        P (a ((p.1++tailA).map axis) x) (U ((p.2++tailU).map axis) x)) →
      ‖((derivativePartitions w).map N).sum‖ ≤ (2:ℝ)^w.length*(C*‖P‖*max (A₁*U₀) (A₀*U₁)) := by
  obtain ⟨C,hC,hProd⟩ := exists_spatialWord_productBound_twoEndpoints (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro a A U ha hd b mA mU hb hbU hUA hRep hA hU A₀ U₀ A₁ U₁ hA₀ hU₀
    hAL hUL hAH hUH w tailA tailU hLen P N hN
  let B := C*‖P‖*max (A₁*U₀) (A₀*U₁)
  have hTerm (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ derivativePartitions w) : ‖N p‖ ≤ B := by
    let Aword := p.1++tailA
    let Uword := p.2++tailU
    have hTotal : Aword.length+Uword.length ≤ mU := by
      have hPart := derivativePartitions_length hp
      simp only [Aword,Uword,List.length_append]
      omega
    obtain ⟨hMem,hBound⟩ := hProd a A U ha hd (b := b) (mA := mA) (mU := mU)
      (r := Aword.length) (s := Uword.length) hUA hbU (by omega) (by omega)
      (fun _ => by omega) (fun _ => by omega) hRep
      (fun w hw e => hA w e hw) (fun w hw e => hU w e hw)
      hA₀ hU₀ hAL hUL hAH hUH Aword.get Uword.get P
    have he : ‖N p‖ = lpNorm (fun x => P (a (Aword.map axis) x) (U (Uword.map axis) x)) 2 volume := by
      have hLm := (Lp.memLp (N p)).ae_eq (hN p hp)
      rw [Lp.norm_def,eLpNorm_congr_ae (hN p hp),toReal_eLpNorm hLm.1]
    rw [he]
    simpa only [List.ofFn_get] using hBound
  have hList : ∀ x ∈ (derivativePartitions w).map N, ‖x‖ ≤ B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact hTerm p hp
  simpa only [List.length_map,derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat] using
    norm_list_sum_le_mul_of_bound ((derivativePartitions w).map N) B hList

end ChaplyginBlowup
