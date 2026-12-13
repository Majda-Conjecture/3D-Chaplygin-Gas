import ChaplyginBlowup.CorrectedTransportWords
import ChaplyginBlowup.PiolaKineticTimeBounds
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! At a fixed order, bound the transport commutator by the bounded
physical derivatives of v and the same corrected field z at that order. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem lpNorm_smul_le_of_ae_bound {μ : Measure SpaceTime} {a : SpaceTime → ℝ}
    {z : SpaceTime → Space} {B : ℝ} (hB : 0 ≤ B) (ha : MemLp a ⊤ μ)
    (hCap : ∀ᵐ y ∂μ, ‖a y‖ ≤ B) (hz : MemLp z 2 μ) :
    MemLp (fun y => a y • z y) 2 μ ∧
      lpNorm (fun y => a y • z y) 2 μ ≤ B*lpNorm z 2 μ := by
  let _ : ENNReal.HolderTriple ⊤ (2 : ℝ≥0∞) 2 := ⟨by simp⟩
  have hm : MemLp (a • z) 2 μ := hz.smul (r := 2) ha
  refine ⟨hm,?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun y => a y • z y) (g := z)
    (hCap.mono fun y hy => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) 2
  change eLpNorm (a • z) 2 μ ≤ ENNReal.ofReal B*eLpNorm z 2 μ at h
  change lpNorm (a • z) 2 μ ≤ B*lpNorm z 2 μ
  rw [← toReal_eLpNorm (p := 2) hm.1,← toReal_eLpNorm (p := 2) hz.1]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] using h'

private theorem lpNorm_list_sum_bound {α : Type*} {μ : Measure SpaceTime}
    (s : List α) (f : α → SpaceTime → Space) {B : ℝ}
    (h : ∀ i ∈ s, MemLp (f i) 2 μ ∧ lpNorm (f i) 2 μ ≤ B) :
    MemLp (s.map f).sum 2 μ ∧ lpNorm (s.map f).sum 2 μ ≤ (s.length:ℝ)*B := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi := h i List.mem_cons_self
    obtain ⟨hs,hS⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    refine ⟨hi.1.add hs,(lpNorm_add_le hi.1 (by norm_num)).trans ?_⟩
    linarith only [hi.2,hS]

set_option maxHeartbeats 6000000 in
theorem correctedTransportWord_fixedOrder_norm
    {μ : Measure SpaceTime} {m : ℕ} {B G L H : ℝ}
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (v : SpaceTime → Space) (γ : SpaceTime → ℝ) (z F : List Space → SpaceTime → Space)
    (hCoeff : ∀ (k : Fin 3) (I : List (Fin 3)), I ≠ [] → I.length ≤ m →
      let a := orderedDerivative (spacetimeSpatialWord (I.map axis)) (fun y => v y k)
      MemLp a ∞ μ ∧ ∀ᵐ y ∂μ, ‖a y‖ ≤ B)
    (hγ : MemLp (fun y => γ y/2) ∞ μ) (hγB : ∀ᵐ y ∂μ, ‖γ y/2‖ ≤ G)
    (hz : ∀ I : List (Fin 3), I.length ≤ m → MemLp (z (I.map axis)) 2 μ ∧ lpNorm (z (I.map axis)) 2 μ ≤ L)
    (hF : ∀ I : List (Fin 3), I.length ≤ m → MemLp (F (I.map axis)) 2 μ ∧ lpNorm (F (I.map axis)) 2 μ ≤ H)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let w := I.map axis
    let h := fun y => correctedTransportWord v z F w y+(γ y/2) • z w y
    MemLp h 2 μ ∧ lpNorm h 2 μ ≤ H+(3*(2:ℝ)^m*B+G)*L := by
  intro w h
  have hParts (k : Fin 3) : MemLp (correctedTransportPart v z k w) 2 μ ∧
      lpNorm (correctedTransportPart v z k w) 2 μ ≤ (2:ℝ)^m*(B*L) := by
    let s := commutatorPartitions I
    let f (p : List (Fin 3) × List (Fin 3)) (y : SpaceTime) :=
      orderedDerivative (spacetimeSpatialWord (p.1.map axis)) (fun q => v q k) y • z ((k::p.2).map axis) y
    have hE : correctedTransportPart v z k w = (s.map f).sum := by
      unfold correctedTransportPart
      simp only [w,s,commutatorPartitions_map,List.map_map,Function.comp_def,f,spacetimeSpatialWord,List.map_cons]
    have hEach (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ s) :
        MemLp (f p) 2 μ ∧ lpNorm (f p) 2 μ ≤ B*L := by
      have hSize := derivativePartitions_length (List.mem_filter.mp hp).1
      have hShort := commutatorPartitions_right_length hp
      have hNonempty : p.1 ≠ [] := by
        intro he
        have hNonempty := (List.mem_filter.mp hp).2
        simp [he] at hNonempty
      obtain ⟨ha,hCap⟩ := hCoeff k p.1 hNonempty (by omega)
      obtain ⟨hz,hzN⟩ := hz (k::p.2) (by simp only [List.length_cons]; omega)
      obtain ⟨hMem,hBound⟩ := lpNorm_smul_le_of_ae_bound hB ha hCap hz
      exact ⟨hMem,hBound.trans (mul_le_mul_of_nonneg_left hzN hB)⟩
    obtain ⟨hS,hSn⟩ := lpNorm_list_sum_bound s f hEach
    have hs : s.length ≤ 2^m := calc
      _ ≤ (derivativePartitions I).length := List.length_filter_le _ _
      _ = 2^I.length := derivativePartitions_card I
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hI
    rw [hE]
    exact ⟨hS,hSn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (mul_nonneg hB hL))⟩
  let C := ∑ k : Fin 3, correctedTransportPart v z k w
  have hC : MemLp C 2 μ := memLp_finsetSum' _ (fun k _ => (hParts k).1)
  have hCn : lpNorm C 2 μ ≤ 3*(2:ℝ)^m*(B*L) := calc
    _ ≤ ∑ k : Fin 3, lpNorm (correctedTransportPart v z k w) 2 μ :=
      lpNorm_sum_le (fun k _ => (hParts k).1) (by norm_num)
    _ ≤ ∑ _k : Fin 3, (2:ℝ)^m*(B*L) := sum_le_sum fun k _ => (hParts k).2
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  obtain ⟨hz₀,hzN⟩ := hz I hI
  obtain ⟨hF₀,hFN⟩ := hF I hI
  obtain ⟨hγz,hγN⟩ := lpNorm_smul_le_of_ae_bound hG hγ hγB hz₀
  have hEq : h = (F w-C)+(fun y => (γ y/2) • z w y) := by
    funext y
    simp only [h,correctedTransportWord_eq,Pi.add_apply,Pi.sub_apply,C]
  rw [hEq]
  refine ⟨(hF₀.sub hC).add hγz,?_⟩
  calc
    _ ≤ lpNorm (F w-C) 2 μ+lpNorm (fun y => (γ y/2) • z w y) 2 μ :=
      lpNorm_add_le (hF₀.sub hC) (by norm_num)
    _ ≤ (lpNorm (F w) 2 μ+lpNorm C 2 μ)+G*lpNorm (z w) 2 μ :=
      add_le_add (lpNorm_sub_le hF₀ (by norm_num)) hγN
    _ ≤ (H+3*(2:ℝ)^m*(B*L))+G*L :=
      add_le_add (add_le_add hFN hCn) (mul_le_mul_of_nonneg_left hzN hG)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
