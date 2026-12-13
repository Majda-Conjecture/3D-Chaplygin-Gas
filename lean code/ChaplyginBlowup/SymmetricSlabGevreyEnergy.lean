import ChaplyginBlowup.SymmetricSlabJetEvolution
import ChaplyginBlowup.SymmetricSlabJetEnergy
import ChaplyginBlowup.SymmetricSlabGevreyCommutator
import ChaplyginBlowup.SeedGevreyForcedEnergy

/-! Uniform Gevrey estimates for the actual regularized linear equation,
including its physical forcing and the variable radius loss. -/

noncomputable section

open Set Finset Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

private theorem sum_slabWords (N : ℕ) (f : (m : ℕ) → (Fin m → Fin 3) → ℝ) :
    (∑ p : Σ m : Fin (N+1), (Fin (m:ℕ) → Fin 3), f p.1 p.2) =
      ∑ m ∈ range (N+1), ∑ I : Fin m → Fin 3, f m I := by
  rw [Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun m => ∑ I : Fin m → Fin 3, f m I) (N+1)

set_option maxHeartbeats 8400000 in
theorem regularised_spatialJet_gevrey_le {T r κ B₀ : ℝ}
    (S : SymmetricSlabCoefficients T K) (hr : 0 < r) (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀)
    (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (N n : ℕ) (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²) (F U : List Space → ℝ → L²)
    (hU : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (U l t) (U (e::l) t)) :
    let ρ (t : ℝ) := r*Real.exp (-κ*t)
    let W (t : ℝ) (m : ℕ) := seedGevreyWeight (ρ t) m
    let M (t : ℝ) (i : Fin 3) := (ρ t)⁻¹ *
      ∑ m ∈ range (N+1), W t m * (if m = 0 then 0 else
        coordinateWordSum (fun I : List (Fin 3) => ‖A t i (I.map axis)‖) m)
    let Q (t : ℝ) := ∑ m ∈ range (N+1), W t m *
      coordinateWordSum (fun I : List (Fin 3) => ‖B t (I.map axis)‖) m
    let H (t : ℝ) := ∑ m ∈ range (N+1), W t m *
      coordinateWordSum (fun I : List (Fin 3) => ‖F (I.map axis) t‖) m
    let R (t : ℝ) (l : List Space) :=
      (∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (U j t)) l) +
        spatialWeakCommutator (B t) (fun j => spatialMollifier n (U j t)) l + F l t
    let X (t : ℝ) := ∑ m ∈ range (N+1), W t m *
      coordinateWordSum (fun I : List (Fin 3) => ‖U (I.map axis) t‖) m
    (∀ t ∈ Icc 0 T, (∑ i, M t i) ≤ κ ∧ Q t ≤ B₀ ∧ H t ≤ g t) →
    (∀ l t, l.length ≤ N → t ∈ Icc 0 T → HasDerivAt (U l)
      (S.regularised ⊤ n t (U l t) + spatialMollifier n (R t l)) t) →
    ∀ t ∈ Icc 0 T, X t ≤ (X 0+(∫ s in 0..t, g s))*Real.exp ((S.energyGrowth+B₀)*t) := by
  intro ρ W M Q H R X hCoef hD t ht
  let ι := Σ m : Fin (N+1), Fin (m:ℕ) → Fin 3
  let word (a : ι) := (List.ofFn a.2).map axis
  let E (a : ι) (s : ℝ) := ‖U (word a) s‖^2
  let d (a : ι) (s : ℝ) := 2*⟪U (word a) s,
    S.regularised ⊤ n s (U (word a) s) + spatialMollifier n (R s (word a))⟫
  let source (a : ι) (s : ℝ) := ‖R s (word a)‖
  let Y (s : ℝ) (m : ℕ) := coordinateWordSum (fun I : List (Fin 3) => ‖U (I.map axis) s‖) m
  let D (s : ℝ) := ∑ m ∈ range (N+1), (m:ℝ)*W s m*Y s m
  have hρ (s : ℝ) : 0 < ρ s := mul_pos hr (Real.exp_pos _)
  have hW (s : ℝ) (m : ℕ) : 0 ≤ W s m := (OpenAIWord.weight_pos (hρ s) m).le
  have hY (s : ℝ) (m : ℕ) : 0 ≤ Y s m := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hX (s : ℝ) : 0 ≤ X s := Finset.sum_nonneg fun _ _ => mul_nonneg (hW _ _) (hY _ _)
  have hDpos (s : ℝ) : 0 ≤ D s :=
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (hW s m)) (hY s m)
  have hWords (a : ι) : (word a).length ≤ N := by
    simpa only [word,List.length_map,List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt
  have hEnergy (a : ι) (s : ℝ) (hs : s ∈ Icc 0 T) := S.regularised_norm_sq_rate n hs
    (R s (word a)) (hD (word a) s (hWords a) hs)
  have hXeq (s : ℝ) : (∑ a : ι, W s a.1*Real.sqrt (E a s)) = X s := by
    exact (sum_slabWords N (fun m I => W s m * Real.sqrt (‖U ((List.ofFn I).map axis) s‖^2))).trans
      (by simp only [X,coordinateWordSum,Real.sqrt_sq_eq_abs,abs_norm,Finset.mul_sum])
  have hDeq (s : ℝ) : (∑ a : ι, (a.1.val:ℝ)*W s a.1*Real.sqrt (E a s)) = D s := by
    exact (sum_slabWords N (fun m I => (m:ℝ)*W s m * Real.sqrt (‖U ((List.ofFn I).map axis) s‖^2))).trans
      (by simp only [D,Y,coordinateWordSum,Real.sqrt_sq_eq_abs,abs_norm,Finset.mul_sum])
  have hLoss (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∑ a : ι, W s a.1*source a s) ≤ B₀*X s+κ*D s+g s := by
    let C (i : Fin 3) (l : List Space) :=
      spatialWeakCommutator (A s i) (fun j => spatialMollifierDerivative n (axis i) (U j s)) l
    let L (l : List Space) := spatialWeakCommutator (B s) (fun j => spatialMollifier n (U j s)) l
    let P (i : Fin 3) := ∑ m ∈ range (N+1), W s m * ∑ I : Fin m → Fin 3, ‖C i ((List.ofFn I).map axis)‖
    let Q' := ∑ m ∈ range (N+1), W s m * ∑ I : Fin m → Fin 3, ‖L ((List.ofFn I).map axis)‖
    have hPr (i : Fin 3) : P i ≤ M s i*D s :=
      spatialPrincipalCommutator_gevrey_le (A s i) (fun l => U l s) (hU s hs) n N i (hρ s)
    have hLo : Q' ≤ Q s*X s :=
      spatialLowerCommutator_gevrey_le (B s) (fun l => U l s) n N (hρ s)
    have hB (l : List Space) : ‖R s l‖ ≤ (∑ i, ‖C i l‖) + ‖L l‖ + ‖F l s‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_sum_le _ _) _)) _)
    have hPc (i : Fin 3) : (∑ a : ι, W s a.1*‖C i (word a)‖) =
        ∑ m ∈ range (N+1), ∑ I : Fin m → Fin 3, W s m*‖C i ((List.ofFn I).map axis)‖ :=
      sum_slabWords N (fun m I => W s m*‖C i ((List.ofFn I).map axis)‖)
    have hLc : (∑ a : ι, W s a.1*‖L (word a)‖) =
        ∑ m ∈ range (N+1), ∑ I : Fin m → Fin 3, W s m*‖L ((List.ofFn I).map axis)‖ :=
      sum_slabWords N (fun m I => W s m*‖L ((List.ofFn I).map axis)‖)
    have hFc : (∑ a : ι, W s a.1*‖F (word a) s‖) =
        ∑ m ∈ range (N+1), ∑ I : Fin m → Fin 3, W s m*‖F ((List.ofFn I).map axis) s‖ :=
      sum_slabWords N (fun m I => W s m*‖F ((List.ofFn I).map axis) s‖)
    have hSub : (∑ a : ι, W s a.1*source a s) ≤ (∑ i, P i)+Q'+H s := by
      calc
        _ ≤ ∑ a : ι, W s a.1*((∑ i, ‖C i (word a)‖)+‖L (word a)‖+‖F (word a) s‖) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hB (word a)) (hW _ _)
        _ = _ := by
          simp only [H,P,Q',coordinateWordSum,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
          have hPivot : (∑ a : ι, ∑ i, W s a.1*‖C i (word a)‖) =
              ∑ i, ∑ a : ι, W s a.1*‖C i (word a)‖ := Finset.sum_comm
          simp only [hPivot,hPc,hLc,hFc]
    have hP := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hPr i).trans
      (show (∑ i, M s i*D s) ≤ κ*D s by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hCoef s hs).1 (hDpos s))
    have hQ := hLo.trans (mul_le_mul_of_nonneg_right (hCoef s hs).2.1 (hX s))
    exact hSub.trans (by linarith only [hP,hQ,(hCoef s hs).2.2])
  have hout := weighted_sqrt_energy_le_forced hr.le hκ S.energyGrowth_nonneg hB₀ g hg hg₀
    (fun a : ι => a.1.val) E d source (fun _ _ _ => sq_nonneg _) (fun _ _ _ => norm_nonneg _)
    (fun a s hs => (hEnergy a s hs).1) (fun a s hs => (hEnergy a s hs).2)
    (by
      intro s hs
      change (∑ a : ι, W s a.1*source a s) ≤
        B₀*(∑ a : ι, W s a.1*Real.sqrt (E a s)) +
          κ*(∑ a : ι, (a.1.val:ℝ)*W s a.1*Real.sqrt (E a s))+g s
      rw [hXeq,hDeq]
      exact hLoss s hs) t ht
  have hZero (m : ℕ) : W 0 m = seedGevreyWeight r m := by simp [W,ρ]
  have hStart : (∑ a : ι, seedGevreyWeight r a.1*Real.sqrt (E a 0)) = X 0 := by
    simp_rw [← hZero]
    exact hXeq 0
  change (∑ a : ι, W t a.1*Real.sqrt (E a t)) ≤
    ((∑ a : ι, seedGevreyWeight r a.1*Real.sqrt (E a 0))+
      (∫ s in 0..t, g s))*Real.exp ((S.energyGrowth+B₀)*t) at hout
  rwa [hXeq,hStart] at hout

end ChaplyginBlowup.SymmetricSlabCoefficients
