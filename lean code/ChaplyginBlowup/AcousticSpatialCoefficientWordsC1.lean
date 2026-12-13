import ChaplyginBlowup.OrderedDerivativeSums
import ChaplyginBlowup.PiolaKineticTimeBounds

/-! Reciprocal sound speed, cubed sound speed and velocity components
have the same finite-time spatial word regularity as the physical fields. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem contDiffOn_one_list_sum {D : Type*} {O : Set SpaceTime}
    (s : List D) (u : D → SpaceTime → ℝ) (hu : ∀ i ∈ s, ContDiffOn ℝ 1 (u i) O) :
    ContDiffOn ℝ 1 (fun z => (s.map fun i => u i z).sum) O := by
  induction s with
  | nil => simpa using (contDiffOn_const (c := (0:ℝ)))
  | cons i s ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (hu i (List.mem_cons_self ..)).add (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

set_option maxHeartbeats 4800000 in
private theorem spatialWord_mul_partition {O : Set SpaceTime} (hO : IsOpen O)
    {u v : SpaceTime → ℝ} (l : List Space)
    (hu : ∀ k : List Space, k.length < l.length →
      DifferentiableOn ℝ (orderedDerivative (spacetimeSpatialWord k) u) O)
    (hv : ∀ k : List Space, k.length < l.length →
      DifferentiableOn ℝ (orderedDerivative (spacetimeSpatialWord k) v) O) :
    EqOn (orderedDerivative (spacetimeSpatialWord l) (u*v))
      (fun z => ((derivativePartitions l).map fun p =>
        orderedDerivative (spacetimeSpatialWord p.1) u z * orderedDerivative (spacetimeSpatialWord p.2) v z).sum) O := by
  induction l with
  | nil => intro z _; simp [spacetimeSpatialWord,orderedDerivative,derivativePartitions]
  | cons e l ih =>
    let U (k : List Space) := orderedDerivative (spacetimeSpatialWord k) u
    let V (k : List Space) := orderedDerivative (spacetimeSpatialWord k) v
    let w (p : List Space × List Space) (z : SpaceTime) := U p.1 z*V p.2 z
    have h := ih (fun k hk => hu k (hk.trans (by simp))) (fun k hk => hv k (hk.trans (by simp)))
    intro z hz
    change directional (0,e) (orderedDerivative (spacetimeSpatialWord l) (u*v)) z =
      ((derivativePartitions (e::l)).map (fun p => w p z)).sum
    have hd (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
        DifferentiableAt ℝ (U p.1) z ∧ DifferentiableAt ℝ (V p.2) z := by
      have hLen := derivativePartitions_length hp
      refine ⟨(hu p.1 (by simp only [List.length_cons]; omega) z hz).differentiableAt (hO.mem_nhds hz),
        (hv p.2 (by simp only [List.length_cons]; omega) z hz).differentiableAt (hO.mem_nhds hz)⟩
    rw [directional_congr hO (0,e) h hz,
      directional_list_sum _ w (0,e) z (fun p hp => (hd p hp).1.mul (hd p hp).2)]
    have hTerm (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
        directional (0,e) (w p) z = w (e::p.1,p.2) z+w (p.1,e::p.2) z := by
      obtain ⟨hU,hV⟩ := hd p hp
      change fderiv ℝ (U p.1 * V p.2) z (0,e) =
        fderiv ℝ (U p.1) z (0,e)*V p.2 z+U p.1 z*fderiv ℝ (V p.2) z (0,e)
      rw [(hU.hasFDerivAt.mul hV.hasFDerivAt).fderiv]
      simp only [add_apply,smul_apply,smul_eq_mul]
      ring
    rw [List.map_congr_left hTerm,derivativePartitions,List.map_append,List.map_map,
      List.map_map,List.sum_append,← List.sum_map_add]
    rfl

set_option maxHeartbeats 3500000 in
private theorem contDiffOn_one_spatialWord_mul {O : Set SpaceTime} (hO : IsOpen O)
    {u v : SpaceTime → ℝ} {m : ℕ}
    (hu : ∀ k : List Space, k.length ≤ m → ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) u) O)
    (hv : ∀ k : List Space, k.length ≤ m → ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) v) O)
    (l : List Space) (hl : l.length ≤ m) :
    ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) (u*v)) O := by
  have h := spatialWord_mul_partition hO l
    (fun j hj => (hu j (hj.le.trans hl)).differentiableOn (by norm_num))
    (fun j hj => (hv j (hj.le.trans hl)).differentiableOn (by norm_num))
  refine (contDiffOn_one_list_sum (derivativePartitions l) (fun p z =>
    orderedDerivative (spacetimeSpatialWord p.1) u z * orderedDerivative (spacetimeSpatialWord p.2) v z) ?_).congr h
  intro p hp
  have hLen := derivativePartitions_length hp
  exact (hu p.1 (by omega)).mul (hv p.2 (by omega))

private theorem spatialWord_const_one {l : List Space} (hl : l ≠ []) :
    orderedDerivative (spacetimeSpatialWord l) (fun _ : SpaceTime => (1:ℝ)) = 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons e l ih =>
    cases l with
    | nil => funext z; simp [spacetimeSpatialWord,orderedDerivative,directional]
    | cons f l =>
      change directional (0,e) (orderedDerivative (spacetimeSpatialWord (f::l)) (fun _ => (1:ℝ))) = 0
      rw [ih (by simp)]
      funext z
      simp [directional]

set_option maxHeartbeats 6000000 in
private theorem contDiffOn_one_spatialWord_inv {O : Set SpaceTime} (hO : IsOpen O)
    {c : SpaceTime → ℝ} {m : ℕ} (hn : ∀ z ∈ O, c z ≠ 0)
    (hc : ∀ k : List Space, k.length ≤ m → ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) c) O)
    (l : List Space) (hl : l.length ≤ m) :
    ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) (fun z => (c z)⁻¹)) O := by
  let u (z : SpaceTime) := (c z)⁻¹
  have hBase : ContDiffOn ℝ 1 u O := (hc [] (by simp)).inv hn
  suffices H : ∀ (n : ℕ) (l : List Space), l.length = n → l.length ≤ m →
      ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) u) O by
    exact H l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hn' hl
    by_cases hnil : l = []
    · subst l
      exact hBase
    have hU (k : List Space) (hk : k.length < l.length) :
        ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) u) O :=
      ih k.length (hn' ▸ hk) k rfl (hk.le.trans hl)
    let f (p : List Space × List Space) (z : SpaceTime) :=
      orderedDerivative (spacetimeSpatialWord p.1) c z * orderedDerivative (spacetimeSpatialWord p.2) u z
    let s (z : SpaceTime) := ((commutatorPartitions l).map fun p => f p z).sum
    have hs : ContDiffOn ℝ 1 s O := by
      apply contDiffOn_one_list_sum
      intro p hp
      have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
      exact (hc p.1 (by omega)).mul (hU p.2 (commutatorPartitions_right_length hp))
    refine (hBase.neg.mul hs).congr ?_
    intro z hz
    have h := spatialWord_mul_partition hO l
      (fun k hk => (hc k (hk.le.trans hl)).differentiableOn (by norm_num))
      (fun k hk => (hU k hk).differentiableOn (by norm_num)) hz
    have hProd : EqOn (c*u) (fun _ => (1:ℝ)) O := fun y hy => mul_inv_cancel₀ (hn y hy)
    rw [orderedDerivative_congr hO (spacetimeSpatialWord l) hProd hz,spatialWord_const_one hnil,Pi.zero_apply] at h
    change 0 = ((derivativePartitions l).map fun p =>
      orderedDerivative (spacetimeSpatialWord p.1) c z * orderedDerivative (spacetimeSpatialWord p.2) u z).sum at h
    rw [sum_derivativePartitions_principalTerm l
      (fun i j => orderedDerivative (spacetimeSpatialWord i) c z * orderedDerivative (spacetimeSpatialWord j) u z)] at h
    change 0 = c z*orderedDerivative (spacetimeSpatialWord l) u z+s z at h
    have he := eq_neg_of_add_eq_zero_left h.symm
    change orderedDerivative (spacetimeSpatialWord l) u z = -(c z)⁻¹*s z
    calc
      _ = (c z)⁻¹*(c z*orderedDerivative (spacetimeSpatialWord l) u z) := by
        rw [← mul_assoc,inv_mul_cancel₀ (hn z hz),one_mul]
      _ = _ := by rw [he,neg_mul,mul_neg]

set_option maxHeartbeats 4000000 in
private theorem contDiffOn_one_spatialWord_project {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {m : ℕ}
    (hv : ∀ k : List Space, k.length ≤ m → ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) v) O)
    (i : Fin 3) (l : List Space) (hl : l.length ≤ m) :
    ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) (fun z => v z i)) O := by
  let D : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hEq (l : List Space) (hl : l.length ≤ m) :
      EqOn (orderedDerivative (spacetimeSpatialWord l) (fun z => v z i))
        (D ∘ orderedDerivative (spacetimeSpatialWord l) v) O := by
    induction l with
    | nil => intro z _; rfl
    | cons e l ih =>
      intro z hz
      have hl' : l.length ≤ m := by simp only [List.length_cons] at hl; omega
      change directional (0,e) (orderedDerivative (spacetimeSpatialWord l) (fun z => v z i)) z =
        D (directional (0,e) (orderedDerivative (spacetimeSpatialWord l) v) z)
      rw [directional_congr hO (0,e) (ih hl') hz]
      exact directional_map D _ (((hv l hl').contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num))
  exact (D.contDiff.comp_contDiffOn (hv l hl)).congr (hEq l hl)

/-- The finite spatial regularity of the physical sound and velocity
gives precisely the coefficient words of the original acoustic fluxes. -/
theorem acoustic_flux_coefficient_words_of_spatialC1 {O : Set SpaceTime} (hO : IsOpen O)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {m : ℕ} (hn : ∀ z ∈ O, c z ≠ 0)
    (hc : ∀ l : List Space, l.length ≤ m → ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) c) O)
    (hv : ∀ l : List Space, l.length ≤ m → ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) O) :
    (∀ l : List Space, l.length ≤ m → ContDiffOn ℝ 1
      (orderedDerivative (spacetimeSpatialWord l) (fun z => (c z)⁻¹)) O) ∧
    (∀ l : List Space, l.length ≤ m → ContDiffOn ℝ 1
      (orderedDerivative (spacetimeSpatialWord l) (fun z => (c z)^3)) O) ∧
    ∀ (i : Fin 3) (l : List Space), l.length ≤ m → ContDiffOn ℝ 1
      (orderedDerivative (spacetimeSpatialWord l) (fun z => v z i)) O := by
  refine ⟨contDiffOn_one_spatialWord_inv hO hn hc,?_,contDiffOn_one_spatialWord_project hO hv⟩
  intro l hl
  have h := contDiffOn_one_spatialWord_mul hO (contDiffOn_one_spatialWord_mul hO hc hc) hc l hl
  simpa only [Pi.mul_def,pow_succ _ 2,pow_two] using h

end ChaplyginBlowup.Acoustic
