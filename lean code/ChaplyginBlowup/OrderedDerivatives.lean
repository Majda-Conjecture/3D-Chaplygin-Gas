import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! The Leibniz rule for ordered derivatives in constant directions assigns each position in the list to one factor.
Positions with the same direction still contribute separately to the expansion. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {O : Set X}

/-- The Fréchet derivative evaluated in one constant direction. -/
def directional (d : X) (u : X → E) (z : X) : E := fderiv ℝ u z d

/-- The first direction in the list acts last on the function. -/
def orderedDerivative : List X → (X → E) → X → E
  | [], u => u
  | d :: ds, u => directional d (orderedDerivative ds u)

@[simp] theorem orderedDerivative_zero (ds : List X) :
    orderedDerivative ds (fun _ => (0 : E)) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [orderedDerivative, ih]
    funext z
    change fderiv ℝ (fun _ : X => (0 : E)) z d = 0
    simp

theorem directional_contDiffOn (hO : IsOpen O) (d : X)
    {u : X → E} (hu : ContDiffOn ℝ ∞ u O) : ContDiffOn ℝ ∞ (directional d u) O :=
  (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem directional_congr (hO : IsOpen O) (d : X)
    {u v : X → E} (h : EqOn u v O) : EqOn (directional d u) (directional d v) O := by
  intro z hz
  have he : u =ᶠ[𝓝 z] v := Filter.mem_of_superset (hO.mem_nhds hz) h
  exact congrArg (fun L : X →L[ℝ] E => L d) (he.fderiv_eq (𝕜 := ℝ))

theorem orderedDerivative_contDiffOn (hO : IsOpen O) (ds : List X)
    {u : X → E} (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (orderedDerivative ds u) O := by
  induction ds with
  | nil => exact hu
  | cons d ds ih => exact directional_contDiffOn hO d ih

theorem orderedDerivative_congr (hO : IsOpen O) (ds : List X)
    {u v : X → E} (h : EqOn u v O) : EqOn (orderedDerivative ds u) (orderedDerivative ds v) O := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact directional_congr hO d ih

theorem directional_clm_apply {a : X → E →L[ℝ] F} {u : X → E}
    {z : X} (ha : DifferentiableAt ℝ a z) (hu : DifferentiableAt ℝ u z) (d : X) :
    directional d (fun x => a x (u x)) z =
      directional d a z (u z) + a z (directional d u z) := by
  simp [directional, fderiv_clm_apply ha hu, add_apply, add_comm]

theorem directional_comm (hO : IsOpen O) (d e : X) {u : X → E}
    (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (directional d (directional e u)) (directional e (directional d u)) O := by
  intro z hz
  have hfinite (n : ℕ) : ContDiffAt ℝ n u z :=
    (hu.contDiffAt (hO.mem_nhds hz)).of_le (mod_cast le_top)
  have hD := ((hu.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  have he (a b : X) : directional a (directional b u) z = fderiv ℝ (fderiv ℝ u) z a b := by
    unfold directional
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [he, he]
  exact ((hfinite 2).isSymmSndFDerivAt (by simp)).eq d e

theorem orderedDerivative_directional (hO : IsOpen O) (ds : List X) (e : X) {u : X → E}
    (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (orderedDerivative ds (directional e u)) (directional e (orderedDerivative ds u)) O := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    exact (directional_congr hO d ih).trans
      (directional_comm hO d e (orderedDerivative_contDiffOn hO ds hu))

theorem directional_map (L : E →L[ℝ] F) (d : X) {u : X → E} {z : X}
    (hu : DifferentiableAt ℝ u z) : directional d (L ∘ u) z = L (directional d u z) := by
  rw [directional, (L.hasFDerivAt.comp z hu.hasFDerivAt).fderiv]
  rfl

theorem orderedDerivative_map (hO : IsOpen O) (ds : List X) (L : E →L[ℝ] F)
    {u : X → E} (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (orderedDerivative ds (L ∘ u)) (L ∘ orderedDerivative ds u) O := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro z hz
    change directional d (orderedDerivative ds (L ∘ u)) z = L (directional d (orderedDerivative ds u) z)
    exact (directional_congr hO d ih hz).trans
      (directional_map L d (((orderedDerivative_contDiffOn hO ds hu).contDiffAt
        (hO.mem_nhds hz)).differentiableAt (by simp)))

theorem orderedDerivative_add (hO : IsOpen O) (ds : List X) {u v : X → E}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) :
    EqOn (orderedDerivative ds (fun z => u z + v z))
      (fun z => orderedDerivative ds u z + orderedDerivative ds v z) O := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro z hz
    have hd (f : X → E) (hf : ContDiffOn ℝ ∞ f O) :=
      ((orderedDerivative_contDiffOn hO ds hf).contDiffAt (hO.mem_nhds hz)).differentiableAt
        (by simp)
    change directional d (orderedDerivative ds (fun w => u w + v w)) z = _
    rw [directional_congr hO d ih hz, directional, fderiv_fun_add (hd u hu) (hd v hv)]
    rfl

theorem orderedDerivative_sub (hO : IsOpen O) (ds : List X) {u v : X → E}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) :
    EqOn (orderedDerivative ds (fun z => u z - v z))
      (fun z => orderedDerivative ds u z - orderedDerivative ds v z) O := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro z hz
    have hd (f : X → E) (hf : ContDiffOn ℝ ∞ f O) :=
      ((orderedDerivative_contDiffOn hO ds hf).contDiffAt (hO.mem_nhds hz)).differentiableAt
        (by simp)
    change directional d (orderedDerivative ds (fun w => u w - v w)) z = _
    rw [directional_congr hO d ih hz, directional, fderiv_fun_sub (hd u hu) (hd v hv)]
    rfl

theorem orderedDerivative_finset_sum {ι : Type*} (hO : IsOpen O) (ds : List X)
    (s : Finset ι) (u : ι → X → E) (hu : ∀ i ∈ s, ContDiffOn ℝ ∞ (u i) O) :
    EqOn (orderedDerivative ds (fun z => ∑ i ∈ s, u i z))
      (fun z => ∑ i ∈ s, orderedDerivative ds (u i) z) O := by
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro z hz
    have hd (i : ι) (hi : i ∈ s) :=
      ((orderedDerivative_contDiffOn hO ds (hu i hi)).contDiffAt (hO.mem_nhds hz)).differentiableAt
        (by simp)
    change directional d (orderedDerivative ds (fun w => ∑ i ∈ s, u i w)) z = _
    rw [directional_congr hO d ih hz, directional, fderiv_fun_sum hd]
    simpa only [orderedDerivative, directional, ContinuousLinearMap.apply_apply] using
      (map_sum (apply ℝ E d) (fun i => fderiv ℝ (orderedDerivative ds (u i)) z) s)

theorem orderedDerivative_prod (hO : IsOpen O) (ds : List X) {u : X → E} {v : X → F}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) :
    EqOn (orderedDerivative ds (fun z => (u z, v z)))
      (fun z => (orderedDerivative ds u z, orderedDerivative ds v z)) O := by
  intro z hz
  apply Prod.ext
  · exact (orderedDerivative_map hO ds (fst ℝ E F) (hu.prodMk hv) hz).symm
  · exact (orderedDerivative_map hO ds (snd ℝ E F) (hu.prodMk hv) hz).symm

/-- All choices of the positions differentiating the first and second factor.
The relative order within either factor is retained. -/
def derivativePartitions {D : Type*} : List D → List (List D × List D)
  | [] => [([], [])]
  | d :: ds =>
    (derivativePartitions ds).map (fun p => (d :: p.1, p.2)) ++
    (derivativePartitions ds).map (fun p => (p.1, d :: p.2))

theorem derivativePartitions_length {D : Type*} {ds : List D} {p : List D × List D}
    (hp : p ∈ derivativePartitions ds) : p.1.length + p.2.length = ds.length := by
  induction ds generalizing p with
  | nil =>
    have h : p = ([], []) := by simpa [derivativePartitions] using hp
    subst p
    rfl
  | cons d ds ih =>
    simp only [derivativePartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      have hlen := ih hq <;> simp only [List.length_cons] <;> omega

theorem derivativePartitions_empty_left {D : Type*} (ds : List D) :
    (derivativePartitions ds).filter (fun p => p.1.isEmpty) = [([], ds)] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [derivativePartitions, List.filter_map, Function.comp_def, ih]

/-- Exactly one direction is assigned to the coefficient. The remaining
directions are the same ordered tuple with that position removed. -/
theorem derivativePartitions_single_left {D : Type*} {n : ℕ} (I : Fin (n+1) → D) :
    ((derivativePartitions (List.ofFn I)).filter (fun p => decide (p.1.length = 1))) =
      List.ofFn (fun k : Fin (n+1) => ([I k], List.ofFn (k.removeNth I))) := by
  induction n with
  | zero => simp [List.ofFn_succ, derivativePartitions]
  | succ n ih =>
    rw [List.ofFn_succ (f := I), derivativePartitions, List.filter_append, List.filter_map,
      List.filter_map]
    have left : (fun p : List D × List D => decide ((I 0 :: p.1).length = 1)) =
        (fun p => p.1.isEmpty) := by
      funext p
      obtain ⟨L,R⟩ := p
      cases L <;> simp
    simp only [Function.comp_def]
    rw [left, derivativePartitions_empty_left]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [ih (fun i : Fin (n+1) => I i.succ), List.map_ofFn,
      List.ofFn_succ (f := fun k : Fin (n+2) => ([I k], List.ofFn (k.removeNth I)))]
    have remove (k : Fin (n+1)) :
        k.succ.removeNth I = Fin.cons (I 0) (k.removeNth (Fin.tail I)) := by
      change I ∘ (k.succ.succAbove) = _
      simpa only [Fin.cons_self_tail] using (Fin.cons_comp_succ_succAbove (I 0) (Fin.tail I) k)
    refine congrArg₂ List.cons ?_ ?_
    · exact congrArg (fun J => ([I 0], List.ofFn J)) (Fin.removeNth_zero I).symm
    · apply congrArg List.ofFn
      funext k
      change ([I k.succ], I 0 :: List.ofFn (k.removeNth (Fin.tail I))) =
        ([I k.succ], List.ofFn (k.succ.removeNth I))
      rw [remove, List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]

omit [NormedSpace ℝ F] in
private theorem sum_map_filter_split {D : Type*} (l : List D) (b : D → Bool) (w : D → F) :
    (l.map w).sum = ((l.filter b).map w).sum + ((l.filter (fun i => !b i)).map w).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases h : b i <;> simp [h, ih, add_assoc, add_left_comm]

omit [NormedSpace ℝ F] in
theorem derivativePartitions_nonempty_sum_split {D : Type*} {n : ℕ}
    (I : Fin (n+1) → D) (w : List D × List D → F) :
    (((derivativePartitions (List.ofFn I)).filter (fun p => !p.1.isEmpty)).map w).sum =
      (∑ k : Fin (n+1), w ([I k], List.ofFn (k.removeNth I))) +
        (((derivativePartitions (List.ofFn I)).filter (fun p => decide (2 ≤ p.1.length))).map w).sum := by
  rw [sum_map_filter_split _ (fun p => decide (p.1.length = 1)), List.filter_filter,
    List.filter_filter]
  have h₁ : (fun p : List D × List D => decide (p.1.length = 1) && !p.1.isEmpty) =
      (fun p => decide (p.1.length = 1)) := by
    funext p
    obtain ⟨L,R⟩ := p
    cases L <;> simp
  have h₂ : (fun p : List D × List D => !decide (p.1.length = 1) && !p.1.isEmpty) =
      (fun p => decide (2 ≤ p.1.length)) := by
    funext p
    obtain ⟨L,R⟩ := p
    cases L with
    | nil => simp
    | cons d L => cases L <;> simp
  rw [h₁, h₂, derivativePartitions_single_left, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem hasFDerivAt_list_sum {ι : Type*} (l : List ι) (u : ι → X → E)
    (z : X) (hu : ∀ i ∈ l, DifferentiableAt ℝ (u i) z) :
    HasFDerivAt (fun w => (l.map (fun i => u i w)).sum)
      (l.map (fun i => fderiv ℝ (u i) z)).sum z := by
  induction l with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := z) (c := (0 : E)))
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (hu i (List.mem_cons_self ..)).hasFDerivAt.fun_add (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem directional_list_sum {ι : Type*} (l : List ι) (u : ι → X → E)
    (d z : X) (hu : ∀ i ∈ l, DifferentiableAt ℝ (u i) z) :
    directional d (fun w => (l.map (fun i => u i w)).sum) z =
      (l.map (fun i => directional d (u i) z)).sum := by
  rw [directional, (hasFDerivAt_list_sum l u z hu).fderiv]
  simpa only [List.map_map, Function.comp_def, directional, ContinuousLinearMap.apply_apply] using
    (map_list_sum (apply ℝ E d) (l.map (fun i => fderiv ℝ (u i) z)))

theorem contDiffOn_list_sum {ι : Type*} (l : List ι) (u : ι → X → E)
    (hu : ∀ i ∈ l, ContDiffOn ℝ ∞ (u i) O) :
    ContDiffOn ℝ ∞ (fun w => (l.map (fun i => u i w)).sum) O := by
  induction l with
  | nil => simpa using (contDiffOn_const (c := (0 : E)))
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (hu i (List.mem_cons_self ..)).add (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

/-- Exact Leibniz formula on an open set, with all derivatives interpreted
as actual Fréchet derivatives of the original fields. -/
theorem orderedDerivative_clm_apply (hO : IsOpen O) (ds : List X)
    {a : X → E →L[ℝ] F} {u : X → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (orderedDerivative ds (fun w => a w (u w))) (fun z =>
      ((derivativePartitions ds).map (fun p =>
        orderedDerivative p.1 a z (orderedDerivative p.2 u z))).sum) O := by
  induction ds with
  | nil => intro z _; simp [orderedDerivative, derivativePartitions]
  | cons d ds ih =>
    let term (p : List X × List X) (w : X) :=
      orderedDerivative p.1 a w (orderedDerivative p.2 u w)
    have hda (p : List X × List X) := orderedDerivative_contDiffOn hO p.1 ha
    have hdu (p : List X × List X) := orderedDerivative_contDiffOn hO p.2 hu
    intro z hz
    change directional d (orderedDerivative ds (fun w => a w (u w))) z =
      ((derivativePartitions (d :: ds)).map (fun p => term p z)).sum
    rw [directional_congr hO d ih hz,
      directional_list_sum (derivativePartitions ds) term d z (fun p _ =>
        (((hda p).clm_apply (hdu p)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
    have hterm (p : List X × List X) :
        directional d (term p) z = term (d :: p.1, p.2) z + term (p.1, d :: p.2) z :=
      directional_clm_apply
        (((hda p).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
        (((hdu p).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) d
    simp only [derivativePartitions, List.map_append, List.map_map, List.sum_append,
      Function.comp_def, hterm]
    induction derivativePartitions ds with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      exact add_add_add_comm _ _ _ _

def orderedCommutator (ds : List X) (a : X → E →L[ℝ] F) (u : X → E) (z : X) : F :=
  orderedDerivative ds (fun w => a w (u w)) z - a z (orderedDerivative ds u z)

theorem orderedCommutator_contDiffOn (hO : IsOpen O) (ds : List X)
    {a : X → E →L[ℝ] F} {u : X → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (orderedCommutator ds a u) O :=
  (orderedDerivative_contDiffOn hO ds (ha.clm_apply hu)).sub
    (ha.clm_apply (orderedDerivative_contDiffOn hO ds hu))

theorem orderedCommutator_eq_sum (hO : IsOpen O) (ds : List X)
    {a : X → E →L[ℝ] F} {u : X → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (orderedCommutator ds a u) (fun z =>
      (((derivativePartitions ds).filter (fun p => !p.1.isEmpty)).map (fun p =>
        orderedDerivative p.1 a z (orderedDerivative p.2 u z))).sum) O := by
  intro z hz
  rw [orderedCommutator, orderedDerivative_clm_apply hO ds ha hu hz]
  dsimp only
  rw [sum_map_filter_split _ (fun p => p.1.isEmpty), derivativePartitions_empty_left]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, orderedDerivative]
  exact add_sub_cancel_left ..

/-- Differentiating the commutator once more gives two sums. One has an
extra derivative on the field, the other an extra derivative on the coefficient. -/
theorem directional_orderedCommutator (hO : IsOpen O) (ds : List X) (d : X)
    {a : X → E →L[ℝ] F} {u : X → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    let nonempty := (derivativePartitions ds).filter (fun p => !p.1.isEmpty)
    EqOn (directional d (orderedCommutator ds a u)) (fun z =>
      (nonempty.map (fun p => orderedDerivative p.1 a z (directional d (orderedDerivative p.2 u) z))).sum +
      (nonempty.map (fun p => directional d (orderedDerivative p.1 a) z (orderedDerivative p.2 u z))).sum) O := by
  intro nonempty z hz
  let term (p : List X × List X) (w : X) :=
    orderedDerivative p.1 a w (orderedDerivative p.2 u w)
  have hda (p : List X × List X) := orderedDerivative_contDiffOn hO p.1 ha
  have hdu (p : List X × List X) := orderedDerivative_contDiffOn hO p.2 hu
  rw [directional_congr hO d (orderedCommutator_eq_sum hO ds ha hu) hz]
  change directional d (fun w => (nonempty.map (fun p => term p w)).sum) z = _
  rw [directional_list_sum nonempty term d z (fun p _ =>
    (((hda p).clm_apply (hdu p)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
  have hterm (p : List X × List X) :
      directional d (term p) z =
        orderedDerivative p.1 a z (directional d (orderedDerivative p.2 u) z) +
          directional d (orderedDerivative p.1 a) z (orderedDerivative p.2 u z) :=
    (directional_clm_apply
      (((hda p).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      (((hdu p).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) d).trans (add_comm ..)
  simp only [hterm, List.sum_map_add]

/-- Only these terms can retain the top derivative order on the field after
one further derivative is applied to the commutator. -/
def orderedCommutatorFirst {n : ℕ} (I : Fin (n+1) → X) (d : X)
    (a : X → E →L[ℝ] F) (u : X → E) (z : X) : F :=
  ∑ k : Fin (n+1), directional (I k) a z
    (directional d (orderedDerivative (List.ofFn (k.removeNth I)) u) z)

def orderedCommutatorRemainder (ds : List X) (d : X)
    (a : X → E →L[ℝ] F) (u : X → E) (z : X) : F :=
  let parts := derivativePartitions ds
  (((parts.filter (fun p => decide (2 ≤ p.1.length))).map (fun p =>
    orderedDerivative p.1 a z (directional d (orderedDerivative p.2 u) z))).sum +
  ((parts.filter (fun p => !p.1.isEmpty)).map (fun p =>
    directional d (orderedDerivative p.1 a) z (orderedDerivative p.2 u z))).sum)

theorem directional_orderedCommutator_split (hO : IsOpen O) {n : ℕ} (I : Fin (n+1) → X) (d : X)
    {a : X → E →L[ℝ] F} {u : X → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (directional d (orderedCommutator (List.ofFn I) a u)) (fun z =>
      orderedCommutatorFirst I d a u z +
      orderedCommutatorRemainder (List.ofFn I) d a u z) O := by
  intro z hz
  have he := directional_orderedCommutator hO (List.ofFn I) d ha hu hz
  dsimp only at he
  rw [derivativePartitions_nonempty_sum_split I] at he
  simpa only [orderedCommutatorFirst, orderedCommutatorRemainder, orderedDerivative, add_assoc] using he

theorem directional_commutator_lower_orders {D : Type*} {n : ℕ} {I : Fin (n+1) → D}
    {p : List D × List D} (hp : p ∈ derivativePartitions (List.ofFn I)) :
    (2 ≤ p.1.length → p.2.length + 1 ≤ n) ∧ (0 < p.1.length → p.2.length ≤ n) := by
  have hlen := derivativePartitions_length hp
  simp only [List.length_ofFn] at hlen
  omega

end ChaplyginBlowup
