import ChaplyginBlowup.AcousticFiniteRegularisedEnergy
import ChaplyginBlowup.SlabOperatorCalculus
import ChaplyginBlowup.TimeSpatialMollifierWeakLimit

/-! Passage of the actual finite spatial principal commutators to the weak
space-time limit of the acoustic Friedrichs fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem exists_commutatorInputWord {m : ℕ} (w : List (Fin 3)) (hw : w.length ≤ m) (i : Fin 3)
    (p : {p // p ∈ commutatorPartitions (w.map axis)}) :
    ∃ a : AcousticCoordinateWord m, a.directions = axis i::p.val.2 := by
  have hp := (congrArg (fun s : List (List Space × List Space) => p.val ∈ s)
    (commutatorPartitions_map axis w)).mp p.property
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
  have hLen : (i::q.2).length ≤ m := Nat.succ_le_of_lt ((commutatorPartitions_right_length hq).trans_le hw)
  refine ⟨AcousticCoordinateWord.ofList (i::q.2) hLen,?_⟩
  rw [AcousticCoordinateWord.directions_ofList,List.map_cons]
  exact congrArg (List.cons (axis i)) (congrArg Prod.snd he)

/-- The actual coordinate word in the differentiated field term of a
nonempty principal partition. -/
def AcousticCoordinateWord.commutatorInput {m : ℕ} (w : List (Fin 3)) (hw : w.length ≤ m) (i : Fin 3)
    (p : {p // p ∈ commutatorPartitions (w.map axis)}) : AcousticCoordinateWord m :=
  (exists_commutatorInputWord w hw i p).choose

theorem AcousticCoordinateWord.commutatorInput_directions {m : ℕ} (w : List (Fin 3)) (hw : w.length ≤ m)
    (i : Fin 3) (p : {p // p ∈ commutatorPartitions (w.map axis)}) :
    (AcousticCoordinateWord.commutatorInput w hw i p).directions = axis i::p.val.2 :=
  (exists_commutatorInputWord w hw i p).choose_spec

/-- The principal commutator on the limiting finite jet, evaluated using
the unchanged Leibniz partitions. -/
def acousticFinitePrincipalCommutator {m : ℕ}
    (A : ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
    (U : AcousticCoordinateWord m → EnergySpace) (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ m) :
    EnergySpace := ((commutatorPartitions (w.map axis)).attach.map fun p => A p.val.1 (by
      have h := derivativePartitions_length (List.mem_filter.mp p.property).1
      simp only [List.length_map] at h
      omega) (U (AcousticCoordinateWord.commutatorInput w hw i p))).sum

@[simp] theorem acousticFinitePrincipalCommutator_nil {m : ℕ}
    (A : ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
    (U : AcousticCoordinateWord m → EnergySpace) (i : Fin 3) :
    acousticFinitePrincipalCommutator A U i [] (Nat.zero_le m) = 0 := rfl

private theorem ae_list_timeL2_sum {T : ℝ} {P : Type*} (X : P → TimeL2 T EnergySpace)
    (f : P → ℝ → EnergySpace) (hf : ∀ p, (X p : ℝ → EnergySpace) =ᵐ[timeMeasure T] f p)
    (s : List P) : ((s.map X).sum : ℝ → EnergySpace) =ᵐ[timeMeasure T]
      fun t => (s.map (fun p => f p t)).sum := by
  induction s with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    filter_upwards [Lp.coeFn_zero (E := EnergySpace) (p := 2) (μ := timeMeasure T)] with t ht
    exact ht
  | cons p s ih =>
    simp only [List.map_cons,List.sum_cons]
    filter_upwards [Lp.coeFn_add (X p) (s.map X).sum,hf p,ih] with t h₁ h₂ h₃
    change (X p+(s.map X).sum) t = X p t+(s.map X).sum t at h₁
    exact h₁.trans (congrArg₂ (·+·) h₂ h₃)

set_option maxHeartbeats 9500000 in
/-- Each nonempty coefficient word pairs with one derivative of the field
subword. The field order is bounded by the length of the output word. -/
theorem exists_acousticFinite_principalCommutator_weakLimit {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    (A : Icc (0:ℝ) T → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
    (hAc : ∀ l hl, Continuous (fun t => A t l hl)) (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ m)
    (J : ℕ → List Space → ℝ → EnergySpace)
    (hJw : ∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t))
    (U₂ : ℕ → AcousticCoordinateWord m → TimeL2 T EnergySpace)
    (hU₂ : ∀ n a, (U₂ n a : ℝ → EnergySpace) =ᵐ[timeMeasure T] J n a.directions)
    {l : Filter ℕ} (hle : l ≤ atTop) (U : AcousticCoordinateWord m → TimeL2 T EnergySpace)
    {C : ℝ} (hC : ∀ n a, ‖U₂ n a‖ ≤ C)
    (hU : ∀ a φ, Tendsto (fun n => ⟪U₂ n a,φ⟫) l (𝓝 ⟪U a,φ⟫)) :
    ∃ (F : ℕ → TimeL2 T EnergySpace) (f : TimeL2 T EnergySpace) (B : ℝ),
      (∀ n, (F n : ℝ → EnergySpace) =ᵐ[timeMeasure T] fun t =>
        finiteOrderedJetCommutator (A (projIcc 0 T hT t))
          (fun k => spatialMollifierDerivative n (axis i) (J n k t)) (w.map axis)
          (by simpa only [List.length_map] using hw)) ∧
      ((f : ℝ → EnergySpace) =ᵐ[timeMeasure T] fun t =>
        acousticFinitePrincipalCommutator (A (projIcc 0 T hT t)) (fun a => U a t) i w hw) ∧
      (∀ n, ‖F n‖ ≤ B) ∧ ∀ φ, Tendsto (fun n => ⟪F n,φ⟫) l (𝓝 ⟪f,φ⟫) := by
  classical
  let μ := timeMeasure T
  let I := Icc (0:ℝ) T
  let clip (t : ℝ) : I := projIcc 0 T hT t
  let k := w.map axis
  let P := {p // p ∈ commutatorPartitions k}
  let parts : List P := (commutatorPartitions k).attach
  have hLen (p : P) : p.val.1.length ≤ m := by
    have h := derivativePartitions_length (List.mem_filter.mp p.property).1
    simp only [k,List.length_map] at h
    omega
  have hShort (p : P) : p.val.2.length < m := by
    have h := commutatorPartitions_right_length p.property
    have h' : p.val.2.length < w.length := by simpa only [k,List.length_map] using h
    exact h'.trans_le hw
  let a (p : P) := AcousticCoordinateWord.commutatorInput w hw i p
  have ha (p : P) : (a p).directions = axis i::p.val.2 :=
    AcousticCoordinateWord.commutatorInput_directions w hw i p
  choose M hM using fun p : P => exists_timeOperator_action (T := T)
    (fun t => A (clip t) p.val.1 (hLen p))
    (((hAc p.val.1 (hLen p)).comp continuous_projIcc).continuousOn)
  let X (n : ℕ) (p : P) := M p (timeL2_spatialMollifier T n (U₂ n (a p)))
  let Y (p : P) := M p (U (a p))
  let term (n : ℕ) (p : P) (t : ℝ) := A (clip t) p.val.1 (hLen p)
    (spatialMollifierDerivative n (axis i) (J n p.val.2 t))
  have hTime : ∀ᵐ t ∂μ, t ∈ I :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hX (n : ℕ) (p : P) : (X n p : ℝ → EnergySpace) =ᵐ[μ] term n p := by
    filter_upwards [hM p (timeL2_spatialMollifier T n (U₂ n (a p))),
      (spatialMollifier n).coeFn_compLpL (μ := μ) (U₂ n (a p)),hU₂ n (a p),hTime]
      with t h₁ h₂ h₃ ht
    change timeL2_spatialMollifier T n (U₂ n (a p)) t = spatialMollifier n (U₂ n (a p) t) at h₂
    change U₂ n (a p) t = J n (a p).directions t at h₃
    rw [h₁,h₂,h₃,ha]
    unfold term
    rw [spatialMollifierDerivative_eq_of_weakDerivative n (hJw n ⟨t,ht⟩ p.val.2 (axis i) (hShort p))]
  have hBound (n : ℕ) (p : P) : ‖X n p‖ ≤ ‖M p‖*C :=
    ((M p).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_timeL2_spatialMollifier_apply_le T n _).trans (hC n _)) (norm_nonneg _))
  have hLim (p : P) (φ : TimeL2 T EnergySpace) :
      Tendsto (fun n => ⟪X n p,φ⟫) l (𝓝 ⟪Y p,φ⟫) := by
    simpa only [X,Y,adjoint_inner_right] using
      tendsto_inner_timeL2_spatialMollifier_of_weak hle (fun n => hC n (a p)) (hU (a p)) ((M p).adjoint φ)
  have hSumBound (n : ℕ) (s : List P) : ‖(s.map (X n)).sum‖ ≤ (s.map (fun p => ‖M p‖*C)).sum := by
    induction s with
    | nil => simp
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons] using
        (norm_add_le (X n p) (s.map (X n)).sum).trans (add_le_add (hBound n p) ih)
  have hSumLim (φ : TimeL2 T EnergySpace) (s : List P) :
      Tendsto (fun n => ⟪(s.map (X n)).sum,φ⟫) l (𝓝 ⟪(s.map Y).sum,φ⟫) := by
    induction s with
    | nil => simp only [List.map_nil,List.sum_nil,inner_zero_left]; exact tendsto_const_nhds
    | cons p s ih => simpa only [List.map_cons,List.sum_cons,inner_add_left] using (hLim p φ).add ih
  have hLimRep := ae_list_timeL2_sum Y (fun p t => A (clip t) p.val.1 (hLen p) (U (a p) t))
    (fun p => hM p (U (a p))) parts
  refine ⟨fun n => (parts.map (X n)).sum,(parts.map Y).sum,(parts.map (fun p => ‖M p‖*C)).sum,
    ?_,hLimRep,fun n => hSumBound n parts,fun φ => hSumLim φ parts⟩
  intro n
  filter_upwards [ae_list_timeL2_sum (X n) (term n) (hX n) parts] with t ht
  rw [ht]
  simp only [finiteOrderedJetCommutator,List.pmap_eq_map_attach,parts,term,k,clip] <;> rfl

end ChaplyginBlowup.Acoustic
