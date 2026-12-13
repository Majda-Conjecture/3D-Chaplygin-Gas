import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SpatialWeakCommutator
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The differentiated sound equation uses finite polynomials in the
same spatial jets for both classical solutions and Friedrichs approximations. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

def soundJetProduct (i : Fin 3) (l j : List (Fin 3)) (U : List (Fin 3) → AcousticFibre) :
    AcousticFibre :=
  soundPrincipal (axis i) ((if l = [] then soundRest else 0)+U l) (U (j ++ [i]))

def soundPhysicalDirection (i : Fin 3) (l : List (Fin 3)) (U : List (Fin 3) → AcousticFibre) :
    AcousticFibre :=
  soundJetProduct i [] l U + ((commutatorPartitions l).map fun p =>
    soundJetProduct i p.1 p.2 U).sum

def soundPhysicalRHS (l : List (Fin 3)) (U : List (Fin 3) → AcousticFibre) : AcousticFibre :=
  ∑ i : Fin 3, soundPhysicalDirection i l U

theorem soundPhysicalRHS_nil (U : List (Fin 3) → AcousticFibre) :
    soundPhysicalRHS [] U = ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+U []) (U [i]) := by
  simp [soundPhysicalRHS,soundPhysicalDirection,commutatorPartitions,derivativePartitions,soundJetProduct]

private theorem derivativePartitions_map_eq {D E : Type*} (f : D → E) (l : List D) :
    derivativePartitions (l.map f) =
      (derivativePartitions l).map fun p => (p.1.map f,p.2.map f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,derivativePartitions,ih,List.map_append,List.map_map,Function.comp_def]

theorem commutatorPartitions_map_eq {D E : Type*} (f : D → E) (l : List D) :
    commutatorPartitions (l.map f) =
      (commutatorPartitions l).map fun p => (p.1.map f,p.2.map f) := by
  simp [commutatorPartitions,derivativePartitions_map_eq,List.filter_map,Function.comp_def]

theorem continuous_soundPhysicalRHS {A : Type*} [TopologicalSpace A]
    (U : List (Fin 3) → A → AcousticFibre) (h : ∀ j, Continuous (U j)) (l : List (Fin 3)) :
    Continuous (fun a => soundPhysicalRHS l (fun j => U j a)) := by
  have hTerm (i : Fin 3) (j k : List (Fin 3)) :
      Continuous (fun a => soundJetProduct i j k (fun r => U r a)) :=
    ((soundPrincipal (axis i)).continuous.comp ((h j).const_add _)).clm_apply (h (k ++ [i]))
  have hSum (i : Fin 3) (L : List (List (Fin 3) × List (Fin 3))) :
      Continuous (fun a => (L.map fun p => soundJetProduct i p.1 p.2 (fun j => U j a)).sum) := by
    induction L with
    | nil => simpa only [List.map_nil,List.sum_nil] using continuous_const
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hTerm i p.1 p.2).add ih
  exact continuous_finsetSum _ fun i _ => (hTerm i [] l).add (hSum i (commutatorPartitions l))

theorem contDiffOn_soundPhysicalRHS {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {n : ℕ∞ω}
    (U : List (Fin 3) → X → AcousticFibre) (h : ∀ l, ContDiffOn ℝ n (U l) s)
    (l : List (Fin 3)) : ContDiffOn ℝ n (fun x => soundPhysicalRHS l (fun j => U j x)) s := by
  have hTerm (i : Fin 3) (j k : List (Fin 3)) :
      ContDiffOn ℝ n (fun x => soundJetProduct i j k (fun r => U r x)) s :=
    ((soundPrincipal (axis i)).contDiff.comp_contDiffOn (contDiffOn_const.add (h j))).clm_apply
      (h (k ++ [i]))
  have hList (i : Fin 3) (J : List (List (Fin 3) × List (Fin 3))) :
      ContDiffOn ℝ n (fun x => (J.map fun p => soundJetProduct i p.1 p.2 (fun j => U j x)).sum) s := by
    induction J with
    | nil => simpa only [List.map_nil,List.sum_nil] using contDiffOn_const
    | cons p J ih =>
      simpa only [List.map_cons,List.sum_cons] using (hTerm i p.1 p.2).add ih
  exact ContDiffOn.sum (fun i _ => (hTerm i [] l).add (hList i (commutatorPartitions l)))

def soundSpatialDifferential (u : Fin 3 → AcousticFibre) : Space →L[ℝ] AcousticFibre :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (u i)

theorem soundSpatialDifferential_apply (u : Fin 3 → AcousticFibre) (x : Space) :
    soundSpatialDifferential u x = ∑ i : Fin 3, x i • u i := by
  simp only [soundSpatialDifferential,sum_apply,smulRight_apply] <;> rfl

theorem soundSpatialDifferential_axis (u : Fin 3 → AcousticFibre) (i : Fin 3) :
    soundSpatialDifferential u (axis i) = u i := by
  simp [soundSpatialDifferential_apply,axis,PiLp.single_apply,Finset.sum_ite_eq']

theorem soundSpatialDifferential_eq_of_axes (A : Space →L[ℝ] AcousticFibre)
    (u : Fin 3 → AcousticFibre) (h : ∀ i, A (axis i) = u i) :
    A = soundSpatialDifferential u := by
  ext x
  have hx : (∑ i : Fin 3, x i • axis i) = x := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  conv_lhs => rw [← hx]
  simp only [map_sum,map_smul,h,soundSpatialDifferential_apply]

theorem soundSpatialDifferential_sub_le (u v : Fin 3 → AcousticFibre) :
    ‖soundSpatialDifferential u-soundSpatialDifferential v‖ ≤ ∑ i : Fin 3, ‖u i-v i‖ := by
  apply opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  rw [sub_apply,soundSpatialDifferential_apply,soundSpatialDifferential_apply,
    ← Finset.sum_sub_distrib,Finset.sum_mul]
  simp only [← smul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_comm ‖u i-v i‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)

def soundJetDifferential (l : List (Fin 3)) (Z : List (Fin 3) → AcousticFibre) :
    SpaceTime →L[ℝ] AcousticFibre :=
  (fst ℝ ℝ Space).smulRight (soundPhysicalRHS l Z) +
    (soundSpatialDifferential (fun i => Z (i :: l))).comp (snd ℝ ℝ Space)

set_option maxHeartbeats 9000000 in
theorem soundPhysical_contDiffOn_of_joint_derivatives {S : Set SpaceTime}
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hC : ∀ l, ContinuousOn (Z l) S)
    (hD : ∀ l z, z ∈ S → HasFDerivWithinAt (Z l)
      (soundJetDifferential l (fun j => Z j z)) S z) (l : List (Fin 3)) :
    ContDiffOn ℝ ∞ (Z l) S := by
  have hSmooth (n : ℕ) (l : List (Fin 3)) : ContDiffOn ℝ n (Z l) S := by
    induction n generalizing l with
    | zero => exact contDiffOn_zero.mpr (hC l)
    | succ n ih =>
      have hP : ContDiffOn ℝ n (fun z => soundPhysicalRHS l (fun j => Z j z)) S :=
        contDiffOn_soundPhysicalRHS Z ih l
      have hX : ContDiffOn ℝ n (fun z => soundSpatialDifferential (fun i => Z (i :: l) z)) S := by
        unfold soundSpatialDifferential
        apply ContDiffOn.sum
        intro i _
        exact ((smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
          (ih (i :: l)))
      have hA : ContDiffOn ℝ n (fun z => soundJetDifferential l (fun j => Z j z)) S :=
        ((smulRightL ℝ SpaceTime AcousticFibre (fst ℝ ℝ Space)).contDiff.comp_contDiffOn hP).add
          (hX.clm_comp contDiffOn_const)
      rw [Nat.cast_succ]
      apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
      intro z hz
      refine ⟨S,?_,by simp,_,hD l,hA⟩
      simpa only [insert_eq_of_mem hz] using (self_mem_nhdsWithin : S ∈ 𝓝[S] z)
  exact contDiffOn_infty.mpr (fun n => hSmooth n l)

theorem norm_sound_clm_eval_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F) (u v : E) :
    ‖A u-B v‖ ≤ ‖A‖*‖u-v‖+‖A-B‖*‖v‖ := by
  rw [show A u-B v = A (u-v)+(A-B) v by rw [map_sub,sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ((A-B).le_opNorm _))

private theorem tendstoUniformly_clm_eval_of_bounds {X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℕ → X → E →L[ℝ] F} {B : X → E →L[ℝ] F}
    {u : ℕ → X → E} {v : X → E}
    (hA : TendstoUniformly A B atTop) (hu : TendstoUniformly u v atTop) {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ x, ‖B x‖ ≤ M) (hv : ∀ x, ‖v x‖ ≤ M) :
    TendstoUniformly (fun n x => A n x (u n x)) (fun x => B x (v x)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let δ := ε/(4*(M+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp hA 1 zero_lt_one,
    Metric.tendstoUniformly_iff.mp hA δ hδ,
    Metric.tendstoUniformly_iff.mp hu δ hδ] with n h1 h2 h3 x
  have hNorm₁ : ‖A n x-B x‖ < 1 := by simpa only [dist_comm,dist_eq_norm] using h1 x
  have hNorm₂ : ‖A n x-B x‖ ≤ δ := by simpa only [dist_comm,dist_eq_norm] using (h2 x).le
  have hNorm₃ : ‖u n x-v x‖ ≤ δ := by simpa only [dist_comm,dist_eq_norm] using (h3 x).le
  have hNorm : ‖A n x‖ ≤ M+1 := by
    rw [show A n x = (A n x-B x)+B x by abel]
    exact (norm_add_le _ _).trans ((add_le_add hNorm₁.le (hB x)).trans_eq (add_comm _ _))
  rw [dist_comm,dist_eq_norm]
  calc
    _ ≤ ‖A n x‖*‖u n x-v x‖+‖A n x-B x‖*‖v x‖ := norm_sound_clm_eval_sub_le .. 
    _ ≤ (M+1)*δ+δ*(M+1) := add_le_add
      (mul_le_mul hNorm hNorm₃ (norm_nonneg _) (by positivity))
      (mul_le_mul hNorm₂ ((hv x).trans (by linarith)) (norm_nonneg _) hδ.le)
    _ = ε/2 := by dsimp only [δ]; field_simp [show M+1 ≠ 0 by positivity] <;> ring
    _ < ε := half_lt_self hε

theorem tendstoUniformly_soundPhysicalRHS {X : Type*}
    (F : ℕ → List (Fin 3) → X → AcousticFibre) (Z : List (Fin 3) → X → AcousticFibre)
    (hF : ∀ l, TendstoUniformly (fun n => F n l) (Z l) atTop)
    (hZ : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Z l x‖ ≤ C) (l : List (Fin 3)) :
    TendstoUniformly (fun n x => soundPhysicalRHS l (fun j => F n j x))
      (fun x => soundPhysicalRHS l (fun j => Z j x)) atTop := by
  have hTerm (i : Fin 3) (j k : List (Fin 3)) :
      TendstoUniformly (fun n x => soundJetProduct i j k (fun m => F n m x))
        (fun x => soundJetProduct i j k (fun m => Z m x)) atTop := by
    let s := if j = [] then soundRest else 0
    let L := soundPrincipal (axis i)
    obtain ⟨C,hC,hCz⟩ := hZ j
    obtain ⟨D,hD,hDz⟩ := hZ (k ++ [i])
    let M := ‖L‖*(‖s‖+C)+D
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hA : TendstoUniformly (fun n x => L (s+F n j x)) (fun x => L (s+Z j x)) atTop := by
      apply L.uniformContinuous.comp_tendstoUniformly
      have hs : TendstoUniformly (fun (_ : ℕ) (_ : X) => s) (fun _ => s) atTop :=
        tendsto_const_nhds.tendstoUniformly_const
      exact hs.add (hF j)
    apply tendstoUniformly_clm_eval_of_bounds hA (hF (k ++ [i])) hM _ _
    · intro x
      exact ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (hCz x)))
          (norm_nonneg _))).trans (le_add_of_nonneg_right hD)
    · intro x
      exact (hDz x).trans (le_add_of_nonneg_left (by positivity))
  have hList (i : Fin 3) (L : List (List (Fin 3) × List (Fin 3))) :
      TendstoUniformly (fun n x => (L.map fun p => soundJetProduct i p.1 p.2 (fun j => F n j x)).sum)
        (fun x => (L.map fun p => soundJetProduct i p.1 p.2 (fun j => Z j x)).sum) atTop := by
    induction L with
    | nil => simpa only [List.map_nil,List.sum_nil] using
        (tendsto_const_nhds (x := (0:AcousticFibre))).tendstoUniformly_const
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hTerm i p.1 p.2).add ih
  have hDir (i : Fin 3) :
      TendstoUniformly (fun n x => soundPhysicalDirection i l (fun j => F n j x))
        (fun x => soundPhysicalDirection i l (fun j => Z j x)) atTop :=
    (hTerm i [] l).add (hList i (commutatorPartitions l))
  have hSum (s : Finset (Fin 3)) :
      TendstoUniformly (fun n x => ∑ i ∈ s, soundPhysicalDirection i l (fun j => F n j x))
        (fun x => ∑ i ∈ s, soundPhysicalDirection i l (fun j => Z j x)) atTop := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (tendsto_const_nhds (x := (0:AcousticFibre))).tendstoUniformly_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hDir i).add ih
  exact hSum Finset.univ

set_option maxHeartbeats 7300000 in
theorem tendstoUniformlyOn_soundJetDifferential {S : Set SpaceTime}
    (F : ℕ → List (Fin 3) → SpaceTime → AcousticFibre)
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hF : ∀ l, TendstoUniformlyOn (fun n => F n l) (Z l) atTop S)
    (hZ : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ‖Z l z‖ ≤ C)
    (l : List (Fin 3)) :
    TendstoUniformlyOn (fun n z => soundJetDifferential l (fun j => F n j z))
      (fun z => soundJetDifferential l (fun j => Z j z)) atTop S := by
  let P := smulRightL ℝ SpaceTime AcousticFibre (fst ℝ ℝ Space)
  let Q := (compL ℝ SpaceTime Space AcousticFibre).flip (snd ℝ ℝ Space)
  have hP := tendstoUniformly_soundPhysicalRHS
    (fun n j (z : S) => F n j z) (fun j (z : S) => Z j z)
    (fun j => tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hF j))
    (fun j => by obtain ⟨C,hC,h⟩ := hZ j; exact ⟨C,hC,fun z => h z z.property⟩) l
  have hP' := P.uniformContinuous.comp_tendstoUniformly hP
  let L (i : Fin 3) := smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i)
  have hX (I : Finset (Fin 3)) :
      TendstoUniformly (fun n (z : S) => ∑ i ∈ I, L i (F n (i :: l) z))
        (fun z => ∑ i ∈ I, L i (Z (i :: l) z)) atTop := by
    induction I using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds (x := (0 : Space →L[ℝ] AcousticFibre))).tendstoUniformly_const
    | insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((L i).uniformContinuous.comp_tendstoUniformly
        (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hF (i :: l)))).add ih
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact hP'.add (Q.uniformContinuous.comp_tendstoUniformly (hX Finset.univ))

end ChaplyginBlowup.Acoustic
