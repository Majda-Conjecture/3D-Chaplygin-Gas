import ChaplyginBlowup.AcousticOrderedEquations
import ChaplyginBlowup.AcousticFamilyCutoffSources
import ChaplyginBlowup.AcousticOrderedSource

/-! In the gradient and divergence commutators, the ℓ² bound for the highest-order terms loses only a factor linear in the order of differentiation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem spatialDirections_cons {n : ℕ} (i : Fin 3) (J : Fin n → Fin 3) :
    spatialDirections (Fin.cons i J) = spatialDirection i :: spatialDirections J := by
  unfold spatialDirections
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

omit [NormedSpace ℝ E] in
private theorem componentNorm_cons_le {n : ℕ} (W : (Fin (n+1) → Fin 3) → SpaceTime → E)
    (i : Fin 3) (z : SpaceTime) :
    componentNorm (fun J w => W (Fin.cons i J) w) z ≤ componentNorm W z := by
  unfold componentNorm
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ j : Fin 3, ∑ J : Fin n → Fin 3, ‖W (Fin.cons j J) z‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun J _ => sq_nonneg _) (Finset.mem_univ i)
    _ = _ := by
      let q (a : Fin 3 × (Fin n → Fin 3)) := ‖W (Fin.cons a.1 a.2) z‖ ^ 2
      exact (Fintype.sum_prod_type q).symm.trans
        (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 3)) _ _ (fun _ => rfl))

/-- The first-coefficient terms in any fixed spatial direction are controlled
by the actual ordered derivatives of the field at that order. -/
theorem ordered_spatial_commutator_first_bound {n : ℕ} (i : Fin 3)
    (a : SpaceTime → E →L[ℝ] F) (u : SpaceTime → E) {z : SpaceTime}
    (ha : DifferentiableAt ℝ a z) :
    componentNorm (fun (I : Fin (n+1) → Fin 3) =>
      orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u) z ≤
      ((n:ℝ)+1) * (Real.sqrt 3 * ‖fderiv ℝ (fun y : Space => a (z.1,y)) z.2‖) *
        componentNorm (fun (I : Fin (n+1) → Fin 3) => orderedDerivative (spatialDirections I) u) z := by
  obtain ⟨t,x⟩ := z
  let U (J : Fin n → Fin 3) (y : Space) :=
    directional (spatialDirection i) (orderedDerivative (spatialDirections J) u) (t,y)
  have hslice : HasFDerivAt (fun y : Space => a (t,y))
      ((fderiv ℝ a (t,x)).comp (inr ℝ ℝ Space)) x :=
    ha.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have he (j : Fin 3) : fderiv ℝ (fun y : Space => a (t,y)) x (EuclideanSpace.single j 1) =
      directional (spatialDirection j) a (t,x) := by
    rw [hslice.fderiv]
    rfl
  have h := ordered_spatial_first_coefficient_bound (fun y : Space => a (t,y)) U x
  let K (I : Fin (n+1) → Fin 3) (y : Space) :=
    ∑ k : Fin (n+1), fderiv ℝ (fun w : Space => a (t,w)) y (EuclideanSpace.single (I k) 1)
      (U (k.removeNth I) y)
  have heq : componentNorm (fun (I : Fin (n+1) → Fin 3) =>
      orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u) (t,x) =
      componentNorm K x := by
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro I _
    apply congrArg (fun w : F => ‖w‖ ^ 2)
    unfold orderedCommutatorFirst K
    simp only [he]
    rfl
  rw [heq]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hN := componentNorm_cons_le (n := n) (fun I => orderedDerivative (spatialDirections I) u) i (t,x)
  simpa only [spatialDirections_cons, orderedDerivative, componentNorm, U] using hN

def orderedCommutatorGradientFirst {n : ℕ} (I : Fin (n+1) → Fin 3)
    (a : SpaceTime → E →L[ℝ] ℝ) (u : SpaceTime → E) (z : SpaceTime) : Space :=
  ∑ i : Fin 3, orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u z • axis i

def orderedCommutatorDivergenceFirst {n : ℕ} (I : Fin (n+1) → Fin 3)
    (a : SpaceTime → E →L[ℝ] Space) (u : SpaceTime → E) (z : SpaceTime) : ℝ :=
  ∑ i : Fin 3, orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u z i

theorem spatialGradient_orderedCommutator_split {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (I : Fin (n+1) → Fin 3) {a : SpaceTime → E →L[ℝ] ℝ} {u : SpaceTime → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    let ds := spatialDirections I
    EqOn (spatialGradient (orderedCommutator ds a u)) (fun z =>
      orderedCommutatorGradientFirst I a u z +
        ∑ i : Fin 3, orderedCommutatorRemainder ds (spatialDirection i) a u z • axis i) O := by
  intro ds z hz
  let V := spatialGradient (orderedCommutator ds a u) z
  have hv : ∑ i : Fin 3, V i • axis i = V := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr V
  have hd := ((orderedCommutator_contDiffOn hO ds ha hu).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  change V = _
  rw [← hv]
  have hcoord (i : Fin 3) : V i =
      orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u z +
      orderedCommutatorRemainder ds (spatialDirection i) a u z :=
    (spatialGradient_coordinate hd i).trans
      (directional_orderedCommutator_split hO (fun k => spatialDirection (I k)) (spatialDirection i) ha hu hz)
  simp only [hcoord, add_smul, Finset.sum_add_distrib, orderedCommutatorGradientFirst]

theorem spatialDivergence_orderedCommutator_split {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (I : Fin (n+1) → Fin 3) {a : SpaceTime → E →L[ℝ] Space} {u : SpaceTime → E}
    (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ u O) :
    let ds := spatialDirections I
    EqOn (spatialDivergence (orderedCommutator ds a u)) (fun z =>
      orderedCommutatorDivergenceFirst I a u z +
        ∑ i : Fin 3, orderedCommutatorRemainder ds (spatialDirection i) a u z i) O := by
  intro ds z hz
  have hd := ((orderedCommutator_contDiffOn hO ds ha hu).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [spatialDivergence, divergence_spatial_eq hd]
  have hdir (i : Fin 3) : fderiv ℝ (orderedCommutator ds a u) z (0,axis i) =
      orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u z +
      orderedCommutatorRemainder ds (spatialDirection i) a u z :=
    directional_orderedCommutator_split hO (fun k => spatialDirection (I k)) (spatialDirection i) ha hu hz
  simp only [hdir, PiLp.add_apply, Finset.sum_add_distrib, orderedCommutatorDivergenceFirst]

omit [NormedSpace ℝ F] in
private theorem componentNorm_finset_sum_le {ι A : Type*} [Fintype A]
    (s : Finset ι) (u : ι → A → SpaceTime → F) (z : SpaceTime) :
    componentNorm (fun a w => ∑ i ∈ s, u i a w) z ≤ ∑ i ∈ s, componentNorm (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [componentNorm]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (componentNorm_add_le _ _ _).trans (add_le_add_right ih _)

theorem ordered_commutator_gradient_first_bound {n : ℕ}
    (a : SpaceTime → E →L[ℝ] ℝ) (u : SpaceTime → E) {z : SpaceTime}
    (ha : DifferentiableAt ℝ a z) :
    componentNorm (fun (I : Fin (n+1) → Fin 3) => orderedCommutatorGradientFirst I a u) z ≤
      3 * (((n:ℝ)+1) * (Real.sqrt 3 * ‖fderiv ℝ (fun y : Space => a (z.1,y)) z.2‖) *
        componentNorm (fun (I : Fin (n+1) → Fin 3) => orderedDerivative (spatialDirections I) u) z) := by
  let W (i : Fin 3) (I : Fin (n+1) → Fin 3) :=
    orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u
  refine (componentNorm_finset_sum_le Finset.univ (fun i I w => W i I w • axis i) z).trans ?_
  have h (i : Fin 3) : componentNorm (fun I w => W i I w • axis i) z ≤ componentNorm (W i) z := by
    apply componentNorm_mono
    intro I
    simp [norm_smul, axis, PiLp.norm_single]
  exact (Finset.sum_le_sum (fun i _ => (h i).trans
      (ordered_spatial_commutator_first_bound i a u ha))).trans_eq (by simp [nsmul_eq_mul])

theorem ordered_commutator_divergence_first_bound {n : ℕ}
    (a : SpaceTime → E →L[ℝ] Space) (u : SpaceTime → E) {z : SpaceTime}
    (ha : DifferentiableAt ℝ a z) :
    componentNorm (fun (I : Fin (n+1) → Fin 3) => orderedCommutatorDivergenceFirst I a u) z ≤
      3 * (((n:ℝ)+1) * (Real.sqrt 3 * ‖fderiv ℝ (fun y : Space => a (z.1,y)) z.2‖) *
        componentNorm (fun (I : Fin (n+1) → Fin 3) => orderedDerivative (spatialDirections I) u) z) := by
  let W (i : Fin 3) (I : Fin (n+1) → Fin 3) :=
    orderedCommutatorFirst (fun k => spatialDirection (I k)) (spatialDirection i) a u
  refine (componentNorm_finset_sum_le Finset.univ (fun i I w => W i I w i) z).trans ?_
  have h (i : Fin 3) : componentNorm (fun I w => W i I w i) z ≤ componentNorm (W i) z :=
    componentNorm_mono (fun I => PiLp.norm_apply_le (W i I z) i)
  exact (Finset.sum_le_sum (fun i _ => (h i).trans
      (ordered_spatial_commutator_first_bound i a u ha))).trans_eq (by simp [nsmul_eq_mul])

end ChaplyginBlowup.Acoustic
