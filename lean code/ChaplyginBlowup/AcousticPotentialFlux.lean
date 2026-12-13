import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticLowerCoefficient
import ChaplyginBlowup.SpatialGradientAssembly
import ChaplyginBlowup.SpatialWeakProduct
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! The scalar potential flux has a genuine spatial weak gradient whenever
the energy field has genuine first spatial weak derivatives. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Filter
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz Newtonian

private theorem axis_sum_coordinates (f : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 3, f i • axis i) j = f j := by
  let z : Space := WithLp.toLp 2 f
  have h : ∑ i : Fin 3, z i • axis i = z := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  exact congrArg (fun x : Space => x j) h

set_option maxHeartbeats 3300000 in
/-- On curl-free fields the vector equation is exactly the spatial gradient
of the scalar potential flux. All quantities are in the physical coordinates. -/
theorem acousticGenerator_vector_eq
    (c d : ℝ) (v k : Space) (A : Space →L[ℝ] Space)
    (u : AcousticFibre) (du : Fin 3 → AcousticFibre)
    (hCurl : ∀ i j, (du j).snd i = (du i).snd j) :
    ((∑ i : Fin 3, acousticPrincipal (axis i) c v (du i)) + acousticLower d k A u).snd =
      ∑ i : Fin 3, (c*(du i).fst - ⟪v,(du i).snd⟫ +
        (k i*u.fst - ⟪A (axis i),u.snd⟫)) • axis i := by
  let L := WithLp.sndL 2 ℝ ℝ Space
  have hV : ∑ i : Fin 3, v i • axis i = v := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hAdv : (∑ i : Fin 3, v i • (du i).snd) = ∑ i : Fin 3, ⟪v,(du i).snd⟫ • axis i := by
    apply PiLp.ext
    intro j
    change (∑ i : Fin 3, v i • (du i).snd) j = (∑ i : Fin 3, ⟪v,(du i).snd⟫ • axis i) j
    rw [axis_sum_coordinates,← inner_axis (∑ i : Fin 3, v i • (du i).snd) j,sum_inner]
    calc
      _ = ⟪∑ i : Fin 3, v i • axis i,(du j).snd⟫ := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm ((du j).snd) (axis i),
          inner_axis,inner_axis,hCurl i j]
      _ = _ := by rw [hV]
  have hK : u.fst • k = ∑ i : Fin 3, (k i*u.fst) • axis i := by
    have h : ∑ i : Fin 3, k i • axis i = k := by
      simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr k
    calc
      _ = u.fst • (∑ i : Fin 3, k i • axis i) := congrArg (fun z : Space => u.fst • z) h.symm
      _ = _ := by simp only [Finset.smul_sum,smul_smul,mul_comm u.fst]
  have hAdj : A.adjoint u.snd = ∑ i : Fin 3, ⟪A (axis i),u.snd⟫ • axis i := by
    apply PiLp.ext
    intro j
    change (A.adjoint u.snd) j = (∑ i : Fin 3, ⟪A (axis i),u.snd⟫ • axis i) j
    rw [axis_sum_coordinates,← inner_axis (A.adjoint u.snd),adjoint_inner_left,real_inner_comm]
  have h₁ (i : Fin 3) :
      L (acousticPrincipal (axis i) c v (du i)) =
        -(v i • (du i).snd) + (c*(du i).fst) • axis i := by
    rw [acousticPrincipal_apply,map_add,map_smul,map_smul,inner_axis,neg_smul]
    change _ + c • ((du i).fst • axis i) = _
    rw [smul_smul]
    rfl
  have h₂ : L (acousticLower d k A u) = u.fst • k - A.adjoint u.snd := by
    rw [acousticLower_apply]
    rfl
  change L ((∑ i : Fin 3, acousticPrincipal (axis i) c v (du i)) + acousticLower d k A u) = _
  rw [map_add,map_sum]
  simp only [h₁,h₂,Finset.sum_add_distrib,Finset.sum_neg_distrib,hAdv,hK,hAdj,add_smul,
    sub_smul,Finset.sum_sub_distrib]
  abel

private def potentialScalarInsert : ℝ →L[ℝ] AcousticFibre :=
  energyPairMap.comp (inl ℝ ℝ Space)

private def potentialSoundMap : ℝ →L[ℝ] (AcousticFibre →L[ℝ] AcousticFibre) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (potentialScalarInsert.comp (WithLp.fstL 2 ℝ ℝ Space))

private def potentialAdvectionMap : Space →L[ℝ] (AcousticFibre →L[ℝ] AcousticFibre) :=
  ((ContinuousLinearMap.compL ℝ AcousticFibre ℝ AcousticFibre) potentialScalarInsert).comp
    (((ContinuousLinearMap.compL ℝ AcousticFibre Space ℝ).flip (WithLp.sndL 2 ℝ ℝ Space)).comp
      (innerSL ℝ (E := Space)))

/-- Lift the actual scalar flux cσ − v⋅q to the scalar component of the
acoustic energy fibre so that the existing weak product rule applies. -/
def acousticPotentialCoefficient (c : ℝ) (v : Space) : AcousticFibre →L[ℝ] AcousticFibre :=
  potentialSoundMap c - potentialAdvectionMap v

private theorem acousticPotentialCoefficient_norm_le (b : ℝ) (u : Space) :
    ‖acousticPotentialCoefficient b u‖ ≤ ‖potentialSoundMap‖ * |b| + ‖potentialAdvectionMap‖ * ‖u‖ := by
  apply (norm_sub_le _ _).trans
  exact add_le_add (by rw [← Real.norm_eq_abs]; exact potentialSoundMap.le_opNorm b)
    (potentialAdvectionMap.le_opNorm u)

theorem acousticPotentialCoefficient_lipschitzOn {I : Set ℝ}
    {c : ℝ → Space → ℝ} {v : ℝ → Space → Space}
    (h : ∀ t, MemLp (fun x => acousticPotentialCoefficient (c t x) (v t x)) ∞ (volume : Measure Space))
    {Lc Lv : ℝ≥0}
    (hc : ∀ t ∈ I, ∀ s ∈ I, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hv : ∀ t ∈ I, ∀ s ∈ I, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) :
    LipschitzOnWith (‖potentialSoundMap‖₊*Lc + ‖potentialAdvectionMap‖₊*Lv)
      (fun t => spatialCoefficientL2 (h t)) I := by
  apply spatialCoefficientL2_lipschitzOn h
  intro t ht s hs
  exact Eventually.of_forall fun x => calc
    _ = ‖acousticPotentialCoefficient (c t x-c s x) (v t x-v s x)‖ := by
      congr 1
      simp only [acousticPotentialCoefficient,map_sub]
      abel
    _ ≤ ‖potentialSoundMap‖ * |c t x-c s x| + ‖potentialAdvectionMap‖ * ‖v t x-v s x‖ :=
      acousticPotentialCoefficient_norm_le _ _
    _ ≤ ‖potentialSoundMap‖ * (Lc*dist t s) + ‖potentialAdvectionMap‖ * (Lv*dist t s) :=
      add_le_add (mul_le_mul_of_nonneg_left (hc t ht s hs x) (norm_nonneg potentialSoundMap))
        (mul_le_mul_of_nonneg_left (hv t ht s hs x) (norm_nonneg potentialAdvectionMap))
    _ = _ := by push_cast; ring

theorem acousticPotentialCoefficient_apply (c : ℝ) (v : Space) (U : AcousticFibre) :
    acousticPotentialCoefficient c v U =
      energyPairMap (c * U.fst - ⟪v,U.snd⟫,0) := by
  unfold acousticPotentialCoefficient potentialSoundMap potentialAdvectionMap potentialScalarInsert
  simp only [sub_apply,smulRight_apply,comp_apply,smul_apply,id_apply,compL_apply,flip_apply,
    innerSL_apply_apply,inl_apply]
  rw [← map_smul,← map_sub]
  simp only [Prod.smul_mk_zero,Prod.mk_sub_mk,sub_zero,smul_eq_mul]
  rfl

theorem acousticPotentialCoefficient_fderiv {c : Space → ℝ} {v : Space → Space}
    {x : Space} (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) (e : Space) :
    fderiv ℝ (fun y => acousticPotentialCoefficient (c y) (v y)) x e =
      acousticPotentialCoefficient (fderiv ℝ c x e) (fderiv ℝ v x e) := by
  have h := (potentialSoundMap.hasFDerivAt.comp x hc.hasFDerivAt).sub
    (potentialAdvectionMap.hasFDerivAt.comp x hv.hasFDerivAt)
  change HasFDerivAt (fun y => acousticPotentialCoefficient (c y) (v y)) _ x at h
  rw [h.fderiv]
  rfl

theorem acousticPotentialCoefficient_regular {c : Space → ℝ} {v : Space → Space}
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    {C V Kc Kv : ℝ}
    (hC : ∀ x, |c x| ≤ C) (hV : ∀ x, ‖v x‖ ≤ V)
    (hKc : ∀ x, ‖fderiv ℝ c x‖ ≤ Kc) (hKv : ∀ x, ‖fderiv ℝ v x‖ ≤ Kv) :
    let A := fun x => acousticPotentialCoefficient (c x) (v x)
    MemLp A ∞ (volume : Measure Space) ∧ ContDiff ℝ 1 A ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ A x‖ ≤ D := by
  intro A
  have hReg : ContDiff ℝ 1 A :=
    (potentialSoundMap.contDiff.comp hc).sub (potentialAdvectionMap.contDiff.comp hv)
  let D := ‖potentialSoundMap‖ * Kc + ‖potentialAdvectionMap‖ * Kv
  have hKc₀ : 0 ≤ Kc := (norm_nonneg (fderiv ℝ c 0)).trans (hKc 0)
  have hKv₀ : 0 ≤ Kv := (norm_nonneg (fderiv ℝ v 0)).trans (hKv 0)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hBound : ∀ x, ‖fderiv ℝ A x‖ ≤ D := by
    intro x
    apply opNorm_le_bound _ hD
    intro e
    change ‖fderiv ℝ (fun y => acousticPotentialCoefficient (c y) (v y)) x e‖ ≤ _
    rw [acousticPotentialCoefficient_fderiv (hc.differentiable one_ne_zero x)
      (hv.differentiable one_ne_zero x)]
    refine (acousticPotentialCoefficient_norm_le _ _).trans ?_
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖potentialSoundMap‖ * (Kc * ‖e‖) + ‖potentialAdvectionMap‖ * (Kv * ‖e‖) :=
        add_le_add (mul_le_mul_of_nonneg_left ((fderiv ℝ c x).le_of_opNorm_le (hKc x) e) (norm_nonneg potentialSoundMap))
          (mul_le_mul_of_nonneg_left ((fderiv ℝ v x).le_of_opNorm_le (hKv x) e)
            (norm_nonneg potentialAdvectionMap))
      _ = D * ‖e‖ := by dsimp only [D]; ring
  refine ⟨memLp_top_of_bound hReg.continuous.aestronglyMeasurable
    (‖potentialSoundMap‖ * C + ‖potentialAdvectionMap‖ * V) ?_,hReg,D,hD,hBound⟩
  filter_upwards with x
  exact (acousticPotentialCoefficient_norm_le _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg potentialSoundMap))
    (mul_le_mul_of_nonneg_left (hV x) (norm_nonneg potentialAdvectionMap)))

set_option maxHeartbeats 2300000 in
theorem acousticPotentialFlux_gradient_mem {c : Space → ℝ} {v : Space → Space}
    (hA : MemLp (fun x => acousticPotentialCoefficient (c x) (v x)) ∞ (volume : Measure Space))
    (hC : ContDiff ℝ 1 (fun x => acousticPotentialCoefficient (c x) (v x)))
    {L : ℝ} (hL : 0 ≤ L)
    (hBd : ∀ x, ‖fderiv ℝ (fun x => acousticPotentialCoefficient (c x) (v x)) x‖ ≤ L)
    {u : EnergySpace} {du : Fin 3 → EnergySpace}
    (hu : ∀ i, IsSpatialWeakDerivative (axis i) u (du i)) :
    let M := spatialCoefficientL2 hA
    let D (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hC hBd (axis i))
    (∑ i : Fin 3, spatialAxisInsert i (acousticScalarL2 (M (du i) + D i u))) ∈
      gradientSpace (volume : Measure Space) := by
  intro M D
  apply mem_gradientSpace_of_weakDerivatives (a := acousticScalarL2 (M u))
  intro i
  exact ((hu i).coefficient hA hC hL hBd).compLpL (WithLp.fstL 2 ℝ ℝ Space)

end ChaplyginBlowup.Acoustic
