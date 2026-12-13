import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.AcousticFixedFeedback

/-! The coefficient of the Jacobi value source is the same pressure
coefficient evaluated on a Cartesian unit velocity. Its decaying part
can use the already measured physical pressure coefficient norms. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace ChaplyginBlowup.Acoustic

private def jacobiPressureComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) (i j : Fin 3) :
    EuclideanSpace ℝ (ι × ι) →L[ℝ] ℝ :=
  -((EuclideanSpace.proj i).comp ((WithLp.sndL 2 ℝ ℝ Space).comp
    ((ContinuousLinearMap.apply ℝ AcousticFibre (energyPairMap (0,axis j))).comp
      (hilbertMatrixAction B))))

private theorem jacobiBesselCoefficient_true_eq_pressure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (i j : Fin 3) (z : SpaceTime) :
    jacobiBesselValueCoefficient a R v i (true,j) z =
      jacobiPressureComponent B i j
        (hilbertOperatorEntries B (weightedKineticPressureFeedback a R c v z-
          staticPressureFeedbackMap (conjugatingLogGradient a R z.2))) := by
  let g := conjugatingLogGradient a R z.2
  let w := energyPairMap (0,axis j)
  let Q := weightedKineticPressureFeedback a R c v z-staticPressureFeedbackMap g
  change jacobiBesselValueCoefficient a R v i (true,j) z =
    -((hilbertMatrixAction B (hilbertOperatorEntries B Q) w).snd i)
  rw [hilbertMatrixAction_entries_apply]
  have hQ : (Q w).snd = ⟪v z,g⟫_ℝ • axis j-velocitySkew v z (axis j) := by
    simp only [Q,g,← weightedKineticPressureFeedback_static,sub_apply]
    change (WithLp.sndL 2 ℝ ℝ Space)
        (weightedKineticPressureFeedback a R c v z w-
          weightedKineticPressureFeedback a R (fun _ => 1) (fun _ => 0) z w) = _
    rw [map_sub]
    simp only [WithLp.sndL_apply,weightedKineticPressureFeedback_snd]
    change weightedPressureOperator a R c v z (0,axis j)-
      weightedPressureOperator a R (fun _ => 1) (fun _ => 0) z (0,axis j) = _
    simpa only [mul_zero,zero_smul,sub_zero,g] using
      weightedPressureOperator_sub_static_apply a R c v z 0 (axis j)
  rw [hQ]
  change velocitySkew v z (axis j) i-⟪v z,g⟫_ℝ*(axis j i) =
    -((⟪v z,g⟫_ℝ • axis j-velocitySkew v z (axis j)) i)
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 8900000 in
theorem exists_jacobiBesselCoefficient_perturbation_lpNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a R t : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
      (i : Fin 3) (j : Bool × Fin 3) (l : List Space),
    let Q (x : Space) := hilbertOperatorEntries B
      (weightedKineticPressureFeedback a R c v (t,x)-staticPressureFeedbackMap (conjugatingLogGradient a R x))
    let A (x : Space) := jacobiBesselValueCoefficient a R v i j (t,x)
    let A₀ (x : Space) := if j.1 then 0 else conjugatingLogGradient a R x i
    ContDiff ℝ ∞ Q → MemLp (orderedDerivative l Q) 2 (volume : Measure Space) →
      let D := orderedDerivative l (fun x => A x-A₀ x)
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ C*lpNorm (orderedDerivative l Q) 2 volume := by
  let K := ∑ i : Fin 3, ∑ j : Fin 3, ‖jacobiPressureComponent B i j‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨K+1,by positivity,?_⟩
  intro a R t c v i j l Q A A₀ hQ hL D
  rcases j with ⟨j,k⟩
  cases j
  · have he : (fun x => A x-A₀ x) = (fun _ : Space => (0:ℝ)) := by
      funext x
      change conjugatingLogGradient a R x i-conjugatingLogGradient a R x i = 0
      exact sub_self _
    change MemLp (orderedDerivative l (fun x => A x-A₀ x)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l (fun x => A x-A₀ x)) 2 volume ≤ _
    rw [he,orderedDerivative_zero]
    refine ⟨MemLp.zero,?_⟩
    rw [lpNorm_zero]
    exact mul_nonneg (add_nonneg hK zero_le_one) lpNorm_nonneg
  · let M := jacobiPressureComponent B i k
    have he : (fun x => A x-A₀ x) = M ∘ Q := by
      funext x
      change jacobiBesselValueCoefficient a R v i (true,k) (t,x)-0 = _
      rw [sub_zero]
      exact jacobiBesselCoefficient_true_eq_pressure B a R c v i k (t,x)
    have hEq : D = M ∘ orderedDerivative l Q := funext fun x => by
      change orderedDerivative l (fun y => A y-A₀ y) x = _
      rw [he]
      exact orderedDerivative_map isOpen_univ l M hQ.contDiffOn (mem_univ x)
    rw [hEq]
    refine ⟨M.comp_memLp' hL,?_⟩
    have hNorm : ‖M‖ ≤ K+1 :=
      ((Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
        norm_nonneg (jacobiPressureComponent B i j)) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
          Finset.sum_nonneg (fun j _ => norm_nonneg (jacobiPressureComponent B i j)))
          (Finset.mem_univ i))).trans (le_add_of_nonneg_right zero_le_one)
    have h := lpNorm_mono_real (hL.norm.const_mul (K+1)) (fun x => M.le_of_opNorm_le hNorm _)
    change lpNorm (M ∘ orderedDerivative l Q) 2 volume ≤
      lpNorm ((K+1) • fun x => ‖orderedDerivative l Q x‖) 2 volume at h
    rwa [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ K+1),lpNorm_norm hL.1] at h

set_option maxHeartbeats 13000000 in
theorem exists_jacobiBesselMultiplier_entries_lpNorm_bound {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : OrthonormalBasis ι ℝ AcousticFibre) (E : OrthonormalBasis κ ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a R t : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
      (i : Fin 3) (j : Bool × Fin 3) (l : List Space),
    let Q (x : Space) := hilbertOperatorEntries B
      (weightedKineticPressureFeedback a R c v (t,x)-staticPressureFeedbackMap (conjugatingLogGradient a R x))
    let A (x : Space) := jacobiBesselValueCoefficient a R v i j (t,x)
    let A₀ (x : Space) := if j.1 then 0 else conjugatingLogGradient a R x i
    let M (r : ℝ) : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ
    ContDiff ℝ ∞ Q → ContDiff ℝ ∞ (fun x => A x-A₀ x) →
    MemLp (orderedDerivative l Q) 2 (volume : Measure Space) →
      let D := orderedDerivative l (fun x => hilbertOperatorEntries E (M (A x)-M (A₀ x)))
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ C*lpNorm (orderedDerivative l Q) 2 volume := by
  obtain ⟨C,hC,hScalar⟩ := exists_jacobiBesselCoefficient_perturbation_lpNorm_bound B
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)
  let P := (hilbertOperatorEntries E).comp L
  refine ⟨(‖P‖+1)*C,by positivity,?_⟩
  intro a R t c v i j l Q A A₀ M hQ hA hL D
  let F := orderedDerivative l (fun x => A x-A₀ x)
  obtain ⟨hF,hL2⟩ := hScalar a R t c v i j l hQ hL
  have hEq : D = P ∘ F := by
    have hPt (x : Space) : hilbertOperatorEntries E (M (A x)-M (A₀ x)) = P (A x-A₀ x) := by
      change hilbertOperatorEntries E (L (A x)-L (A₀ x)) = hilbertOperatorEntries E (L (A x-A₀ x))
      rw [map_sub L]
    funext x
    change orderedDerivative l (fun y => hilbertOperatorEntries E (M (A y)-M (A₀ y))) x = _
    rw [show (fun y => hilbertOperatorEntries E (M (A y)-M (A₀ y))) =
      fun y => P (A y-A₀ y) from funext hPt]
    exact orderedDerivative_map isOpen_univ l P hA.contDiffOn (mem_univ x)
  have hComp : lpNorm (P ∘ F) 2 (volume : Measure Space) ≤ ‖P‖*lpNorm F 2 volume := by
    have h := lpNorm_mono_real (hF.norm.const_mul ‖P‖) (fun x => P.le_opNorm (F x))
    change lpNorm (P ∘ F) 2 volume ≤ lpNorm (‖P‖ • fun x => ‖F x‖) 2 volume at h
    rwa [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg _),lpNorm_norm hF.1] at h
  rw [hEq]
  refine ⟨P.comp_memLp' hF,hComp.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hL2 lpNorm_nonneg (by positivity)

end ChaplyginBlowup.Acoustic
