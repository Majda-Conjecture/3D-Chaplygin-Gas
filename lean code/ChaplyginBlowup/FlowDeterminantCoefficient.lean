import ChaplyginBlowup.NonlinearCoefficientComposition
import ChaplyginBlowup.OrderedFinpartitionCount
import ChaplyginBlowup.SpatialOperatorEntries
import ChaplyginBlowup.Piola
import ChaplyginBlowup.LagrangianMassTransport
import ChaplyginBlowup.SmoothBilinearSobolev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! The determinant perturbation in the physical Piola weight. The
determinant is a cubic polynomial of the nine Jacobian entries. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Matrix

namespace ChaplyginBlowup.Sobolev

private def shiftedDeterminant (a : SpatialMatrixEntries) : ℝ :=
  Matrix.det (Matrix.of fun i j => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j+a (i,j))

private theorem shiftedDeterminant_jacobian {X : Space → Space} {x : Space}
    (hX : DifferentiableAt ℝ X x) :
    shiftedDeterminant (spatialOperatorEntries (fderiv ℝ X x-1)) =
      (Piola.jacobian X x).det := by
  unfold shiftedDeterminant
  apply congrArg (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
  rw [Piola.jacobian_eq_matrix hX]
  ext i j
  have hId : (axis j) i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    by_cases he : i = j <;> simp [axis,Matrix.one_apply,he,eq_comm]
  simp only [Matrix.of_apply,spatialOperatorEntries_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    PiLp.sub_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,hId]
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
    (((fderiv ℝ X x) (axis j)) i-(1 : Matrix (Fin 3) (Fin 3) ℝ) i j) =
    ((fderiv ℝ X x) (axis j)) i
  ring

private def shiftedEntry (i j : Fin 3) (a : SpatialMatrixEntries) : ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) i j+a (i,j)

private theorem shiftedEntry_contDiff (i j : Fin 3) : ContDiff ℝ ∞ (shiftedEntry i j) :=
  contDiff_const.add (EuclideanSpace.proj (i,j) : SpatialMatrixEntries →L[ℝ] ℝ).contDiff

private theorem norm_shiftedEntry_iteratedFDeriv_le (i j : Fin 3)
    {x : SpatialMatrixEntries} {U : ℝ} (hU : 0 ≤ U) (hx : ‖x‖ ≤ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shiftedEntry i j) x‖ ≤ 1+U := by
  let L : SpatialMatrixEntries →L[ℝ] ℝ := EuclideanSpace.proj (i,j)
  let c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  have hc : ‖c‖ ≤ 1 := by
    by_cases he : i = j <;> simp [c,Matrix.one_apply,he]
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    simpa only [L,PiLp.proj_apply,one_mul] using (PiLp.norm_apply_le (p := 2) y (i,j))
  have hD : fderiv ℝ (shiftedEntry i j) = fun _ => L := by
    funext y
    exact (L.hasFDerivAt.const_add c).fderiv
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    refine (norm_add_le c (x (i,j))).trans (add_le_add hc ?_)
    exact (PiLp.norm_apply_le (p := 2) x (i,j)).trans hx
  | 1 =>
    rw [norm_iteratedFDeriv_one,hD]
    exact hL.trans (le_add_of_nonneg_right hU)
  | n+2 =>
    rw [← norm_iteratedFDeriv_fderiv (n := n+1),hD,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),
      Pi.zero_apply,norm_zero]
    positivity

private theorem norm_iteratedFDeriv_mul_le_of_uniform
    {f g : SpatialMatrixEntries → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : SpatialMatrixEntries) (n : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hF : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (hG : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y*g y) x‖ ≤ (2:ℝ)^n*(A*B) := by
  refine (norm_iteratedFDeriv_mul_le (n := n) (contDiff_infty.mp hf n) (contDiff_infty.mp hg n) x le_rfl).trans ?_
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ)*(A*B) := by
      apply sum_le_sum
      intro k hk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hF k (Nat.le_of_lt_succ (mem_range.mp hk)))
        (hG _ (Nat.sub_le ..)) (norm_nonneg _) hA) (by positivity)
    _ = _ := by
      rw [← sum_mul]
      have hSum : ∑ k ∈ range (n+1), (n.choose k:ℝ) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hSum]

private def signedEntryProduct (σ : Equiv.Perm (Fin 3)) (y : SpatialMatrixEntries) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ):ℝ) •
    (shiftedEntry (σ 0) 0 y*shiftedEntry (σ 1) 1 y*shiftedEntry (σ 2) 2 y)

private theorem shiftedDeterminant_eq_sum :
    shiftedDeterminant = ∑ σ : Equiv.Perm (Fin 3), signedEntryProduct σ := by
  funext x
  rw [shiftedDeterminant,Matrix.det_apply']
  simp only [Finset.sum_apply,signedEntryProduct,Fin.prod_univ_three,shiftedEntry,Matrix.of_apply,smul_eq_mul]

private theorem signedEntryProduct_contDiff (σ : Equiv.Perm (Fin 3)) :
    ContDiff ℝ ∞ (signedEntryProduct σ) :=
  (((shiftedEntry_contDiff (σ 0) 0).mul (shiftedEntry_contDiff (σ 1) 1)).mul
    (shiftedEntry_contDiff (σ 2) 2)).const_smul _

private theorem shiftedDeterminant_contDiff : ContDiff ℝ ∞ shiftedDeterminant := by
  rw [shiftedDeterminant_eq_sum]
  rw [show (∑ σ : Equiv.Perm (Fin 3), signedEntryProduct σ) =
      fun x => ∑ σ : Equiv.Perm (Fin 3), signedEntryProduct σ x by
    funext x
    exact Finset.sum_apply x univ signedEntryProduct]
  exact ContDiff.sum (f := signedEntryProduct) (fun σ _ => signedEntryProduct_contDiff σ)

private theorem norm_shiftedDeterminant_iteratedFDeriv_le {x : SpatialMatrixEntries}
    {U : ℝ} (hU : 0 ≤ U) (hx : ‖x‖ ≤ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n shiftedDeterminant x‖ ≤ 6*(4:ℝ)^n*(1+U)^3 := by
  let A := 1+U
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  rw [shiftedDeterminant_eq_sum,iteratedFDeriv_sum_apply (n := n) (x := x)
    (fun σ _ => (contDiff_infty.mp (signedEntryProduct_contDiff σ) n).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin 3), (4:ℝ)^n*A^3 := by
      apply sum_le_sum
      intro σ _
      let f := shiftedEntry (σ 0) 0
      let g := shiftedEntry (σ 1) 1
      let h := shiftedEntry (σ 2) 2
      have hf := shiftedEntry_contDiff (σ 0) 0
      have hg := shiftedEntry_contDiff (σ 1) 1
      have hh := shiftedEntry_contDiff (σ 2) 2
      have hSign : ‖((Equiv.Perm.sign σ : ℤ):ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      change ‖iteratedFDeriv ℝ n (fun y => ((Equiv.Perm.sign σ : ℤ):ℝ) • (f y*g y*h y)) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply'
        (contDiff_infty.mp ((hf.mul hg).mul hh) n).contDiffAt,norm_smul,hSign,one_mul]
      have hLow (i j : Fin 3) (k : ℕ) :
          ‖iteratedFDeriv ℝ k (shiftedEntry i j) x‖ ≤ A :=
        norm_shiftedEntry_iteratedFDeriv_le i j hU hx k
      have hTwo (k : ℕ) (hk : k ≤ n) :
          ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤ (2:ℝ)^n*(A*A) :=
        (norm_iteratedFDeriv_mul_le_of_uniform hf hg x k hA
          (fun i _ => hLow (σ 0) 0 i) (fun i _ => hLow (σ 1) 1 i)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hA hA))
      have hABA : 0 ≤ (2:ℝ)^n*(A*A) := by positivity
      refine (norm_iteratedFDeriv_mul_le_of_uniform (hf.mul hg) hh x n hABA hTwo
        (fun i _ => hLow (σ 2) 2 i)).trans_eq ?_
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      ring
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      norm_num [A] <;> ring

set_option maxHeartbeats 13500000 in
theorem lpNorm_flowDeterminant_sub_one {X : Space → Space} (hX : ContDiff ℝ ∞ X)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 ≤ L) (hDw : ∀ i : Fin 3, ∀ x, ‖directional (axis i) w x‖ ≤ L*w x)
    {m : ℕ} (hm : 0 < m) {U V : ℝ} (hU : 1 ≤ U) (hV : 0 < V) :
    let μ := densityMeasure w
    let f (x : Space) := spatialOperatorEntries (fderiv ℝ X x-1)
    let g (x : Space) := (Piola.jacobian X x).det-1
    (∀ x, ‖f x‖ ≤ U) →
    (∀ n ≤ m, MemLp (iteratedFDeriv ℝ n f) 2 μ) →
    (∀ n ≤ m, lpNorm (iteratedFDeriv ℝ n f) 2 μ ≤ V) →
    (MemLp g 2 μ ∧ lpNorm g 2 μ ≤ (24*(1+U)^3)*V) ∧
    (MemLp (iteratedFDeriv ℝ m g) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m g) 2 μ ≤
      (Fintype.card (OrderedFinpartition m):ℝ)*(6*(4:ℝ)^m*(1+U)^3)*
        (3:ℝ)^m*(2*(m:ℝ)+L)^((m:ℝ)^2/2)*U^m*V) := by
  intro μ f g hPoint hf₂ hfV
  have hU₀ := zero_le_one.trans hU
  have hf : ContDiff ℝ ∞ f :=
    spatialOperatorEntries.contDiff.comp ((hX.fderiv_right (by simp)).sub contDiff_const)
  have hForm (x : Space) : shiftedDeterminant (f x) = (Piola.jacobian X x).det :=
    shiftedDeterminant_jacobian (hX.differentiable (by simp) x)
  have hG : g = shiftedDeterminant ∘ f-(fun _ => (1:ℝ)) := by
    funext x
    exact congrArg (fun z : ℝ => z-1) (hForm x).symm
  have hComp := shiftedDeterminant_contDiff.comp hf
  have hfTop : MemLp f ∞ μ :=
    memLp_top_of_bound hf.continuous.aestronglyMeasurable U (Eventually.of_forall hPoint)
  have hfLo : lpNorm f ∞ μ ≤ U := by
    have he := eLpNormEssSup_le_of_ae_bound (μ := μ) (Eventually.of_forall hPoint)
    rw [← eLpNorm_exponent_top,← ofReal_lpNorm hfTop] at he
    exact (ENNReal.ofReal_le_ofReal_iff hU₀).mp he
  have hf₀ : MemLp f 2 μ ∧ lpNorm f 2 μ ≤ V := by
    have hRep (x : Space) : ‖iteratedFDeriv ℝ 0 f x‖ = ‖f x‖ := norm_iteratedFDeriv_zero
    have hJet := hf₂ 0 (Nat.zero_le _)
    have hMem := hJet.congr_norm hf.continuous.aestronglyMeasurable (Eventually.of_forall hRep)
    refine ⟨hMem,?_⟩
    calc
      lpNorm f 2 μ = lpNorm (fun x => ‖f x‖) 2 μ := (lpNorm_norm hMem.1 2).symm
      _ = lpNorm (fun x => ‖iteratedFDeriv ℝ 0 f x‖) 2 μ := by
        rw [← toReal_eLpNorm hMem.norm.1,← toReal_eLpNorm hJet.norm.1,
          eLpNorm_congr_ae (Eventually.of_forall hRep)]
      _ = _ := lpNorm_norm hJet.1 2
      _ ≤ _ := hfV 0 (Nat.zero_le m)
  have hOne : shiftedDeterminant 0 = 1 := by
    unfold shiftedDeterminant
    rw [show Matrix.of (fun i j => (1:Matrix (Fin 3) (Fin 3) ℝ) i j+
      (0:SpatialMatrixEntries) (i,j)) = 1 by
      ext i j
      simp]
    exact Matrix.det_one
  have hDom (x : Space) : ‖g x‖ ≤ (24*(1+U)^3)*‖f x‖ := by
    have h := (convex_closedBall (0:SpatialMatrixEntries) U).norm_image_sub_le_of_norm_fderiv_le
      (f := shiftedDeterminant)
      (fun y _ => shiftedDeterminant_contDiff.differentiable (by simp) y)
      (fun y hy => by
        have he := norm_shiftedDeterminant_iteratedFDeriv_le hU₀
          (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy) 1
        simpa only [norm_iteratedFDeriv_one,pow_one,show (6:ℝ)*4 = 24 by norm_num] using he)
      (Metric.mem_closedBall_self hU₀) (by simpa only [Metric.mem_closedBall,dist_zero_right] using hPoint x)
    rw [hG]
    change ‖shiftedDeterminant (f x)-1‖ ≤ _
    simpa only [hOne,sub_zero] using h
  have hGM : AEStronglyMeasurable g μ := by rw [hG]; exact (hComp.continuous.sub continuous_const).aestronglyMeasurable
  let A := 24*(1+U)^3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hMajor := hf₀.1.norm.const_smul A
  refine ⟨⟨hMajor.mono' hGM (Eventually.of_forall hDom),?_⟩,?_⟩
  · refine (lpNorm_mono_real hMajor hDom).trans ?_
    rw [lpNorm_const_smul]
    change ‖A‖ * lpNorm (fun x => ‖f x‖) 2 μ ≤ A * V
    rw [Real.norm_of_nonneg hA,lpNorm_norm hf₀.1.1]
    exact mul_le_mul_of_nonneg_left hf₀.2 hA
  · have hOuter (j : ℕ) (hj : j ≤ m) (x : Space) :
        ‖iteratedFDeriv ℝ j shiftedDeterminant (f x)‖ ≤ 6*(4:ℝ)^m*(1+U)^3 :=
      (norm_shiftedDeterminant_iteratedFDeriv_le hU₀ (hPoint x) j).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hj) (by norm_num)) (by positivity))
    have hBound := lpNorm_nonlinearCoefficient_iteratedFDeriv hf shiftedDeterminant
      (fun _ => shiftedDeterminant_contDiff.contDiffAt) hw hw₀ hL hDw hm hU hV
      (show 0 ≤ 6*(4:ℝ)^m*(1+U)^3 by positivity) hfTop hfLo hf₂ hfV hOuter
    have hEq : iteratedFDeriv ℝ m g = iteratedFDeriv ℝ m (shiftedDeterminant ∘ f) := by
      rw [hG,iteratedFDeriv_sub (contDiff_infty.mp hComp m) contDiff_const]
      funext x
      simp only [Pi.sub_apply,iteratedFDeriv_const_of_ne hm.ne',Pi.zero_apply,sub_zero]
    rw [hEq]
    exact hBound

set_option maxHeartbeats 15000000 in
/-- All coordinate derivatives of the unweighted determinant perturbation.
The pointwise flow bound enters the constant, while the high derivative
bound of the flow enters linearly. -/
theorem lpNorm_flowDeterminant_coordinates_unweighted
    {X : Space → Space} (hX : ContDiff ℝ ∞ X)
    {P N : ℝ} (hP : 2 ≤ P) (hN : 0 < N) {m : ℕ} (hm : 0 < m) :
    let f (x : Space) := spatialOperatorEntries (fderiv ℝ X x-1)
    let g (x : Space) := (Piola.jacobian X x).det-1
    (∀ x, ‖f x‖ ≤ P) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ N) →
    ∀ I : List (Fin 3), I.length ≤ m →
      let D := orderedDerivative (I.map axis) g
      MemLp D 2 (volume : Measure Space) ∧
        lpNorm D 2 volume ≤ P^(11*(m+1))*Real.exp (5*((m:ℝ)+1)^3)*N := by
  intro f g hPt hNrm I hI D
  let w (_ : Space) : ℝ := 1
  have hμ : densityMeasure w = (volume : Measure Space) := by
    simp [w,densityMeasure]
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hf : ContDiff ℝ ∞ f :=
    spatialOperatorEntries.contDiff.comp ((hX.fderiv_right (by simp)).sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := by
    have he : g = fun x => shiftedDeterminant (f x)-1 := funext fun x =>
      congrArg (fun z : ℝ => z-1) (shiftedDeterminant_jacobian (hX.differentiable (by simp) x)).symm
    rw [he]
    exact (shiftedDeterminant_contDiff.comp hf).sub contDiff_const
  have hDet (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) := by
    have hW (i : Fin 3) (x : Space) : ‖directional (axis i) w x‖ ≤ (0:ℝ)*w x := by
      change ‖fderiv ℝ (fun _ : Space => (1:ℝ)) x (axis i)‖ ≤ _
      simp [w]
    have h := lpNorm_flowDeterminant_sub_one hX (w := w) contDiff_const
      (fun _ => zero_le_one) (L := 0) le_rfl hW hj hP₁ hN
    dsimp only at h
    rw [hμ] at h
    exact h hPt (fun n hn => (hNrm n (hn.trans hjm)).1) (fun n hn => (hNrm n (hn.trans hjm)).2)
  have hBase : (1+P)^3 ≤ P^6 := by
    have h : 1+P ≤ P^2 := by
      calc
        _ ≤ P+P := add_le_add hP₁ le_rfl
        _ = 2*P := by ring
        _ ≤ P^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hP hP₀
    exact (pow_le_pow_left₀ (by positivity) h 3).trans_eq (by rw [← pow_mul] <;> norm_num)
  let x := (m:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx₀ := zero_le_one.trans hx
  have hSize (j : ℕ) (hjm : j ≤ m) :
      (Fintype.card (OrderedFinpartition j):ℝ)*(6*(4:ℝ)^j*(1+P)^3)*
        (3:ℝ)^j*(2*(j:ℝ)+0)^((j:ℝ)^2/2)*P^j ≤ P^(11*(m+1))*Real.exp (5*x^3) := by
    let y := (j:ℝ)
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hyx : y ≤ x := (Nat.cast_le.mpr hjm).trans (le_add_of_nonneg_right zero_le_one)
    have hRad : (2*y+0)^(y^2/2) ≤ Real.exp (x^3) := by
      have h : 2*y+0 ≤ Real.exp (2*x) := by linarith only [hyx,Real.add_one_le_exp (2*x)]
      calc
        _ ≤ (Real.exp (2*x))^(y^2/2) := Real.rpow_le_rpow (by positivity) h (by positivity)
        _ = Real.exp (x*y^2) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by
          have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx 2) hx₀
          nlinarith only [hSq])
    have hCnt : (Fintype.card (OrderedFinpartition j):ℝ) ≤ Real.exp (4*x^2) := by
      have hSquare : x ≤ x^2 := by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]
      have hDegree := pow_le_pow_left₀ hy hyx 2
      exact (card_flowPartitions_le_exp j).trans
        (Real.exp_le_exp.mpr (by linarith only [hyx,hSquare,hDegree]))
    have h12 : (12:ℝ) ≤ P^4 := by
      exact (by norm_num : (12:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ zero_le_two hP _)
    have h6 : (6:ℝ) ≤ P^3 :=
      (by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ zero_le_two hP _)
    have hPoly : 6*(12:ℝ)^j*(1+P)^3*P^j ≤ P^(11*(m+1)) := by
      calc
        _ ≤ P^3*(P^4)^j*P^6*P^j := mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul h6 (pow_le_pow_left₀ (by norm_num) h12 _) (by positivity) (by positivity))
            hBase (by positivity) (by positivity)) (by positivity)
        _ = P^(3+4*j+6+j) := by simp only [pow_add,pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
    calc
      _ = (6*(12:ℝ)^j*(1+P)^3*P^j)*
          ((Fintype.card (OrderedFinpartition j):ℝ)*(2*y+0)^(y^2/2)) := by
        rw [show (12:ℝ)^j = 4^j*3^j by rw [← mul_pow]; norm_num]
        ring
      _ ≤ P^(11*(m+1))*(Real.exp (4*x^2)*Real.exp (x^3)) := mul_le_mul hPoly
        (mul_le_mul hCnt hRad (by positivity) (Real.exp_pos _).le) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_add]
        have hPow : x^2 ≤ x^3 := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hPow])) (by positivity)
  rcases I with _ | ⟨i,I⟩
  · have hs := (hDet m hm le_rfl).1
    have h24 : (24:ℝ) ≤ P^5 :=
      (by norm_num : (24:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ zero_le_two hP _)
    have hB : 24*(1+P)^3 ≤ P^(11*(m+1))*Real.exp (5*x^3) := by
      calc
        _ ≤ P^5*P^6 := mul_le_mul h24 hBase (by positivity) (by positivity)
        _ = P^11 := (pow_add P 5 6).symm
        _ ≤ _ := (pow_le_pow_right₀ hP₁ (by omega : 11 ≤ 11*(m+1))).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
    exact ⟨hs.1,hs.2.trans (mul_le_mul_of_nonneg_right hB hN.le)⟩
  · let j := (i::I).length
    have hj : 0 < j := by simp [j]
    obtain ⟨_,hMem,hNorm⟩ := hDet j hj hI
    have hCont : Continuous D :=
      continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hg.contDiffOn).continuousOn
    have hPoint (x : Space) : ‖D x‖ ≤ ‖iteratedFDeriv ℝ j g x‖ := by
      simpa only [List.ofFn_get,coordinateJet] using
        norm_coordinateJet_le_iteratedFDeriv hg j (i::I).get x
    have hLp := hMem.norm.mono hCont.aestronglyMeasurable
      (Eventually.of_forall fun x => (hPoint x).trans (le_abs_self _))
    exact ⟨hLp,((lpNorm_mono_real hMem.norm hPoint).trans_eq (lpNorm_norm hMem.1 2)).trans
      (hNorm.trans (mul_le_mul_of_nonneg_right (hSize j hI) hN.le))⟩

set_option maxHeartbeats 10300000 in
/-- The mass perturbation in label coordinates is the actual product
of pulled-back density and the flow determinant. -/
theorem exists_tame_lagrangianMass_sub_one_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Space → Space) (ρ : Space → ℝ),
    ContDiff ℝ ∞ X → ContDiff ℝ ∞ ρ →
    let f (x : Space) := ρ (X x)-1
    let g (x : Space) := (Piola.jacobian X x).det-1
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {F₀ G₀ F₁ G₁ : ℝ}, 0 < F₀ → 0 < G₀ →
    (∀ I : List (Fin 3), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) f) 2 (volume : Measure Space) ∧
      MemLp (orderedDerivative (I.map axis) g) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ F₁ ∧
      lpNorm (orderedDerivative (I.map axis) g) 2 volume ≤ G₁) →
    (∀ I : List (Fin 3), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ F₀ ∧
      lpNorm (orderedDerivative (I.map axis) g) 2 volume ≤ G₀) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis) (fun x => ρ (X x)*(Piola.jacobian X x).det-1)
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ F₁+G₁+(2:ℝ)^I.length*C*max (F₁*G₀) (F₀*G₁) := by
  obtain ⟨A,hA,hProduct⟩ := exists_tame_smoothBilinear_wordLp_bound (K := ℝ) (L := ℝ) (E := ℝ)
  let P := ContinuousLinearMap.mul ℝ ℝ
  let C := A*(1+‖P‖)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro X ρ hX hρ f g b m hb hm F₀ G₀ F₁ G₁ hF₀ hG₀ hH hL I hI D
  have hf : ContDiff ℝ ∞ f := (hρ.comp hX).sub contDiff_const
  let J (x : Space) := spatialOperatorEntries (fderiv ℝ X x-1)
  have hJ : ContDiff ℝ ∞ J :=
    spatialOperatorEntries.contDiff.comp ((hX.fderiv_right (by simp)).sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := by
    have hEq : g = fun x => shiftedDeterminant (J x)-1 := funext fun x =>
      congrArg (fun z : ℝ => z-1) (shiftedDeterminant_jacobian (hX.differentiable (by simp) x)).symm
    rw [hEq]
    exact (shiftedDeterminant_contDiff.comp hJ).sub contDiff_const
  let q (x : Space) := f x*g x
  have hq : ContDiff ℝ ∞ q := hf.mul hg
  have hBudget := hProduct f g hf hg P hb hm hF₀ hG₀ hH hL I hI
  have hTerm : MemLp (orderedDerivative (I.map axis) q) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) q) 2 volume ≤
        (2:ℝ)^I.length*(A*‖P‖*max (F₁*G₀) (F₀*G₁)) := hBudget
  have hParts : (fun x => ρ (X x)*(Piola.jacobian X x).det-1) = f+g+q := by
    funext x
    change _ = (ρ (X x)-1)+((Piola.jacobian X x).det-1)+
      (ρ (X x)-1)*((Piola.jacobian X x).det-1)
    ring
  have hEq : D = orderedDerivative (I.map axis) f+orderedDerivative (I.map axis) g+
      orderedDerivative (I.map axis) q := by
    funext x
    change orderedDerivative (I.map axis) (fun y => ρ (X y)*(Piola.jacobian X y).det-1) x = _
    rw [hParts]
    change orderedDerivative (I.map axis) (fun y => (f y+g y)+q y) x =
      orderedDerivative (I.map axis) f x+orderedDerivative (I.map axis) g x+
        orderedDerivative (I.map axis) q x
    rw [orderedDerivative_add isOpen_univ _ (hf.add hg).contDiffOn hq.contDiffOn (mem_univ x)]
    dsimp only
    rw [orderedDerivative_add isOpen_univ _ hf.contDiffOn hg.contDiffOn (mem_univ x)]
  rcases hH I hI with ⟨hF,hG,hFF,hGG⟩
  rw [hEq]
  refine ⟨(hF.add hG).add hTerm.1,(lpNorm_add_le (hF.add hG) (by norm_num)).trans ?_⟩
  have hNonneg : 0 ≤ max (F₁*G₀) (F₀*G₁) := by
    have hF₁ : 0 ≤ F₁ := lpNorm_nonneg.trans hFF
    exact (mul_nonneg hF₁ hG₀.le).trans (le_max_left _ _)
  apply add_le_add ((lpNorm_add_le hF (by norm_num)).trans (add_le_add hFF hGG))
  refine hTerm.2.trans ?_
  calc
    _ ≤ (2:ℝ)^I.length*(C*max (F₁*G₀) (F₀*G₁)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hA.le) hNonneg) (by positivity)
    _ = _ := by ring

open Acoustic in
set_option maxHeartbeats 13000000 in
theorem exists_lagrangianMass_coordinateBound_of_flow :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P t : ℝ}, 2 ≤ P →
    ∀ {X : SpaceTime → Space} {ρ : SpaceTime → ℝ},
    ContDiff ℝ ∞ (fun x : Space => X (t,x)) →
    ContDiff ℝ ∞ (fun x : Space => ρ (t,x)) →
    let F (x : Space) := spatialOperatorEntries (velocityJacobian X (t,x)-1)
    let d (x : Space) := ρ (flowLift X (t,x))-1
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {A₀ A₁ N₀ N₁ : ℝ}, 0 < A₀ → 0 < N₀ → 0 < N₁ →
    (∀ x, ‖F x‖ ≤ P) →
    (∀ j ≤ b, MemLp (iteratedFDeriv ℝ j F) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j F) 2 volume ≤ N₀) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j F) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j F) 2 volume ≤ N₁) →
    (∀ I : List (Fin 3), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) d) 2 volume ≤ A₀) →
    (∀ I : List (Fin 3), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) d) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) d) 2 volume ≤ A₁) →
    let E (s : ℕ) := P^(11*(s+1))*Real.exp (5*((s:ℝ)+1)^3)
    ∀ I : List (Fin 3), I.length ≤ m →
      let Z := orderedDerivative (I.map axis) (fun x => lagrangianMass X ρ (t,x)-1)
      MemLp Z 2 (volume : Measure Space) ∧
      lpNorm Z 2 volume ≤
        A₁+E m*N₁+(2:ℝ)^m*C*max (A₁*(E b*N₀)) (A₀*(E m*N₁)) := by
  obtain ⟨C,hC,hMass⟩ := exists_tame_lagrangianMass_sub_one_wordLp_bound
  refine ⟨C,hC,?_⟩
  intro P t hP X ρ hX hρ F d b m hb hbm A₀ A₁ N₀ N₁ hA₀ hN₀ hN₁
    hPt hLow hHigh hdLow hdHigh E I hI Z
  let g (x : Space) := (Piola.jacobian (fun y => X (t,y)) x).det-1
  have hPos (s : ℕ) : 0 < E s := by dsimp only [E]; positivity
  have hD₀ (J : List (Fin 3)) (hJ : J.length ≤ b) :
      lpNorm (orderedDerivative (J.map axis) g) 2 volume ≤ E b*N₀ :=
    (lpNorm_flowDeterminant_coordinates_unweighted hX hP hN₀ (by omega)
      hPt hLow J hJ).2
  have hD₁ (J : List (Fin 3)) (hJ : J.length ≤ m) :
      MemLp (orderedDerivative (J.map axis) g) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (J.map axis) g) 2 volume ≤ E m*N₁ :=
    lpNorm_flowDeterminant_coordinates_unweighted hX hP hN₁ (by omega)
      hPt hHigh J hJ
  have h := hMass (fun x => X (t,x)) (fun x => ρ (t,x)) hX hρ hb hbm hA₀
    (mul_pos (hPos b) hN₀)
    (fun J hJ => ⟨(hdHigh J hJ).1,(hD₁ J hJ).1,(hdHigh J hJ).2,(hD₁ J hJ).2⟩)
    (fun J hJ => ⟨hdLow J hJ,hD₀ J hJ⟩) I hI
  have hA₁ : 0 ≤ A₁ := lpNorm_nonneg.trans (hdHigh [] (by simp)).2
  have hNonneg : 0 ≤ max (A₁*(E b*N₀)) (A₀*(E m*N₁)) :=
    (mul_nonneg hA₁ (mul_nonneg (hPos b).le hN₀.le)).trans (le_max_left _ _)
  refine ⟨h.1,h.2.trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) hC.le) hNonneg)

end ChaplyginBlowup.Sobolev
