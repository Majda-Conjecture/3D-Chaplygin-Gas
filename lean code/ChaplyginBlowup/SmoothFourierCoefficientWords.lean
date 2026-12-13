import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.FourierInputSpatialJets
import ChaplyginBlowup.SmoothSpatialL2Jets
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! A smooth physical coefficient with a Fourier Sobolev bound has the
classical coordinate derivatives used in the product estimates. The
identification uses only local integrability of the classical derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

set_option maxHeartbeats 8200000 in
theorem IsSpatialWeakDerivative.ae_eq_fderiv_of_contDiff
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {e : Space} {u w : HilbertSpatialL2 K} {f : Space → K}
    (h : IsSpatialWeakDerivative e u w) (hf : ContDiff ℝ ∞ f)
    (hu : (u : Space → K) =ᵐ[volume] f) :
    (w : Space → K) =ᵐ[volume] fun x => fderiv ℝ f x e := by
  let D (x : Space) := fderiv ℝ f x e
  have hD : Continuous D := (hf.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk continuous_const)
  have hW := (Lp.memLp w).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  apply ae_eq_of_integral_contDiff_smul_eq hW hD.locallyIntegrable
  intro g hg hK
  let φ : SpatialTest ℝ := ⟨g,hg,hK,fun _ _ => trivial⟩
  let ψ : SpatialTest ℝ := TestFunction.lineDerivCLM ℝ e φ
  have hψ (x : Space) : ψ x = fderiv ℝ g x e := by
    change TestFunction.lineDerivCLM ℝ e φ x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    change lineDeriv ℝ g x e = _
    exact (hg.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hParts : (∫ x, g x • D x) = -∫ x, ψ x • f x := by
    have hG (v : Space → K) (hv : Continuous v) :
        Integrable (fun x => g x • v x) (volume : Measure Space) :=
      hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hK
    have hF : Integrable (fun x => fderiv ℝ g x e • f x) (volume : Measure Space) := by
      simp_rw [← hψ]
      exact hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        ψ.contDiff.continuous ψ.hasCompactSupport
    have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := (volume : Measure Space)) (f := g) (g := f) (v := e)
      (B := (lsmul ℝ ℝ : ℝ →L[ℝ] K →L[ℝ] K))
      hF (hG D hD) (hG f hf.continuous)
      (fun x _ => hg.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
    change (∫ x, g x • D x) = -∫ x, fderiv ℝ g x e • f x at h
    simpa only [← hψ] using h
  rw [hParts]
  apply ext_inner_left ℝ
  intro a
  let B := innerSL ℝ a
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  let P : SpatialTest K := TestFunction.postcompCLM A φ
  let Q : SpatialTest K := TestFunction.lineDerivCLM ℝ e P
  have hP (x : Space) : P x = g x • a := rfl
  have hQ (x : Space) : Q x = ψ x • a := by
    change TestFunction.lineDerivCLM ℝ e P x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (P.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,hψ]
    exact congrArg (fun L : Space →L[ℝ] K => L e)
      ((A.hasFDerivAt.comp x ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv)
  have hPair (U : HilbertSpatialL2 K) (θ : SpatialTest K) :
      ⟪U,spatialTestL2 θ⟫_ℝ = ∫ x, ⟪U x,θ x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spatialTestL2_ae θ] with x hx
    change ⟪U x,spatialTestL2 θ x⟫_ℝ = ⟪U x,θ x⟫_ℝ
    rw [hx]
  have hWeak := h P
  change ⟪w,spatialTestL2 P⟫_ℝ = -⟪u,spatialTestL2 Q⟫_ℝ at hWeak
  rw [hPair,hPair] at hWeak
  have hRight : (∫ x, ⟪u x,Q x⟫_ℝ) = ∫ x, B (ψ x • f x) := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hQ,hx]
    simp only [B,innerSL_apply_apply,real_inner_smul_right,real_inner_smul_left,real_inner_comm]
  have hLeft : (∫ x, ⟪w x,P x⟫_ℝ) = ∫ x, B (g x • w x) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change ⟪w x,P x⟫_ℝ = B (g x • w x)
    rw [hP]
    simp only [B,innerSL_apply_apply,real_inner_smul_right,real_inner_smul_left,real_inner_comm]
  change B (∫ x, g x • w x) = B (-∫ x, ψ x • f x)
  rw [map_neg,← B.integral_comp_comm (hW.integrable_smul_left_of_hasCompactSupport hg.continuous hK),
    ← B.integral_comp_comm (hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ψ.contDiff.continuous ψ.hasCompactSupport)]
  rwa [hLeft,hRight] at hWeak

namespace Sobolev

theorem smoothSpatialWord_lpNorm_le_weightedTransform {m : ℕ} {U G : SpatialL2} {f : Space → ℂ}
    (h : IsWeightedTransform m U G) (hf : ContDiff ℝ ∞ f) (hU : (U : Space → ℂ) =ᵐ[volume] f) :
    ∀ I : List (Fin 3), I.length ≤ m → let D := orderedDerivative (I.map axis) f
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ ‖G‖ := by
  have hRep (I : List (Fin 3)) (hI : I.length ≤ m) :
      (fourierInputWord m I G : Space → ℂ) =ᵐ[volume] orderedDerivative (I.map axis) f := by
    induction I with
    | nil =>
      rw [fourierInputWord_nil h]
      exact hU
    | cons i I ih =>
      have hI' : I.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hI
      have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (I.map axis) hf.contDiffOn)
      exact (fourierInputWord_weakDerivative h I hI' i).ae_eq_fderiv_of_contDiff
        hSmooth (ih hI'.le)
  intro I hI D
  have he : (fourierInputWord m I G : Space → ℂ) =ᵐ[volume] D := hRep I hI
  have hD := (Lp.memLp (fourierInputWord m I G)).ae_eq he
  refine ⟨hD,?_⟩
  have hn := norm_fourierInputWord_apply_le m I G
  rwa [Lp.norm_def,eLpNorm_congr_ae he,toReal_eLpNorm hD.1] at hn

set_option maxHeartbeats 6000000 in
theorem smoothRealSpatialWord_lpNorm_le_weightedTransform {m : ℕ} {U G : SpatialL2}
    {f : Space → ℝ} (h : IsWeightedTransform m U G) (hf : ContDiff ℝ ∞ f)
    (hU : (U : Space → ℂ) =ᵐ[volume] fun x => (f x:ℂ))
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let D := orderedDerivative (I.map axis) f
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ ‖G‖ := by
  intro D
  let C := Complex.ofRealCLM
  have hC : ContDiff ℝ ∞ (C ∘ f) := C.contDiff.comp hf
  have hEq : orderedDerivative (I.map axis) (C ∘ f) = C ∘ D :=
    funext fun x => orderedDerivative_map isOpen_univ (I.map axis) C hf.contDiffOn (mem_univ x)
  have hb := smoothSpatialWord_lpNorm_le_weightedTransform h hC hU I hI
  change MemLp (orderedDerivative (I.map axis) (C ∘ f)) 2 (volume : Measure Space) ∧ _ at hb
  rw [hEq] at hb
  have hBack : MemLp D 2 (volume : Measure Space) := by
    simpa only [C,Function.comp_def,Complex.ofRealCLM_apply,Complex.reCLM_apply,Complex.ofReal_re]
      using Complex.reCLM.comp_memLp' hb.1
  refine ⟨hBack,?_⟩
  have hn : lpNorm D 2 volume = lpNorm (C ∘ D) 2 volume := by
    rw [← lpNorm_norm hBack.1 2,← lpNorm_norm hb.1.1 2]
    simp only [C,Function.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real]
  exact hn.trans_le hb.2

set_option maxHeartbeats 4200000 in
theorem smoothReal_iteratedFDeriv_lpNorm_le_weightedTransform {m n : ℕ} {U G : SpatialL2}
    {f : Space → ℝ} (h : IsWeightedTransform m U G) (hf : ContDiff ℝ ∞ f)
    (hU : (U : Space → ℂ) =ᵐ[volume] fun x => (f x:ℂ)) (hn : n ≤ m) :
    MemLp (iteratedFDeriv ℝ n f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ n f) 2 volume ≤ (3:ℝ)^n*‖G‖ := by
  let D (w : Fin n → Fin 3) :=
    smoothRealSpatialWord_lpNorm_le_weightedTransform h hf hU (List.ofFn w)
      (by simpa only [List.length_ofFn] using hn)
  obtain ⟨hM,hBound⟩ := iteratedFDeriv_memLp_of_coordinateWord n hf (fun w => (D w).1)
  refine ⟨hM,hBound.trans ((Finset.sum_le_sum fun w _ => (D w).2).trans_eq ?_)⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]

set_option maxHeartbeats 9400000 in
theorem smoothVector_iteratedFDeriv_lpNorm_le_weightedTransforms {m n : ℕ}
    (U G : Fin 3 → SpatialL2) {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (h : ∀ i, IsWeightedTransform m (U i) (G i))
    (hU : ∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((f x i:ℝ):ℂ)) (hn : n ≤ m) :
    MemLp (iteratedFDeriv ℝ n f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ n f) 2 volume ≤ (3:ℝ)^n*(∑ i,‖G i‖) := by
  have hWord (w : Fin n → Fin 3) :
      let D := orderedDerivative ((List.ofFn w).map axis) f
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ ∑ i,‖G i‖ := by
    intro D
    let P (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    let d (i : Fin 3) := orderedDerivative ((List.ofFn w).map axis) (P i ∘ f)
    have hD (i : Fin 3) : MemLp (d i) 2 (volume : Measure Space) ∧ lpNorm (d i) 2 volume ≤ ‖G i‖ :=
      smoothRealSpatialWord_lpNorm_le_weightedTransform (h i) ((P i).contDiff.comp hf)
        (hU i) (List.ofFn w) (by simpa only [List.length_ofFn] using hn)
    have hEq (i : Fin 3) (x : Space) : d i x = D x i :=
      orderedDerivative_map isOpen_univ ((List.ofFn w).map axis) (P i) hf.contDiffOn (mem_univ x)
    let s : Space → ℝ := ∑ i : Fin 3, fun x => ‖d i x‖
    have hs : MemLp s 2 (volume : Measure Space) :=
      memLp_finsetSum' _ (fun i _ => (hD i).1.norm)
    have hPt (x : Space) : ‖D x‖ ≤ s x := by
      have hx : (∑ i : Fin 3, d i x • axis i) = D x := by
        simp only [hEq]
        simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (D x)
      rw [← hx]
      exact (norm_sum_le _ _).trans_eq (by
        simp only [s,Finset.sum_apply,norm_smul,axis,PiLp.norm_single,norm_one,mul_one])
    have hMeas : AEStronglyMeasurable D (volume : Measure Space) :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuous.aestronglyMeasurable
    refine ⟨hs.mono hMeas (Eventually.of_forall fun x => (hPt x).trans (le_abs_self _)),?_⟩
    have hNorm : lpNorm s 2 volume ≤ ∑ i,lpNorm (d i) 2 volume :=
      (lpNorm_sum_le (fun i _ => (hD i).1.norm) (by norm_num)).trans_eq
        (Finset.sum_congr rfl fun i _ => lpNorm_norm (hD i).1.1 2)
    exact ((lpNorm_mono_real hs hPt).trans hNorm).trans (Finset.sum_le_sum fun i _ => (hD i).2)
  obtain ⟨hM,hBound⟩ := iteratedFDeriv_memLp_of_coordinateWord n hf (fun w => (hWord w).1)
  refine ⟨hM,hBound.trans ((Finset.sum_le_sum fun w _ => (hWord w).2).trans_eq ?_)⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]

end Sobolev

end ChaplyginBlowup
