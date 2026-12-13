import ChaplyginBlowup.ChaplyginEnthalpySobolev
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Control the actual enthalpy gradient by the Sobolev norms of the
sound speed perturbation. The quadratic term has only one high norm. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 23000000 in
theorem exists_chaplyginEnthalpyGradient_wordLp_bound_of_spatialSlices :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I : Set ℝ} (hI : IsOpen I) (t : ℝ), t ∈ I → ∀ (c : SpaceTime → ℝ),
    DifferentiableOn ℝ c (I ×ˢ (univ : Set Space)) →
    ContDiff ℝ ∞ (fun x => c (t,x)) →
    ∀ (b m : ℕ), 4 ≤ b → b ≤ m → ∀ {V₀ V₁ : ℝ}, 0 < V₀ → 0 ≤ V₁ →
    let f (x : Space) := c (t,x)-1
    (∀ l : List (Fin 3), l.length ≤ m+1 →
      MemLp (orderedDerivative (l.map axis) f) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (l.map axis) f) 2 volume ≤ V₁) →
    (∀ l : List (Fin 3), l.length ≤ b+1 →
      lpNorm (orderedDerivative (l.map axis) f) 2 volume ≤ V₀) →
    let h := chaplyginEnthalpy (fun z => (c z)⁻¹)
    ∀ l : List (Fin 3), l.length ≤ m →
    let G := orderedDerivative (l.map axis) (fun x => spatialGradient h (t,x))
    MemLp G 2 (volume : Measure Space) ∧
      lpNorm G 2 volume ≤ 3*C*(1+(2:ℝ)^(m+1)*V₀)*V₁ := by
  obtain ⟨K,hK,hProduct⟩ := exists_tame_smoothBilinear_wordLp_bound (K := ℝ) (L := ℝ) (E := ℝ)
  let M := ContinuousLinearMap.mul ℝ ℝ
  let L₀ := -(ContinuousLinearMap.id ℝ ℝ)
  let L₁ := ((-1:ℝ)/2) • ContinuousLinearMap.id ℝ ℝ
  let C := 1+‖L₀‖+‖L₁‖*K*‖M‖
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro I hI t ht c hc hc₀ b m hb hbm V₀ V₁ hV₀ hV₁ f hHi hLo h l hl G
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  let F (x : Space) := h (t,x)
  let A (x : Space) := spatialGradient h (t,x)
  have hf : ContDiff ℝ ∞ f := hc₀.sub contDiff_const
  have hForm : h = fun z => (1-(c z)^2)/2 := funext fun z => by
    simp only [h,chaplyginEnthalpy,inv_inv]
  have hF : DifferentiableOn ℝ h O := by
    rw [hForm]
    have hNumerator : DifferentiableOn ℝ (fun z : SpaceTime => 1-c z^2) O :=
      (differentiableOn_const (1:ℝ)).sub (hc.pow 2)
    simpa only [div_eq_mul_inv] using hNumerator.mul_const ((2:ℝ)⁻¹)
  have hFs : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun x => h (t,x))
    rw [hForm]
    exact (contDiff_const.sub (hc₀.pow 2)).div_const (2:ℝ)
  have hGradCoord (i : Fin 3) : (fun x => A x i) = directional (axis i) F := by
    funext x
    have hx : (t,x) ∈ O := ⟨ht,mem_univ x⟩
    have hd := (hF (t,x) hx).differentiableAt (hO.mem_nhds hx)
    have hSlice := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    change spatialGradient h (t,x) i = fderiv ℝ F x (axis i)
    rw [spatialGradient_coordinate hd]
    exact (congrArg (fun M : Space →L[ℝ] ℝ => M (axis i)) hSlice).symm
  have hA : ContDiff ℝ ∞ A := by
    apply (contDiff_piLp 2).2
    intro i
    rw [hGradCoord i]
    exact (hFs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hPoly : F = (L₀ ∘ f)+(L₁ ∘ fun x => M (f x) (f x)) := by
    funext x
    change h (t,x) = L₀ (f x)+L₁ (M (f x) (f x))
    simp only [h,chaplyginEnthalpy,inv_inv,L₀,L₁,M,neg_apply,id_apply,smul_apply,smul_eq_mul,
      ContinuousLinearMap.mul_apply',f]
    ring
  let B := C*(1+(2:ℝ)^(m+1)*V₀)*V₁
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL₀ : ‖L₀‖ ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg (mul_nonneg (norm_nonneg L₁) hK.le) (norm_nonneg M)]
  have hL₁ : ‖L₁‖*K*‖M‖ ≤ C := by
    dsimp only [C]
    linarith only [norm_nonneg L₀]
  have hBilinear : ContDiff ℝ ∞ (fun x => M (f x) (f x)) := (M.contDiff.comp hf).clm_apply hf
  have hDF (J : List (Fin 3)) (hJ : J.length ≤ m+1) :
      MemLp (orderedDerivative (J.map axis) F) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (J.map axis) F) 2 volume ≤ B := by
    have hProd := hProduct f f hf hf M (b := b+1) (m := m+1) (by omega)
      (Nat.succ_le_succ hbm) hV₀ hV₀
      (fun K hK => ⟨(hHi K hK).1,(hHi K hK).1,(hHi K hK).2,(hHi K hK).2⟩)
      (fun K hK => ⟨hLo K hK,hLo K hK⟩) J hJ
    have hLin := orderedDerivative_linearLp L₀ hf (J.map axis) (hHi J hJ).1
    have hQuad := orderedDerivative_linearLp L₁ hBilinear (J.map axis) hProd.1
    have hEq : orderedDerivative (J.map axis) F =
        orderedDerivative (J.map axis) (L₀ ∘ f)+
          orderedDerivative (J.map axis) (L₁ ∘ fun x => M (f x) (f x)) := by
      rw [hPoly]
      funext x
      exact orderedDerivative_add isOpen_univ (J.map axis) (L₀.contDiff.comp hf).contDiffOn
        (L₁.contDiff.comp hBilinear).contDiffOn (mem_univ x)
    rw [hEq]
    refine ⟨hLin.1.add hQuad.1,(lpNorm_add_le hLin.1 (by norm_num)).trans ?_⟩
    have hPower : (2:ℝ)^J.length ≤ (2:ℝ)^(m+1) := pow_le_pow_right₀ (by norm_num) hJ
    have hLower : lpNorm (orderedDerivative (J.map axis) (L₀ ∘ f)) 2 volume ≤ C*V₁ :=
      hLin.2.trans (mul_le_mul hL₀ (hHi J hJ).2 lpNorm_nonneg hC.le)
    have hHigher : lpNorm (orderedDerivative (J.map axis) (L₁ ∘ fun x => M (f x) (f x))) 2 volume ≤
        (2:ℝ)^(m+1)*C*(V₁*V₀) := by
      have h := hQuad.2.trans (mul_le_mul_of_nonneg_left hProd.2 (norm_nonneg L₁))
      rw [mul_comm V₀ V₁,max_self] at h
      refine h.trans ?_
      calc
        _ = (2:ℝ)^J.length*(‖L₁‖*K*‖M‖)*(V₁*V₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hPower hL₁ (by positivity) (by positivity)) (mul_nonneg hV₁ hV₀.le)
    exact (add_le_add hLower hHigher).trans_eq (by dsimp only [B]; ring)
  let D (i : Fin 3) := orderedDerivative ((l++[i]).map axis) F
  have hD (i : Fin 3) : MemLp (D i) 2 (volume : Measure Space) ∧
      lpNorm (D i) 2 volume ≤ B := hDF (l++[i]) (by simp only [List.length_append,List.length_singleton]; omega)
  have hEach (x : Space) (i : Fin 3) : G x i = D i x := by
    calc
      _ = orderedDerivative (l.map axis) (fun y => A y i) x :=
        (orderedDerivative_map isOpen_univ _ (EuclideanSpace.proj i) hA.contDiffOn (mem_univ x)).symm
      _ = _ := by rw [hGradCoord i]; simp only [D,List.map_append,List.map_singleton,
        orderedDerivative_append_eq,orderedDerivative]
  have hBasis (u : Space) : (∑ i : Fin 3, u i • axis i) = u := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u
  have hPoint (x : Space) : ‖G x‖ ≤ ∑ i : Fin 3, ‖D i x‖ := calc
    _ = ‖∑ i : Fin 3, G x i • axis i‖ := congrArg norm (hBasis (G x)).symm
    _ ≤ ∑ i : Fin 3, ‖G x i • axis i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,hEach,show ∀ i : Fin 3, ‖axis i‖ = 1 from
      fun i => by simp [axis,PiLp.norm_single],mul_one]
  let J (i : Fin 3) (x : Space) := ‖D i x‖
  have hSum : MemLp (∑ i : Fin 3, J i) 2 (volume : Measure Space) :=
    memLp_finsetSum' _ (fun i _ => (hD i).1.norm)
  have hG : Continuous G := continuousOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ _ hA.contDiffOn).continuousOn
  have hDom (x : Space) : ‖G x‖ ≤ (∑ i : Fin 3, J i) x := by
    simpa only [Finset.sum_apply,J] using hPoint x
  refine ⟨hSum.mono hG.aestronglyMeasurable
    (Eventually.of_forall fun x => (hDom x).trans (le_abs_self _)),?_⟩
  calc
    _ ≤ lpNorm (∑ i : Fin 3, J i) 2 volume := lpNorm_mono_real hSum hDom
    _ ≤ ∑ i : Fin 3, lpNorm (J i) 2 volume := lpNorm_sum_le (fun i _ => (hD i).1.norm) (by norm_num)
    _ ≤ ∑ _ : Fin 3, B := sum_le_sum (fun i _ => by
      dsimp only [J]
      exact (lpNorm_norm (hD i).1.1 2).le.trans (hD i).2)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp only [B]; ring

end ChaplyginBlowup.Acoustic
