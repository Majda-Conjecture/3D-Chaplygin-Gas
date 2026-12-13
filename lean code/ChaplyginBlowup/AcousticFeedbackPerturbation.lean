import ChaplyginBlowup.AcousticPhysicalFeedbackDecomposition
import ChaplyginBlowup.SmoothBilinearSobolev

/-! The perturbation of the fixed acoustic feedback has a decaying
coefficient in every term. Multiplying by the fixed weight contributes
only its uniform derivative bounds. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace ENNReal Topology

namespace ChaplyginBlowup.Acoustic

theorem orderedDerivative_boundedSmooth_product {K E F : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : K →L[ℝ] E →L[ℝ] F) {g : Space → K} (hg : ContDiff ℝ ∞ g)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) {m : ℕ} {N B : ℝ}
    (hB : ∀ I : List (Fin 3), I.length ≤ m → ∀ x, ‖orderedDerivative (I.map axis) g x‖ ≤ B)
    (hF : ∀ I : List (Fin 3), I.length ≤ m →
      let D := orderedDerivative (I.map axis) f
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ N)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let D := orderedDerivative (I.map axis) (fun x => P (g x) (f x))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ (2:ℝ)^I.length*(‖P‖*B)*N := by
  intro D
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 0)
  let C := ‖P‖*B
  have hC : 0 ≤ C := by positivity
  let U (q : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (orderedDerivative (q.1.map axis) g x) (orderedDerivative (q.2.map axis) f x)
  have he : D = ((derivativePartitions I).map U).sum := by
    funext x
    have heq := orderedDerivative_clm_apply isOpen_univ (I.map axis)
      (P.contDiff.comp hg).contDiffOn hf.contDiffOn (mem_univ x)
    change D x = _ at heq
    simp only [heq,derivativePartitions_map,List.map_map]
    let ev : (Space → F) →ₗ[ℝ] F := LinearMap.proj x
    change _ = ev (((derivativePartitions I).map U).sum)
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    change orderedDerivative (q.1.map axis) (P ∘ g) x (orderedDerivative (q.2.map axis) f x) = U q x
    rw [orderedDerivative_map isOpen_univ _ P hg.contDiffOn (mem_univ x)]
    rfl
  have hTerm (q : List (Fin 3) × List (Fin 3)) (hq : q ∈ derivativePartitions I) :
      MemLp (U q) 2 (volume : Measure Space) ∧ lpNorm (U q) 2 volume ≤ C*N := by
    have hLength := derivativePartitions_length hq
    let K := orderedDerivative (q.2.map axis) f
    have hK := hF q.2 (by omega)
    have hV (x : Space) : ‖orderedDerivative (q.1.map axis) g x‖ ≤ B :=
      hB q.1 (by omega) x
    have hPoint (x : Space) : ‖U q x‖ ≤ C*‖K x‖ := calc
      _ ≤ ‖P (orderedDerivative (q.1.map axis) g x)‖*‖K x‖ := (P _).le_opNorm _
      _ ≤ (‖P‖*‖orderedDerivative (q.1.map axis) g x‖)*‖K x‖ :=
        mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _)
      _ ≤ C*‖K x‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hV x) (norm_nonneg P)) (norm_nonneg (K x))
    have hContinuous : Continuous (U q) := continuousOn_univ.mp
      (((P.contDiff.comp_contDiffOn (orderedDerivative_contDiffOn isOpen_univ _ hg.contDiffOn)).clm_apply
        (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuousOn)
    have hMem := hK.1.of_le_mul hContinuous.aestronglyMeasurable (Eventually.of_forall hPoint)
    have hNorm := lpNorm_mono_real (hK.1.norm.const_mul C) hPoint
    change lpNorm (U q) 2 volume ≤ lpNorm (C • fun x => ‖K x‖) 2 volume at hNorm
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC,lpNorm_norm hK.1.1] at hNorm
    exact ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_left hK.2 hC)⟩
  rw [he]
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (derivativePartitions I) U (C*N) hTerm
  simp only [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat] at hNorm
  exact ⟨hMem,hNorm.trans_eq (mul_assoc _ _ _).symm⟩

private theorem orderedDerivative_fixedWeight_product {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Space →L[ℝ] E →L[ℝ] F) {a R : ℝ} (hR : 0 < R)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) {m : ℕ} {N : ℝ}
    (hF : ∀ I : List (Fin 3), I.length ≤ m →
      let D := orderedDerivative (I.map axis) f
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ N)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let D := orderedDerivative (I.map axis) (fun x => P (conjugatingLogGradient a R x) (f x))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ (2:ℝ)^I.length*(‖P‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)))*N := by
  intro D
  let g := conjugatingLogGradient a R
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  exact orderedDerivative_boundedSmooth_product P hg hf
    (norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR) hF I hI

set_option maxHeartbeats 11200000 in
/-- The logarithmic weight acts on the decaying momentum residual
using its gradient, including when the residual itself lacks an L² norm. -/
theorem exists_conjugatingLogGradient_residual_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ) {R : ℝ}, 0 < R →
    ∀ {e : Space → ℝ}, ContDiff ℝ ∞ e → Tendsto e (cocompact Space) (𝓝 0) →
    ∀ {N : ℝ} {m : ℕ}, 0 ≤ N →
    MemLp (gradient e) 2 (volume : Measure Space) →
    lpNorm (gradient e) 2 volume ≤ N →
    (∀ J : List (Fin 3), J ≠ [] → J.length ≤ m →
      let F := orderedDerivative (J.map axis) e
      MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 volume ≤ N) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis) (fun x => e x • conjugatingLogGradient a R x)
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ (2:ℝ)^I.length*(C * |a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))*N := by
  obtain ⟨K,hHardy⟩ := exists_conjugatingLogGradient_residual_bound
  let C : ℝ := 1+(K:ℝ)
  have hK : 0 ≤ (K:ℝ) := NNReal.coe_nonneg _
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro a R hR e he hDecay N m hN hGrad hGradN hDer I hI D
  let B := |a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)
  let g := conjugatingLogGradient a R
  let term (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
    orderedDerivative (J.1.map axis) e x • orderedDerivative (J.2.map axis) g x
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hg := conjugatingLogGradient_contDiff a hR
  have heq : D = ((derivativePartitions I).map term).sum := by
    funext x
    rw [show D x = _ from orderedDerivative_smul_eq_partitionSum (I.map axis) he hg x,
      derivativePartitions_map,List.map_map]
    let ev : (Space → Space) →ₗ[ℝ] Space := LinearMap.proj x
    change _ = ev (((derivativePartitions I).map term).sum)
    rw [map_list_sum,List.map_map] <;> rfl
  have hTerm (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ derivativePartitions I) :
      MemLp (term J) 2 (volume : Measure Space) ∧ lpNorm (term J) 2 volume ≤ C*B*N := by
    have hLength := derivativePartitions_length hJ
    let l := J.2.map axis
    have hUnit : ∀ d ∈ l, ‖d‖ ≤ 1 := by
      intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      simp [axis,PiLp.norm_single]
    have hLen : l.length ≤ m := by simp only [l,List.length_map]; omega
    have hExp : |a| * (R⁻¹)^l.length*(2:ℝ)^((l.length+1)^2) ≤ B := by
      have hPow : (R⁻¹)^l.length ≤ (max 1 (R⁻¹))^(m+1) :=
        (pow_le_pow_left₀ (inv_nonneg.mpr hR.le) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left 1 (R⁻¹)) (hLen.trans (Nat.le_succ _)))
      have hBase : (2:ℝ)^((l.length+1)^2) ≤ (2:ℝ)^((m+1)^2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.succ_le_succ hLen) 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPow (abs_nonneg _)) hBase (by positivity) (by positivity)
    have hs₁ := orderedDerivative_contDiffOn isOpen_univ (J.1.map axis) he.contDiffOn
    have hs₂ := orderedDerivative_contDiffOn isOpen_univ l hg.contDiffOn
    have hm : AEStronglyMeasurable (term J) (volume : Measure Space) :=
      (continuousOn_univ.mp (hs₁.smul hs₂).continuousOn).aestronglyMeasurable
    by_cases hE : J.1 = []
    · have hHard := hHardy a hR l hUnit he hDecay
      change eLpNorm (fun x => e x • orderedDerivative l g x) 2 volume ≤ _ at hHard
      have hVal : term J = fun x => e x • orderedDerivative l g x := by
        simp [term,hE,l,orderedDerivative]
      rw [← hVal] at hHard
      have hTop : ENNReal.ofReal (|a| * (R⁻¹)^l.length*(2:ℝ)^((l.length+1)^2))*(K:ℝ≥0∞)*
          eLpNorm (gradient e) 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
          hGrad.eLpNorm_ne_top
      have hMem : MemLp (term J) 2 (volume : Measure Space) :=
        ⟨hm,(lt_of_le_of_lt hHard (lt_top_iff_ne_top.mpr hTop))⟩
      have hReal := ENNReal.toReal_mono hTop hHard
      rw [toReal_eLpNorm hm,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (by positivity),toReal_eLpNorm hGrad.1] at hReal
      refine ⟨hMem,hReal.trans ?_⟩
      calc
        _ ≤ (B*K)*N := mul_le_mul (mul_le_mul_of_nonneg_right hExp hK) hGradN
          lpNorm_nonneg (mul_nonneg hB hK)
        _ = (K*B)*N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hB) hN
    · obtain ⟨hF,hFNorm⟩ := hDer J.1 hE (by omega)
      have hUniform (x : Space) : ‖orderedDerivative l g x‖ ≤ B :=
        norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR J.2 (by omega) x
      let F := orderedDerivative (J.1.map axis) e
      have hp (x : Space) : ‖term J x‖ ≤ B*‖F x‖ := by
        dsimp only [term]
        rw [norm_smul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hUniform x) (norm_nonneg _)
      have hLp := lpNorm_mono_real (hF.norm.const_mul B) hp
      change lpNorm (term J) 2 volume ≤ lpNorm (B • fun x => ‖F x‖) 2 volume at hLp
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hB,lpNorm_norm hF.1] at hLp
      refine ⟨hF.of_le_mul hm (Eventually.of_forall hp),hLp.trans ?_⟩
      calc
        _ ≤ B*N := mul_le_mul_of_nonneg_left hFNorm hB
        _ = 1*B*N := by rw [one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB) hN
  rw [heq]
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (derivativePartitions I) term (C*B*N) hTerm
  refine ⟨hMem,hNorm.trans_eq ?_⟩
  simp only [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat,B]
  ring

set_option maxHeartbeats 14000000 in
/-- The residual term in the material derivative of the weighted skew
coefficient needs only the original derivatives of the momentum residual. -/
theorem exists_residualLogGradient_inner_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ) {R : ℝ}, 0 < R →
    ∀ {e : Space → Space}, ContDiff ℝ ∞ e → Tendsto e (cocompact Space) (𝓝 0) →
    ∀ {N : ℝ} {m : ℕ}, 0 ≤ N →
    (∀ J : List (Fin 3), J.length ≤ m →
      let E := orderedDerivative (J.map axis) (fderiv ℝ e)
      MemLp E 2 (volume : Measure Space) ∧ lpNorm E 2 volume ≤ N) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis) (fun x => ⟪e x,conjugatingLogGradient a R x⟫)
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ 3*((2:ℝ)^I.length*(C * |a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))*N) := by
  obtain ⟨C,hC,hHardy⟩ := exists_conjugatingLogGradient_residual_wordLp_bound
  refine ⟨C,hC,?_⟩
  intro a R hR e he hDecay N m hN hE I hI D
  let B := (2:ℝ)^I.length*(C * |a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))*N
  let g := conjugatingLogGradient a R
  let P (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let f (i : Fin 3) := P i ∘ e
  let q (i : Fin 3) (x : Space) := P i (f i x • g x)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hf (i : Fin 3) : ContDiff ℝ ∞ (f i) := (P i).contDiff.comp he
  have hq (i : Fin 3) : ContDiff ℝ ∞ (q i) := (P i).contDiff.comp ((hf i).smul hg)
  have hP (i : Fin 3) : ‖P i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by simpa only [P,PiLp.proj_apply,one_mul] using PiLp.norm_apply_le u i)
  have hF (i : Fin 3) (x : Space) : fderiv ℝ (f i) x = (P i).comp (fderiv ℝ e x) :=
    ((P i).hasFDerivAt.comp x ((he.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hTerm (i : Fin 3) :
      MemLp (orderedDerivative (I.map axis) (q i)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) (q i)) 2 volume ≤ B := by
    have hDec : Tendsto (f i) (cocompact Space) (𝓝 0) := by
      simpa only [f,map_zero] using ((P i).continuous.continuousAt (x := 0)).tendsto.comp hDecay
    obtain ⟨hE₀,hEN⟩ := hE [] (Nat.zero_le m)
    change MemLp (fderiv ℝ e) 2 (volume : Measure Space) at hE₀
    change lpNorm (fderiv ℝ e) 2 volume ≤ N at hEN
    have hFGrad : ContDiff ℝ ∞ (fderiv ℝ (f i)) := (hf i).fderiv_right (by simp)
    have hGrad : Continuous (gradient (f i)) :=
      (InnerProductSpace.toDual ℝ Space).symm.continuous.comp hFGrad.continuous
    have hDiag (x : Space) : ‖gradient (f i) x‖ ≤ ‖fderiv ℝ e x‖ := by
      rw [gradient,LinearIsometryEquiv.norm_map,hF]
      have h := mul_le_mul_of_nonneg_right (hP i) (norm_nonneg (fderiv ℝ e x))
      simpa only [one_mul] using (opNorm_comp_le (P i) (fderiv ℝ e x)).trans h
    have hGradM := hE₀.of_le hGrad.aestronglyMeasurable (Eventually.of_forall hDiag)
    have hGradB := (lpNorm_mono_real hE₀.norm hDiag).trans
      ((lpNorm_norm hE₀.1 2).trans_le hEN)
    have hDer (J : List (Fin 3)) (hJ : J ≠ []) (hm : J.length ≤ m) :
        MemLp (orderedDerivative (J.map axis) (f i)) 2 (volume : Measure Space) ∧
          lpNorm (orderedDerivative (J.map axis) (f i)) 2 volume ≤ N := by
      cases J with
      | nil => exact (hJ rfl).elim
      | cons j J =>
        let M := (P i).comp (ContinuousLinearMap.apply ℝ Space (axis j))
        have hM : ‖M‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
          change ‖P i (A (axis j))‖ ≤ _
          have hAxis : ‖axis j‖ = 1 := by simp [axis,PiLp.norm_single]
          calc
            _ ≤ ‖P i‖*‖A (axis j)‖ := (P i).le_opNorm _
            _ ≤ 1*‖A (axis j)‖ := mul_le_mul_of_nonneg_right (hP i) (norm_nonneg _)
            _ ≤ 1*‖A‖ := mul_le_mul_of_nonneg_left
              ((A.le_opNorm (axis j)).trans_eq (by rw [hAxis,mul_one])) zero_le_one
        have hEq : directional (axis j) (f i) = M ∘ fderiv ℝ e := funext fun x => by
          rw [directional,hF]
          rfl
        have heq : orderedDerivative ((j::J).map axis) (f i) =
            orderedDerivative (J.map axis) (M ∘ fderiv ℝ e) := by
          rw [← hEq]
          funext x
          exact (orderedDerivative_directional isOpen_univ (J.map axis) (axis j)
            (hf i).contDiffOn (mem_univ x)).symm
        obtain ⟨hmJ,hNorm⟩ := hE J (by simp only [List.length_cons] at hm; omega)
        rw [heq]
        have h := orderedDerivative_linearLp M (he.fderiv_right (by simp)) _ hmJ
        exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_right hM lpNorm_nonneg).trans (by simpa using hNorm))⟩
    have h := hHardy a hR (hf i) hDec hN hGradM hGradB hDer I hI
    have hOut := orderedDerivative_linearLp (P i) ((hf i).smul hg) (I.map axis) h.1
    exact ⟨hOut.1,hOut.2.trans
      ((mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)).trans (by
        simpa only [one_mul,B] using mul_le_mul_of_nonneg_right (hP i) hB))⟩
  have heq : (fun x => ⟪e x,g x⟫) = fun x => ∑ i, q i x := by
    funext x
    have hBasis : ∑ i : Fin 3, e x i • axis i = e x := by
      simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (e x)
    calc
      _ = ⟪∑ i : Fin 3, e x i • axis i,g x⟫ := by rw [hBasis]
      _ = _ := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left,real_inner_comm (g x) (axis i),Newtonian.inner_axis]
        simp [q,f,g,P,smul_eq_mul]
  have hSum : D = ∑ i : Fin 3, orderedDerivative (I.map axis) (q i) := by
    funext x
    change orderedDerivative (I.map axis) (fun y => ⟪e y,g y⟫) x = _
    rw [heq,orderedDerivative_finset_sum isOpen_univ _ Finset.univ q (fun i _ => (hq i).contDiffOn)
      (mem_univ x)] <;> simp
  rw [hSum]
  refine ⟨memLp_finsetSum' Finset.univ (fun i _ => (hTerm i).1),
    (lpNorm_sum_le (fun i _ => (hTerm i).1) (by norm_num)).trans ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, B := Finset.sum_le_sum (fun i _ => (hTerm i).2)
    _ = _ := by simp [B,Finset.sum_const,nsmul_eq_mul]

private theorem orderedDerivative_addLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Space)
    {F G : ℝ} (hF : MemLp (orderedDerivative l f) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l f) 2 volume ≤ F)
    (hG : MemLp (orderedDerivative l g) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l g) 2 volume ≤ G) :
    let D := orderedDerivative l (f+g)
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ F+G := by
  intro D
  have he : D = orderedDerivative l f+orderedDerivative l g := funext fun x =>
    orderedDerivative_add isOpen_univ l hf.contDiffOn hg.contDiffOn (mem_univ x)
  rw [he]
  exact ⟨hF.1.add hG.1,(lpNorm_add_le hF.1 (by norm_num)).trans (add_le_add hF.2 hG.2)⟩

private def scalarDriftMap : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  ((compL ℝ AcousticFibre ℝ AcousticFibre) (energyPairMap.comp (inl ℝ ℝ Space))).comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.fstL 2 ℝ ℝ Space))

private theorem scalarFeedback_perturbation (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) :
    let g := conjugatingLogGradient a R z.2
    weightedKineticScalarFeedback a R c γ v z-staticScalarFeedbackMap g =
      scalarDriftMap (2*γ z+⟪v z,g⟫)+staticScalarFeedbackMap (((c z)⁻¹-1) • g) := by
  intro g
  rw [← weightedKineticScalarFeedback_static a R z]
  apply ContinuousLinearMap.ext
  intro w
  let A := weightedScalarOperator a R c γ v z (w.fst,w.snd)
  let B := weightedScalarOperator a R (fun _ => 1) (fun _ => 0) (fun _ => 0) z (w.fst,w.snd)
  change energyPairMap (A,0)-energyPairMap (B,0) =
    energyPairMap ((2*γ z+⟪v z,g⟫)*w.fst,0)+ -energyPairMap (⟪((c z)⁻¹-1) • g,w.snd⟫,0)
  simp only [← map_neg,← map_add,← map_sub]
  apply congrArg energyPairMap
  apply Prod.ext
  · change A-B = (2*γ z+⟪v z,g⟫)*w.fst+ -⟪((c z)⁻¹-1) • g,w.snd⟫
    have h : A-B = (2*γ z+⟪v z,g⟫)*w.fst-((c z)⁻¹-1)*⟪g,w.snd⟫ :=
      weightedScalarOperator_sub_static_apply a R c γ v z w.fst w.snd
    rw [h,real_inner_smul_left,sub_eq_add_neg]
  · simp

set_option maxHeartbeats 14200000 in
theorem exists_physicalFeedback_perturbation_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a R : ℝ}, 0 < R → ∀ {m : ℕ} {N : ℝ}, 0 ≤ N →
    ∀ (t : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let V (x : Space) := v (t,x)
    let H (x : Space) := velocitySkew v (t,x)
    let J (x : Space) := (2:ℝ) • velocityJacobian v (t,x)
    let C₃ (x : Space) := c (t,x)^3-1
    let C₁ (x : Space) := (c (t,x))⁻¹-1
    let C₀ (x : Space) := c (t,x)-1
    let G (x : Space) := γ (t,x)
    let g := conjugatingLogGradient a R
    let Qp (x : Space) := hilbertOperatorEntries B
      (weightedKineticPressureFeedback a R c v (t,x)-staticPressureFeedbackMap (g x))
    let Qs (x : Space) := hilbertOperatorEntries B
      (weightedKineticScalarFeedback a R c γ v (t,x)-staticScalarFeedbackMap (g x))
    let Qv (x : Space) := hilbertOperatorEntries B
      (weightedVelocityAcousticSource a R c γ v (t,x)-staticScalarFeedbackMap (g x))
    let normBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) :=
      ∀ I : List (Fin 3), I.length ≤ m →
        let D := orderedDerivative (I.map axis) f
        MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ N
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ H → ContDiff ℝ ∞ J → ContDiff ℝ ∞ C₃ → ContDiff ℝ ∞ C₁ →
      ContDiff ℝ ∞ C₀ → ContDiff ℝ ∞ G →
    normBound V → normBound H → normBound J → normBound C₃ → normBound C₁ → normBound C₀ → normBound G →
    ∀ I : List (Fin 3), I.length ≤ m →
      let Dp := orderedDerivative (I.map axis) Qp
      let Ds := orderedDerivative (I.map axis) Qs
      let Dv := orderedDerivative (I.map axis) Qv
      let K := C*(1+(2:ℝ)^I.length*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)))*N
      (MemLp Dp 2 (volume : Measure Space) ∧ lpNorm Dp 2 volume ≤ K) ∧
      (MemLp Ds 2 (volume : Measure Space) ∧ lpNorm Ds 2 volume ≤ K) ∧
      (MemLp Dv 2 (volume : Measure Space) ∧ lpNorm Dv 2 volume ≤ K) := by
  let Vp := (innerSL ℝ (E := Space)).flip
  let Mp := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).flip
  let P := hilbertOperatorEntries B
  let Kp := ‖vectorDriftMap‖*‖Vp‖+‖staticPressureFeedbackMap‖*‖Mp‖+‖pressureSkewMap‖
  let Ks := ‖scalarDriftMap‖*‖Vp‖+‖staticScalarFeedbackMap‖*‖Mp‖+2*‖scalarDriftMap‖
  let Kv := ‖vectorDriftMap‖*‖Vp‖+‖staticScalarFeedbackMap‖*‖Mp‖+(‖vectorDriftMap‖+‖pressureSkewMap‖)
  have hKp : 0 ≤ Kp := by dsimp only [Kp]; positivity
  have hKs : 0 ≤ Ks := by dsimp only [Ks]; positivity
  have hKv : 0 ≤ Kv := by dsimp only [Kv]; positivity
  refine ⟨1+‖P‖*(Kp+Ks+Kv),by positivity,?_⟩
  intro a R hR m N hN t c γ v V H J C₃ C₁ C₀ G g Qp Qs Qv normBound hV hH hJ hC₃ hC₁ hC₀ hG
    hVn hHn hJn hC₃n hC₁n hC₀n hGn I hI Dp Ds Dv K
  let l := I.map axis
  let W := (2:ℝ)^I.length*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  let X (x : Space) := Vp (g x) (V x)
  let Y (a : Space → ℝ) (x : Space) := Mp (g x) (a x)
  let G₂ (x : Space) := (2:ℝ)*G x
  have hXeval (x : Space) : X x = ⟪v (t,x),conjugatingLogGradient a R x⟫ := by
    simp only [X,V,Vp,g,ContinuousLinearMap.flip_apply,innerSL_apply_apply]
  have hX : ContDiff ℝ ∞ X := (Vp.contDiff.comp hg).clm_apply hV
  have hY (a : Space → ℝ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (Y a) :=
    (Mp.contDiff.comp hg).clm_apply ha
  have hG₂ : ContDiff ℝ ∞ G₂ := contDiff_const.mul hG
  have hXn : MemLp (orderedDerivative l X) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l X) 2 volume ≤ W*‖Vp‖*N := by
    have h := orderedDerivative_fixedWeight_product Vp (a := a) hR hV hVn I hI
    exact ⟨h.1,h.2.trans_eq (by dsimp only [W]; ring)⟩
  have hYn (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hn : normBound f) :
      MemLp (orderedDerivative l (Y f)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l (Y f)) 2 volume ≤ W*‖Mp‖*N := by
    have h := orderedDerivative_fixedWeight_product Mp (a := a) hR hf hn I hI
    exact ⟨h.1,h.2.trans_eq (by dsimp only [W]; ring)⟩
  have hG₂n : MemLp (orderedDerivative l G₂) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l G₂) 2 volume ≤ 2*N := by
    let A := (2:ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hA : ‖A‖ ≤ 2 := by simp [A,norm_smul]
    have h := orderedDerivative_linearLp A hG l (hGn I hI).1
    exact ⟨h.1,h.2.trans (mul_le_mul hA (hGn I hI).2 lpNorm_nonneg (by norm_num))⟩
  let Xp := vectorDriftMap ∘ X
  let Hp := pressureSkewMap ∘ H
  let Yp := staticPressureFeedbackMap ∘ Y C₃
  let Xs := scalarDriftMap ∘ (G₂+X)
  let Ys := staticScalarFeedbackMap ∘ Y C₁
  let Xv := vectorDriftMap ∘ (G+X)
  let Jv := pressureSkewMap ∘ J
  let Yv := staticScalarFeedbackMap ∘ Y C₀
  have hXp : ContDiff ℝ ∞ Xp := vectorDriftMap.contDiff.comp hX
  have hHp : ContDiff ℝ ∞ Hp := pressureSkewMap.contDiff.comp hH
  have hYp : ContDiff ℝ ∞ Yp := staticPressureFeedbackMap.contDiff.comp (hY C₃ hC₃)
  have hXs : ContDiff ℝ ∞ Xs := scalarDriftMap.contDiff.comp (hG₂.add hX)
  have hYs : ContDiff ℝ ∞ Ys := staticScalarFeedbackMap.contDiff.comp (hY C₁ hC₁)
  have hXv : ContDiff ℝ ∞ Xv := vectorDriftMap.contDiff.comp (hG.add hX)
  have hJv : ContDiff ℝ ∞ Jv := pressureSkewMap.contDiff.comp hJ
  have hYv : ContDiff ℝ ∞ Yv := staticScalarFeedbackMap.contDiff.comp (hY C₀ hC₀)
  have hOpt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Space → E) (hf : ContDiff ℝ ∞ f) (M : E →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      {q : ℝ} (hn : MemLp (orderedDerivative l f) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative l f) 2 volume ≤ q) :
      MemLp (orderedDerivative l (M ∘ f)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative l (M ∘ f)) 2 volume ≤ ‖M‖*q := by
    have h := orderedDerivative_linearLp M hf l hn.1
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hn.2 (norm_nonneg _))⟩
  have hp := orderedDerivative_addLp (hXp.add hHp) hYp l
    (orderedDerivative_addLp hXp hHp l (hOpt X hX vectorDriftMap hXn)
      (hOpt H hH pressureSkewMap (hHn I hI)))
    (hOpt (Y C₃) (hY C₃ hC₃) staticPressureFeedbackMap (hYn C₃ hC₃ hC₃n))
  have hs := orderedDerivative_addLp hXs hYs l
    (hOpt (G₂+X) (hG₂.add hX) scalarDriftMap (orderedDerivative_addLp hG₂ hX l hG₂n hXn))
    (hOpt (Y C₁) (hY C₁ hC₁) staticScalarFeedbackMap (hYn C₁ hC₁ hC₁n))
  have hv := orderedDerivative_addLp (hXv.add hJv) hYv l
    (orderedDerivative_addLp hXv hJv l
      (hOpt (G+X) (hG.add hX) vectorDriftMap (orderedDerivative_addLp hG hX l (hGn I hI) hXn))
      (hOpt J hJ pressureSkewMap (hJn I hI)))
    (hOpt (Y C₀) (hY C₀ hC₀) staticScalarFeedbackMap (hYn C₀ hC₀ hC₀n))
  have hpMap : Qp = P ∘ (Xp+Hp+Yp) := funext fun x => by
    apply congrArg P
    simpa [Xp,Hp,Yp,hXeval,Y,Mp,H,C₃,g] using pressureFeedback_perturbation a R c v (t,x)
  have hsMap : Qs = P ∘ (Xs+Ys) := funext fun x => by
    apply congrArg P
    simpa [Xs,Ys,hXeval,Y,Mp,G₂,G,C₁,g] using scalarFeedback_perturbation a R c γ v (t,x)
  have hvMap : Qv = P ∘ (Xv+Jv+Yv) := funext fun x => by
    apply congrArg P
    simpa [Xv,Jv,Yv,hXeval,Y,Mp,G,J,C₀,g] using velocitySource_perturbation a R c γ v (t,x)
  rw [show Dp = orderedDerivative l (P ∘ (Xp+Hp+Yp)) from congrArg (orderedDerivative l) hpMap,
    show Ds = orderedDerivative l (P ∘ (Xs+Ys)) from congrArg (orderedDerivative l) hsMap,
    show Dv = orderedDerivative l (P ∘ (Xv+Jv+Yv)) from congrArg (orderedDerivative l) hvMap]
  have hpb := orderedDerivative_linearLp P ((hXp.add hHp).add hYp) l hp.1
  have hsb := orderedDerivative_linearLp P (hXs.add hYs) l hs.1
  have hvb := orderedDerivative_linearLp P ((hXv.add hJv).add hYv) l hv.1
  have hCommon {c₀ c₁ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h : c₀+c₁ ≤ Kp+Ks+Kv) :
      ‖P‖*((c₀*W+c₁)*N) ≤ (1+‖P‖*(Kp+Ks+Kv))*(1+W)*N := by
    have hDist : c₀*W+c₁ ≤ (c₀+c₁)*(1+W) := by nlinarith only [h₀,mul_nonneg h₁ hW]
    have hcoeff := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+W)
    have hL := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hDist.trans hcoeff) hN) (norm_nonneg P)
    calc
      _ ≤ ‖P‖*(((Kp+Ks+Kv)*(1+W))*N) := hL
      _ = (‖P‖*(Kp+Ks+Kv))*(1+W)*N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) hN
  refine ⟨⟨hpb.1,hpb.2.trans ?_⟩,⟨hsb.1,hsb.2.trans ?_⟩,⟨hvb.1,hvb.2.trans ?_⟩⟩
  · have hCost := hCommon (c₀ := ‖vectorDriftMap‖*‖Vp‖+‖staticPressureFeedbackMap‖*‖Mp‖)
      (c₁ := ‖pressureSkewMap‖) (by positivity) (norm_nonneg pressureSkewMap) (by
        change Kp ≤ Kp+Ks+Kv
        exact (le_add_of_nonneg_right hKs).trans (le_add_of_nonneg_right hKv))
    exact (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg P)).trans
      (le_trans (le_of_eq (by ring)) hCost)
  · have hCost := hCommon (c₀ := ‖scalarDriftMap‖*‖Vp‖+‖staticScalarFeedbackMap‖*‖Mp‖)
      (c₁ := 2*‖scalarDriftMap‖) (by positivity) (by positivity) (by
        change Ks ≤ Kp+Ks+Kv
        exact (le_add_of_nonneg_left hKp).trans (le_add_of_nonneg_right hKv))
    exact (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg P)).trans
      (le_trans (le_of_eq (by ring)) hCost)
  · have hCost := hCommon (c₀ := ‖vectorDriftMap‖*‖Vp‖+‖staticScalarFeedbackMap‖*‖Mp‖)
      (c₁ := ‖vectorDriftMap‖+‖pressureSkewMap‖) (by positivity) (by positivity) (by
        change Kv ≤ Kp+Ks+Kv
        exact le_add_of_nonneg_left (add_nonneg hKp hKs))
    exact (mul_le_mul_of_nonneg_left hv.2 (norm_nonneg P)).trans
      (le_trans (le_of_eq (by ring)) hCost)

end ChaplyginBlowup.Acoustic
