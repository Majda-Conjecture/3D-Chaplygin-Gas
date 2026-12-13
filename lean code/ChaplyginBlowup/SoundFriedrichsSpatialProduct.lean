import ChaplyginBlowup.SoundFriedrichs
import ChaplyginBlowup.SoundBoundedMollifier
import ChaplyginBlowup.SpatialMollifierJetFields
import ChaplyginBlowup.SpatialSymmetricEnergy
import ChaplyginBlowup.SpatialWeakOperatorProduct
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.SpatialCoefficientDifferentiation

/-! Exact Leibniz terms for the physical Friedrichs equation. The
coefficient field and all of its weak derivatives come from its state. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 4100000 in
theorem soundMollifiedField_append_direction (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (l : List Space) (e : Space) :
    soundMollifiedField n u (l ++ [e]) = soundMollifiedField n u (e :: l) := by
  have hDir (a : Space) (k : List Space) :
      directional a (soundMollifiedField n u k) = soundMollifiedField n u (a :: k) :=
    funext fun x => soundMollifiedField_fderiv n u hu k a x
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    have hSmooth : ContDiff ℝ ∞ (soundMollifiedField n u l) :=
      spatialMollifierJetField_smooth n [] (u l)
    change soundMollifiedField n u (a :: (l ++ [e])) x = soundMollifiedField n u (e :: a :: l) x
    rw [← hDir a (l ++ [e]),ih,← hDir e l,← hDir e (a :: l),← hDir a l]
    exact directional_comm isOpen_univ a e hSmooth.contDiffOn (mem_univ x)

theorem spatialMollifier_append_direction (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (l : List Space) (e : Space) :
    spatialMollifier n (u (l ++ [e])) = spatialMollifier n (u (e :: l)) := by
  have he : soundMollifiedField n u (l ++ [e]) =ᵐ[volume] soundMollifiedField n u (e :: l) :=
    Eventually.of_forall (congrFun (soundMollifiedField_append_direction n u hu l e))
  exact Lp.ext ((soundMollifiedField_ae n u (l ++ [e])).trans
    (he.trans (soundMollifiedField_ae n u (e :: l)).symm))

private def soundFriedrichsCoefficientField (n : ℕ) (u : List Space → L²) (e : Space)
    (l : List Space) (x : Space) : AcousticFibre →L[ℝ] AcousticFibre :=
  soundPrincipal e ((if l = [] then soundRest else 0)+soundMollifiedField n u l x)

private theorem soundMollifiedCoefficient_smooth (n : ℕ) (u : List Space → L²)
    (e : Space) (l : List Space) :
    ContDiff ℝ ∞ (soundFriedrichsCoefficientField n u e l) :=
  (soundPrincipal e).contDiff.comp (contDiff_const.add (spatialMollifierJetField_smooth n [] (u l)))

private theorem soundMollifiedCoefficient_fderiv (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (e : Space)
    (l : List Space) (a x : Space) :
    fderiv ℝ (soundFriedrichsCoefficientField n u e l) x a =
      soundFriedrichsCoefficientField n u e (a :: l) x := by
  have hV : DifferentiableAt ℝ (soundMollifiedField n u l) x :=
    (spatialMollifierJetField_smooth n [] (u l)).differentiable (by simp) x
  let s : AcousticFibre := if l = [] then soundRest else 0
  have hF := (soundPrincipal e).hasFDerivAt.comp x (hV.hasFDerivAt.const_add s)
  have he : fderiv ℝ (soundFriedrichsCoefficientField n u e l) x =
      (soundPrincipal e).comp (fderiv ℝ (soundMollifiedField n u l) x) := hF.fderiv
  rw [he,comp_apply,soundMollifiedField_fderiv n u hu]
  simp only [soundFriedrichsCoefficientField,List.cons_ne_nil,if_false,zero_add]

private theorem soundMollifiedCoefficient_bound (n : ℕ) (u : List Space → L²) (e : Space)
    (l : List Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖soundFriedrichsCoefficientField n u e l x‖ ≤ C := by
  let s : AcousticFibre := if l = [] then soundRest else 0
  let C := lpNorm (spatialMollifierJetKernel n []) 2 (volume : Measure Space)*‖u l‖
  have hC : 0 ≤ C := mul_nonneg lpNorm_nonneg (norm_nonneg (u l))
  refine ⟨‖soundPrincipal e‖*(‖s‖+C),mul_nonneg (soundPrincipal e).opNorm_nonneg
    (add_nonneg (norm_nonneg s) hC),fun x => ?_⟩
  apply ((soundPrincipal e).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add le_rfl (spatialMollifierJetField_norm_le n [] (u l) x))

private theorem soundMollifiedCoefficient_memLp (n : ℕ) (u : List Space → L²) (e : Space)
    (l : List Space) :
    MemLp (soundFriedrichsCoefficientField n u e l) ⊤ (volume : Measure Space) := by
  obtain ⟨C,_,hC⟩ := soundMollifiedCoefficient_bound n u e l
  exact memLp_top_of_bound (soundMollifiedCoefficient_smooth n u e l).continuous.aestronglyMeasurable
    C (Eventually.of_forall hC)

def soundMollifiedMultiplier (n : ℕ) (u : List Space → L²) (e : Space)
    (l : List Space) : L² →L[ℝ] L² :=
  spatialCoefficientL2 (soundMollifiedCoefficient_memLp n u e l)

theorem soundMollifiedMultiplier_ae (n : ℕ) (u : List Space → L²) (e : Space)
    (l : List Space) (q : L²) :
    (soundMollifiedMultiplier n u e l q : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal e ((if l = [] then soundRest else 0)+soundMollifiedField n u l x) (q x) :=
  spatialCoefficientL2_ae (soundMollifiedCoefficient_memLp n u e l) q

private theorem soundMollifiedCoefficient_norm_le_of_ne_nil (n : ℕ) (u : List Space → L²)
    (e : Space) {l : List Space} (hl : l ≠ []) (x : Space) :
    ‖soundFriedrichsCoefficientField n u e l x‖ ≤ (2*‖e‖)*‖soundMollifiedField n u l x‖ := by
  simp only [soundFriedrichsCoefficientField,if_neg hl,zero_add]
  exact (soundPrincipal e).le_of_opNorm_le (soundPrincipal_norm_le e) _

theorem soundMollifiedMultiplier_apply_le_of_left_bound (n : ℕ) (u : List Space → L²)
    (e : Space) {l : List Space} (hl : l ≠ []) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x, ‖soundMollifiedField n u l x‖ ≤ C) (w : L²) :
    ‖soundMollifiedMultiplier n u e l w‖ ≤ ((2*‖e‖)*C)*‖w‖ := by
  have hA : ‖soundMollifiedMultiplier n u e l‖ ≤ (2*‖e‖)*C :=
    spatialCoefficientL2_norm_le _ (mul_nonneg (by positivity) hC)
      (Eventually.of_forall fun x => (soundMollifiedCoefficient_norm_le_of_ne_nil n u e hl x).trans
        (mul_le_mul_of_nonneg_left (hB x) (by positivity)))
  exact (soundMollifiedMultiplier n u e l).le_of_opNorm_le hA w

theorem soundMollifiedMultiplier_apply_le_of_right_bound (n : ℕ) (u : List Space → L²)
    (e : Space) {l : List Space} (hl : l ≠ []) (k : List Space)
    {C : ℝ} (hB : ∀ x, ‖soundMollifiedField n u k x‖ ≤ C) :
    ‖soundMollifiedMultiplier n u e l (spatialMollifier n (u k))‖ ≤
      ((2*‖e‖)*C)*‖spatialMollifier n (u l)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spatialCoefficientL2_ae (soundMollifiedCoefficient_memLp n u e l)
    (spatialMollifier n (u k)),soundMollifiedField_ae n u k,soundMollifiedField_ae n u l]
    with x hx hk hy
  change soundMollifiedMultiplier n u e l (spatialMollifier n (u k)) x = _ at hx
  rw [hx,hk,hy]
  calc
    _ ≤ ‖soundFriedrichsCoefficientField n u e l x‖ * ‖soundMollifiedField n u k x‖ :=
      (soundFriedrichsCoefficientField n u e l x).le_opNorm _
    _ ≤ ((2*‖e‖)*‖soundMollifiedField n u l x‖)*C :=
      mul_le_mul (soundMollifiedCoefficient_norm_le_of_ne_nil n u e hl x) (hB x)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 5100000 in
theorem soundMollifiedMultiplier_principal_inner_le (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (i : Fin 3)
    (w : List Space → L²) (hw : ∀ l e, IsSpatialWeakDerivative e (w l) (w (e :: l)))
    (l : List Space) {C : ℝ} (hC : 0 ≤ C)
    (hCoeff : ∀ (j : Fin 3) (x : Space), ‖soundMollifiedField n u [axis j] x‖ ≤ C) :
    ⟪spatialMollifier n (w l), soundMollifiedMultiplier n u (axis i) []
        (spatialMollifier n (w (l ++ [axis i])))⟫ ≤
      (3*C)*‖spatialMollifier n (w l)‖^2 := by
  let A := soundFriedrichsCoefficientField n u (axis i) []
  have hAnorm (j : Fin 3) : ‖axis j‖ = 1 := by simp [axis,PiLp.norm_single]
  have hD (x : Space) : ‖fderiv ℝ A x‖ ≤ 6*C := by
    apply (opNorm_le_sum_axis _).trans
    have hTerm (j : Fin 3) : ‖fderiv ℝ A x (axis j)‖ ≤ 2*C := by
      change ‖fderiv ℝ (soundFriedrichsCoefficientField n u (axis i) []) x (axis j)‖ ≤ _
      rw [soundMollifiedCoefficient_fderiv n u hu]
      have h := soundMollifiedCoefficient_norm_le_of_ne_nil n u (axis i)
        (List.cons_ne_nil (a := axis j) (l := [])) x
      rw [hAnorm,mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hCoeff j x) (by norm_num))
    calc
      _ ≤ ∑ _j : Fin 3, 2*C := Finset.sum_le_sum (fun j _ => hTerm j)
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  have hSym : ∀ᵐ x ∂(volume : Measure Space), ∀ p q : AcousticFibre,
      ⟪p,A x q⟫ = ⟪A x p,q⟫ := Eventually.of_forall fun x p q => by
    dsimp only [A,soundFriedrichsCoefficientField,if_pos rfl]
    rw [soundPrincipal_apply]
    exact acousticPrincipal_inner _ _ _ _ _
  have hDer : IsSpatialWeakDerivative (axis i) (spatialMollifier n (w l))
      (spatialMollifier n (w (axis i :: l))) :=
    (hw l (axis i)).spatialTranslationAverage _ _ _
  rw [spatialMollifier_append_direction n w hw l (axis i)]
  have h := spatialCoefficient_principal_inner_le (soundMollifiedCoefficient_memLp n u (axis i) [])
    ((soundMollifiedCoefficient_smooth n u (axis i) []).of_le (by simp))
    (mul_nonneg (by norm_num) hC) hD hSym hDer
  simpa only [soundMollifiedMultiplier,hAnorm,mul_one,show (6*C)/2 = 3*C by ring] using h

set_option maxHeartbeats 8200000 in
theorem soundFriedrichsDirection_weakDerivatives (n : ℕ) (i : Fin 3) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (m : ℕ) :
    let B := soundMollifiedMultiplier n u (axis i)
    let q := fun l => spatialMollifier n (u (l ++ [axis i]))
    let F := fun l => B [] (q l)+spatialWeakCommutator B q l
    F [] = soundFriedrichsDirection n i (u []) ∧ HasSpatialWeakDerivativesTo m F := by
  intro B q F
  have hq : HasSpatialWeakDerivativesTo m q :=
    fun l a _ => (hu (l ++ [axis i]) a).spatialTranslationAverage _ _ _
  have hB (l : List Space) (a : Space) :
      ∀ z : L², Tendsto (fun j => spatialDifferenceCommutator a (differenceStep j) (B l) z)
        atTop (𝓝 (B (a :: l) z)) := by
    let A := soundFriedrichsCoefficientField n u (axis i) l
    let hA := soundMollifiedCoefficient_memLp n u (axis i) l
    have hA₁ : ContDiff ℝ 1 A := (soundMollifiedCoefficient_smooth n u (axis i) l).of_le (by simp)
    have hE (b : Space) :=
      soundMollifiedCoefficient_bound n u (axis i) (b :: l)
    choose C hC hCb using hE
    let D := ∑ j : Fin 3, C (axis j)
    have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hC (axis j)
    have hBd (x : Space) : ‖fderiv ℝ A x‖ ≤ D := by
      refine (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [soundMollifiedCoefficient_fderiv n u hu]
      exact hCb (axis j) x
    let hQ := memLp_spatialCoefficientDerivative hA₁ hBd a
    have he : spatialCoefficientL2 hQ = B (a :: l) := by
      apply ContinuousLinearMap.ext
      intro z
      apply Lp.ext
      filter_upwards [spatialCoefficientL2_ae hQ z,
        spatialCoefficientL2_ae (soundMollifiedCoefficient_memLp n u (axis i) (a :: l)) z]
        with x hx h₂
      rw [hx,show B (a :: l) z x = _ from h₂]
      change (fderiv ℝ (soundFriedrichsCoefficientField n u (axis i) l) x a) (z x) = _
      rw [soundMollifiedCoefficient_fderiv n u hu]
    intro z
    rw [← he]
    exact spatialDifferenceCommutator_tendsto hA hA₁ hD hBd a z
  refine ⟨?_,hq.operatorProduct B (fun l _ a => hB l a)⟩
  rw [show F [] = B [] (q []) from by simp only [F,spatialWeakCommutator_nil,add_zero]]
  have hD : q [] = spatialMollifierDerivative n (axis i) (u []) := by
    exact (spatialMollifierDerivative_eq_of_weakDerivative n (hu [] (axis i))).symm
  apply Lp.ext
  have hU := spatialMollifierJetField_ae n [] (u [])
  rw [spatialMollifierJet_nil] at hU
  filter_upwards [spatialCoefficientL2_ae (soundMollifiedCoefficient_memLp n u (axis i) []) (q []),
    soundFriedrichsDirection_ae n i (u []),hU] with x h₁ h₂ h₃
  change B [] (q []) x = _ at h₁
  rw [h₁,h₂,hD,h₃]
  rfl

theorem soundMollifiedMultiplier_apply_le_of_base_bound (n : ℕ) (u : List Space → L²)
    (e : Space) {C : ℝ} (hC : 0 ≤ C) (hSup : ∀ x, ‖soundMollifiedField n u [] x‖ ≤ C)
    (v : L²) :
    ‖soundMollifiedMultiplier n u e [] v‖ ≤ 2*‖e‖*(‖soundRest‖+C)*‖v‖ := by
  have hM : ‖soundMollifiedMultiplier n u e []‖ ≤ 2*‖e‖*(‖soundRest‖+C) := by
    apply spatialCoefficientL2_norm_le _ (by positivity)
    filter_upwards with x
    simp only [soundFriedrichsCoefficientField,if_pos rfl]
    apply ((soundPrincipal e).le_of_opNorm_le (soundPrincipal_norm_le e) _).trans
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl (hSup x))) (by positivity)
  exact (soundMollifiedMultiplier n u e []).le_of_opNorm_le hM v

set_option maxHeartbeats 6500000 in
theorem soundFriedrichsDirection_sub_remainder_le (n m : ℕ)
    (u w : List Space → L²) (i : Fin 3)
    (hu : IsSpatialWeakDerivative (axis i) (u []) (u [axis i]))
    (hw : IsSpatialWeakDerivative (axis i) (w []) (w [axis i]))
    {C : ℝ} (hC : ∀ x, ‖soundMollifiedField m w [axis i] x‖ ≤ C) :
    let e := axis i
    let J := spatialMollifier n
    let K := spatialMollifier m
    let B := soundMollifiedMultiplier n u e []
    let b := J (u [e])-K (w [e])
    let a := J (u [])-K (w [])
    let F := soundFriedrichsDirection n i (u [])-soundFriedrichsDirection m i (w [])
    ‖F-B b‖ ≤ (2*C)*‖a‖ := by
  intro e J K B b a F
  let R := F-B b
  change ‖R‖ ≤ (2*C)*‖a‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let V := soundFriedrichsDirection n i (u [])
  let W := soundFriedrichsDirection m i (w [])
  have hX := soundFriedrichsDirection_ae n i (u [])
  have hY := soundFriedrichsDirection_ae m i (w [])
  rw [spatialMollifierDerivative_eq_of_weakDerivative n hu] at hX
  rw [spatialMollifierDerivative_eq_of_weakDerivative m hw] at hY
  have ha := Lp.coeFn_sub (J (u [])) (K (w []))
  have hb := Lp.coeFn_sub (J (u [e])) (K (w [e]))
  have hCoeff := spatialCoefficientL2_ae (soundMollifiedCoefficient_memLp n u e []) b
  filter_upwards [Lp.coeFn_sub F (B b),Lp.coeFn_sub V W,hX,hY,ha,hb,hCoeff,
    soundMollifiedField_ae n u [],soundMollifiedField_ae m w [e]] with x hR hF hx hy hax hbx hA hU hW
  change R x = F x-B b x at hR
  change F x = V x-W x at hF
  change B b x = _ at hA
  change a x = (J (u [])) x-(K (w [])) x at hax
  change b x = (J (u [e])) x-(K (w [e])) x at hbx
  have heR : R x = soundPrincipal e (a x) ((K (w [e])) x) := by
    rw [hR,hF,hx,hy,hA,hax,hbx]
    change _ - (soundPrincipal e (soundRest+soundMollifiedField n u [] x))
      ((J (u [e])) x-(K (w [e])) x) = _
    rw [← hU]
    simp only [map_sub,sub_apply,map_add,add_apply]
    abel
  rw [heR]
  have hAxis : ‖e‖ = 1 := by simp [e,axis,PiLp.norm_single]
  have hB : ‖K (w [e]) x‖ ≤ C := hW.symm ▸ hC x
  calc
    _ ≤ (2*‖e‖)*‖a x‖*‖K (w [e]) x‖ :=
      ((soundPrincipal e (a x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((soundPrincipal e).le_of_opNorm_le (soundPrincipal_norm_le e) _)
          (norm_nonneg _))
    _ ≤ (2*‖e‖)*‖a x‖*C := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by rw [hAxis]; ring

set_option maxHeartbeats 4100000 in
theorem soundFriedrichsDirection_difference_inner_le (n : ℕ)
    (u w : List Space → L²) (i : Fin 3)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l)))
    (hw : ∀ l e, IsSpatialWeakDerivative e (w l) (w (e :: l)))
    {C D : ℝ} (hD : 0 ≤ D)
    (hC : ∀ x, ‖soundMollifiedField n w [axis i] x‖ ≤ C)
    (hFirst : ∀ (j : Fin 3) (x : Space), ‖soundMollifiedField n u [axis j] x‖ ≤ D) :
    let a := spatialMollifier n (u []-w [])
    ⟪a,soundFriedrichsDirection n i (u [])-soundFriedrichsDirection n i (w [])⟫ ≤
      (3*D+2*C)*‖a‖^2 := by
  intro a
  let e := axis i
  let f (l : List Space) := u l-w l
  let b := spatialMollifier n (f [e])
  let B := soundMollifiedMultiplier n u e []
  let F := soundFriedrichsDirection n i (u [])-soundFriedrichsDirection n i (w [])
  let R := F-B b
  have hf (l : List Space) (d : Space) : IsSpatialWeakDerivative d (f l) (f (d :: l)) :=
    (hu l d).sub (hw l d)
  have hP : ⟪a,B b⟫ ≤ (3*D)*‖a‖^2 :=
    soundMollifiedMultiplier_principal_inner_le n u hu i f hf [] hD hFirst
  have hNorm : ‖R‖ ≤ (2*C)*‖a‖ := by
    simpa only [R,B,F,b,a,f,e,map_sub] using
      soundFriedrichsDirection_sub_remainder_le n n u w i (hu [] e) (hw [] e) hC
  have hE : F = B b+R := by dsimp only [R]; abel
  change ⟪a,F⟫ ≤ _
  rw [hE,inner_add_right]
  have hR : ⟪a,R⟫ ≤ ‖a‖*((2*C)*‖a‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  exact (add_le_add hP hR).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
