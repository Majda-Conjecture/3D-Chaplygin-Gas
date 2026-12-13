import ChaplyginBlowup.SoundCauchyMollifiedExistence
import ChaplyginBlowup.OrderedSpatialCoefficient
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! Differentiating the actual regularised Cauchy flux gives the
principal part and the ordered Leibniz commutators. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private theorem orderedDerivative_mollifierField (n : ℕ) (l j : List Space) (u : H) :
    orderedDerivative l (spatialMollifierJetField n j u) = spatialMollifierJetField n (l++j) u := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [orderedDerivative,ih]
    funext x
    exact spatialMollifierJetField_fderiv n (l++j) e u x

theorem soundMollifiedCoefficientField_orderedDerivative (n : ℕ) (i : Fin 3) (u : H)
    {l : List Space} (hl : l ≠ []) (x : Space) :
    orderedDerivative l (soundMollifiedCoefficientField n i u) x =
      soundPrincipal (axis i) (spatialMollifierJetField n l u x) := by
  let Z (x : Space) := soundRest+spatialMollifierJetField n [] u x
  let P := soundPrincipal (axis i)
  have hZ : ContDiff ℝ ∞ Z := contDiff_const.add (spatialMollifierJetField_smooth n [] u)
  have he : orderedDerivative l Z x = spatialMollifierJetField n l u x := by
    calc
      _ = orderedDerivative l (fun _ : Space => soundRest) x+
          orderedDerivative l (spatialMollifierJetField n [] u) x :=
        orderedDerivative_add isOpen_univ l contDiff_const.contDiffOn
          (spatialMollifierJetField_smooth n [] u).contDiffOn (mem_univ x)
      _ = _ := by rw [orderedDerivative_const_nonempty _ _ hl,Pi.zero_apply,zero_add,
        orderedDerivative_mollifierField,List.append_nil]
  change orderedDerivative l (P ∘ Z) x = _
  exact (orderedDerivative_map isOpen_univ l P hZ.contDiffOn (mem_univ x)).trans (congrArg P he)

private def soundMollifiedCoefficientJet_bound (n : ℕ) (i : Fin 3) (u : H) (l : List Space) : ℝ :=
  ‖soundPrincipal (axis i)‖ *
    ((if l = [] then ‖soundRest‖ else 0)+
      lpNorm (spatialMollifierJetKernel n l) 2 (volume : Measure Space)*‖u‖)

private theorem soundMollifiedCoefficientJet_norm_le (n : ℕ) (i : Fin 3) (u : H)
    (l : List Space) (x : Space) :
    ‖orderedDerivative l (soundMollifiedCoefficientField n i u) x‖ ≤
      soundMollifiedCoefficientJet_bound n i u l := by
  cases l with
  | nil =>
    simp only [orderedDerivative,soundMollifiedCoefficientJet_bound,if_true]
    exact soundMollifiedCoefficientField_norm_le n i u x
  | cons e l =>
    rw [soundMollifiedCoefficientField_orderedDerivative n i u (List.cons_ne_nil _ _)]
    simp only [soundMollifiedCoefficientJet_bound,List.cons_ne_nil,if_false,zero_add]
    exact ((soundPrincipal (axis i)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (spatialMollifierJetField_norm_le n (e::l) u x) (norm_nonneg _))

def soundMollifiedCoefficientJet (n : ℕ) (i : Fin 3) (u : H) (l : List Space) : H →L[ℝ] H :=
  spatialOrderedMultiplier (soundMollifiedCoefficientField_contDiff n i u)
    (soundMollifiedCoefficientJet_bound n i u) (soundMollifiedCoefficientJet_norm_le n i u) l

theorem soundMollifiedCoefficientJet_ae (n : ℕ) (i : Fin 3) (u v : H) (l : List Space) :
    ∀ᵐ x ∂(volume : Measure Space), soundMollifiedCoefficientJet n i u l v x =
      (orderedDerivative l (soundMollifiedCoefficientField n i u) x) (v x) :=
  spatialCoefficientL2_ae _ v

theorem soundMollifiedCoefficientJet_nil (n : ℕ) (i : Fin 3) (u : H) :
    soundMollifiedCoefficientJet n i u [] = soundMollifiedCoefficient n i u := rfl

def soundMollifiedFluxJet (n : ℕ) (u : H) (l : List Space) : H :=
  ∑ i : Fin 3, spatialWeakOrderedProduct (soundMollifiedCoefficientJet n i u)
    (fun j => spatialMollifierJet n (j++[axis i]) u) l

theorem soundMollifiedFluxJet_nil (n : ℕ) (u : H) :
    soundMollifiedFluxJet n u [] = soundMollifiedFlux n u := by
  simp only [soundMollifiedFluxJet,spatialWeakOrderedProduct_nil,List.nil_append,
    soundMollifiedCoefficientJet_nil,soundMollifiedFlux]

theorem soundMollifiedFluxJet_weakDerivative (n : ℕ) (u : H) (l : List Space) (e : Space) :
    IsSpatialWeakDerivative e (soundMollifiedFluxJet n u l) (soundMollifiedFluxJet n u (e::l)) := by
  let B (i : Fin 3) := soundMollifiedCoefficientJet n i u
  let J (i : Fin 3) (j : List Space) := spatialMollifierJet n (j++[axis i]) u
  have h (i : Fin 3) : IsSpatialWeakDerivative e (spatialWeakOrderedProduct (B i) (J i) l)
      (spatialWeakOrderedProduct (B i) (J i) (e::l)) := by
    apply spatialWeakOrderedProduct_hasDerivative
    intro j k _
    have hJ : IsSpatialWeakDerivative e (J i k) (J i (e::k)) := by
      simpa only [J,List.cons_append] using spatialMollifierJet_weakDerivative n (k++[axis i]) e u
    exact hJ.spatialOrderedMultiplier (soundMollifiedCoefficientField_contDiff n i u)
      (soundMollifiedCoefficientJet_bound n i u) (soundMollifiedCoefficientJet_norm_le n i u) j
  intro φ
  simp only [soundMollifiedFluxJet,sum_inner,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h i φ

theorem soundMollifiedFlux_jet (n : ℕ) (u : H) (l : List Space) :
    spatialMollifierJet n l (soundMollifiedFlux n u) =
      spatialMollifier n (soundMollifiedFluxJet n u l) := by
  rw [← soundMollifiedFluxJet_nil]
  exact spatialMollifierJet_eq_of_weakDerivatives n (soundMollifiedFluxJet n u)
    (soundMollifiedFluxJet_weakDerivative n u) l

theorem soundMollifiedCauchy_orderedDerivative {n : ℕ} {Y : List Space → ℝ → H}
    {l : List Space} {t : ℝ} {I : Set ℝ}
    (hY : HasDerivWithinAt (Y l)
      (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) I t) :
    HasDerivWithinAt (Y l) (spatialMollifier n (soundMollifiedFluxJet n (Y [] t) l)) I t := by
  rwa [soundMollifiedFlux_jet] at hY

theorem spatialMollifierJetField_append_singleton (n : ℕ) (l : List Space) (e : Space)
    (u : H) (x : Space) :
    spatialMollifierJetField n (l++[e]) u x = spatialMollifierJetField n (e::l) u x := by
  let F := spatialMollifierJetField n [] u
  have he : spatialMollifierJetField n [e] u = directional e F :=
    funext fun x => (spatialMollifierJetField_fderiv n [] e u x).symm
  rw [← orderedDerivative_mollifierField n l [e],he,
    orderedDerivative_directional isOpen_univ l e (spatialMollifierJetField_smooth n [] u).contDiffOn
      (mem_univ x)]
  rw [orderedDerivative_mollifierField,List.append_nil]
  exact spatialMollifierJetField_fderiv n l e u x

private theorem spatialMollifierJet_append_singleton (n : ℕ) (l : List Space) (e : Space)
    (u : H) : spatialMollifierJet n (l++[e]) u = spatialMollifierJet n (e::l) u := by
  apply Lp.ext
  filter_upwards [spatialMollifierJetField_ae n (l++[e]) u,spatialMollifierJetField_ae n (e::l) u]
    with x h₁ h₂
  exact (h₁.trans (spatialMollifierJetField_append_singleton n l e u x)).trans h₂.symm

def soundMollifiedCommutator (n : ℕ) (u : H) (l : List Space) : H :=
  ∑ i : Fin 3, spatialWeakCommutator (soundMollifiedCoefficientJet n i u)
    (fun j => spatialMollifierJet n (j++[axis i]) u) l

theorem soundMollifiedFluxJet_eq_principal_add (n : ℕ) (u : List Space → H)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) (l : List Space) :
    soundMollifiedFluxJet n (u []) l =
      (∑ i : Fin 3, soundMollifiedCoefficient n i (u []) (spatialMollifierJet n [axis i] (u l)))+
        soundMollifiedCommutator n (u []) l := by
  have h (i : Fin 3) :
      spatialMollifierJet n (l++[axis i]) (u []) = spatialMollifierJet n [axis i] (u l) :=
    (spatialMollifierJet_append_singleton n l (axis i) (u [])).trans
      ((spatialMollifierJet_eq_of_weakDerivatives n u hu (axis i::l)).trans
        ((spatialMollifierJet_cons_eq n [] (axis i) (hu l (axis i))).symm))
  simp only [soundMollifiedFluxJet,spatialWeakOrderedProduct_eq,soundMollifiedCoefficientJet_nil,
    h,Finset.sum_add_distrib,soundMollifiedCommutator]

end ChaplyginBlowup.Acoustic
