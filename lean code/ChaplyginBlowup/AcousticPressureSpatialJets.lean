import ChaplyginBlowup.AcousticPotentialSpatialJets
import ChaplyginBlowup.AcousticSlabRepresentatives
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! A finite derivative family of the actual mass-projected gradient
determines the weak derivatives of its original pressure potential. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 13700000 in
theorem exists_pressurePotential_spatialJets {T : ℝ} (n : ℕ)
    (U : Variables ℝ) (hU : U.Sobolev (timeMeasure T))
    (hUq : MemLp U.q 2 ((timeMeasure T).prod (volume : Measure Space)))
    (D : List Space → TimeL2 T SpatialL2) (hD : HasTimeL2SpatialWeakDerivativesTo n D)
    (hBase : ∀ᵐ t ∂timeMeasure T, (D [] t : Space → Space) =ᵐ[volume] fun x => U.q (t,x)) :
    ∃ V : List Space → Variables ℝ, V [] = U ∧
      (∀ l, l.length ≤ n → (V l).Sobolev (timeMeasure T)) ∧
      (∀ l, MemLp (V l).q 2 ((timeMeasure T).prod (volume : Measure Space))) ∧
      (∀ l, ∀ᵐ t ∂timeMeasure T, (D l t : Space → Space) =ᵐ[volume] fun x => (V l).q (t,x)) ∧
      ∀ l e, l.length < n →
        IsSlabWeakSpatialDerivative (Ioo 0 T) e (V l).potential (V (e::l)).potential := by
  classical
  let τ := timeMeasure T
  let W := gradientSpace (volume : Measure Space)
  let g (l : List Space) (t : ℝ) : W := W.orthogonalProjectionOnto (D l t)
  have hGrad (l : List Space) (hl : l.length ≤ n) : ∀ᵐ t ∂τ, D l t ∈ W := by
    induction l with
    | nil =>
      filter_upwards [hU.slices,hBase] with t ht hb
      obtain ⟨a,ha,_⟩ := ht
      have he : D [] t = a.val := Lp.ext (hb.trans ha)
      exact he.symm ▸ a.property
    | cons e l ih =>
      have hl' : l.length < n := hl
      filter_upwards [ih hl'.le,hD l e hl',ae_all_iff.mpr (fun i : Fin 3 => hD l (axis i) hl')]
        with t ht he hQ
      obtain ⟨a,ha,_⟩ := potentialOf_directionalGradient_eq ht hQ he
      exact ha ▸ a.property
  have hg (l : List Space) : AEStronglyMeasurable (g l) τ :=
    W.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (D l))
  choose Φ hΦm hΦ using fun l => exists_joint_potentialOf τ (hg l)
  let slices := productL2Slices (E := Space) (μ := τ) (ν := (volume : Measure Space))
  let Q (l : List Space) := slices.symm (D l)
  have hQ (l : List Space) : ∀ᵐ t ∂τ, (D l t : Space → Space) =ᵐ[volume] fun x => Q l (t,x) := by
    have h := productL2Slices_ae (Q l)
    change ∀ᵐ t ∂τ, ((slices (Q l)) t : Space → Space) =ᵐ[volume] fun x => Q l (t,x) at h
    rw [show slices (Q l) = D l from slices.apply_symm_apply _] at h
    exact h
  let V (l : List Space) : Variables ℝ := if l = [] then U else
    ⟨0,fun z => Q l z,Φ l⟩
  have hVq (l : List Space) : MemLp (V l).q 2 (τ.prod (volume : Measure Space)) := by
    by_cases hl : l = []
    · simpa only [V,if_pos hl] using hUq
    · simpa only [V,if_neg hl] using Lp.memLp (Q l)
  have hVRep (l : List Space) :
      ∀ᵐ t ∂τ, (D l t : Space → Space) =ᵐ[volume] fun x => (V l).q (t,x) := by
    by_cases hl : l = []
    · subst l
      exact hBase
    · simpa only [V,if_neg hl] using hQ l
  have hSob (l : List Space) (hl : l.length ≤ n) : (V l).Sobolev τ := by
    by_cases h : l = []
    · simpa only [V,if_pos h] using hU
    refine ⟨?_,(hVq l).1,?_,?_⟩
    · simpa only [V,if_neg h] using
        (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : SpaceTime → ℝ)
          (τ.prod (volume : Measure Space)))
    · simpa only [V,if_neg h] using (hΦm l).aestronglyMeasurable
    · filter_upwards [hGrad l hl,hVRep l,hΦ l] with t ht hq hp
      have he : (g l t).val = D l t := W.starProjection_eq_self_iff.2 ht
      refine ⟨g l t,?_,by simpa only [V,if_neg h] using hp⟩
      exact hq.symm.mono fun x hx => hx.trans (congrArg (fun z : SpatialL2 => z x) he.symm)
  refine ⟨V,if_pos rfl,hSob,hVq,hVRep,?_⟩
  intro l e hl
  refine (hSob l hl.le).potential_derivative_of_gradient_slices
    (hSob (e::l) hl) (hVq l) (hVq (e::l)) (D l) (D (e::l))
    (fun t i => D (axis i::l) t) (hVRep l) (hVRep (e::l)) ?_
  filter_upwards [hD l e hl,ae_all_iff.mpr (fun i : Fin 3 => hD l (axis i) hl)] with t ha hi
  exact ⟨ha,hi⟩

end ChaplyginBlowup.Acoustic
