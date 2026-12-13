import ChaplyginBlowup.PiolaKineticCoefficientTrace
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.WeakSobolevWordInterpolation

/-! The positive-order derivatives of the kinetic multiplier equal
the derivatives of its decaying part. The latter has Sobolev jets and
can be used in the time-continuous kinetic estimate. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem orderedKineticSlice_eq {O : Set SpaceTime} (hO : IsOpen O)
    {H : SpaceTime → Space →L[ℝ] Space} (hH : ContDiffOn ℝ ∞ H O)
    {t : ℝ} (ht : ∀ x, (t,x) ∈ O) (l : List Space) :
    orderedDerivative l (fun x : Space => H (t,x)) =
      fun x => orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) H (t,x) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [orderedDerivative,List.map_cons,ih]
    funext x
    have hD := ((orderedDerivative_contDiffOn hO (l.map fun d => ((0,d) : SpaceTime)) hH).contDiffAt
      (hO.mem_nhds (ht x))).differentiableAt (by simp)
    exact congrArg (fun L : Space →L[ℝ] (Space →L[ℝ] Space) => L e)
      ((hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv)

set_option maxHeartbeats 11500000 in
theorem exists_piolaKinetic_tracePerturbation {T : ℝ} (hT : 0 < T) {O : Set SpaceTime}
    (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (n : ℕ)
    (K : ℝ → List Space → SpatialL2 →L[ℝ] SpatialL2) :
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let a (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => spatialOperatorEntries (H (t,x)-1))
    ContDiffOn ℝ ∞ H O →
    (∀ l, l.length ≤ n → ∀ᵐ t ∂timeMeasure T, ∀ u : SpatialL2,
      ∀ᵐ x ∂(volume : Measure Space), K t l u x =
        orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) H (t,x) (u x)) →
    (∀ t (l : List (Fin 3)), l.length ≤ n → MemLp (a t (l.map axis)) 2 (volume : Measure Space)) →
    ∃ A : Icc (0:ℝ) T → List Space → HilbertSpatialL2 SpatialMatrixEntries,
      (∀ t l, ContDiff ℝ ∞ (a t l)) ∧
      (∀ t l i x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) ∧
      (∀ t l, l.length ≤ n → (A t l : Space → SpatialMatrixEntries) =ᵐ[volume] a t l) ∧
      (∀ t l, l.length < n → ∀ e, IsSpatialWeakDerivative e (A t l) (A t (e::l))) ∧
      (∀ t (i : List (Fin 3)), i.length ≤ n → ‖A t (i.map axis)‖ = lpNorm (a t (i.map axis)) 2 volume) ∧
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t
        ∀ l : List (Fin 3), l ≠ [] → l.length ≤ n → ∀ u : SpatialL2,
          (K s (l.map axis) u : Space → Space) =ᵐ[volume]
            fun x => spatialMatrixAction (a s (l.map axis) x) (u x)) := by
  intro H a hH hK hL
  let b (t : Icc (0:ℝ) T) (x : Space) := H (t,x)
  have hb (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (b t) :=
    contDiffOn_univ.mp (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  let f (t : Icc (0:ℝ) T) (x : Space) := spatialOperatorEntries (b t x-1)
  have hf (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (f t) :=
    spatialOperatorEntries.contDiff.comp ((hb t).sub contDiff_const)
  have ha (t : Icc (0:ℝ) T) (l : List Space) : ContDiff ℝ ∞ (a t l) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hf t).contDiffOn)
  have eA (t : Icc (0:ℝ) T) := exists_smoothSpatialL2Jets (hf t) n (hL t)
  choose A hA hWeak using eA
  refine ⟨A,ha,fun _ _ _ _ => rfl,hA,hWeak,?_,?_⟩
  · intro t i hi
    rw [Lp.norm_def,eLpNorm_congr_ae (hA t _ (by simpa only [List.length_map] using hi)),
      toReal_eLpNorm (hL t i hi).1]
  · have hKa (l : List (Fin 3)) : ∀ᵐ t ∂timeMeasure T, l.length ≤ n → ∀ u : SpatialL2,
        ∀ᵐ x ∂(volume : Measure Space), K t (l.map axis) u x =
          orderedDerivative ((l.map axis).map fun e => ((0,e) : SpaceTime)) H (t,x) (u x) := by
      by_cases hl : l.length ≤ n
      · exact (hK (l.map axis) (by simpa only [List.length_map] using hl)).mono (fun _ h _ => h)
      · exact Eventually.of_forall (fun _ hn => (hl hn).elim)
    filter_upwards [ae_all_iff.mpr hKa,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t hKt ht
    let s := projIcc 0 T hT.le t
    have hs : (s:ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self ht))
    change ∀ l : List (Fin 3), l ≠ [] → l.length ≤ n → ∀ u : SpatialL2,
      (K (s:ℝ) (l.map axis) u : Space → Space) =ᵐ[volume]
        fun x => spatialMatrixAction (a s (l.map axis) x) (u x)
    intro l hne hl u
    have hne' : l.map axis ≠ [] := fun he => hne (List.map_eq_nil_iff.mp he)
    have hSmoothJet := orderedKineticSlice_eq hO hH (fun x => hSlab ⟨s.property,mem_univ x⟩) (l.map axis)
    have hPert : ∀ x, a s (l.map axis) x = spatialOperatorEntries (orderedDerivative (l.map axis) (b s) x) := by
      intro x
      change orderedDerivative (l.map axis) (spatialOperatorEntries ∘ fun y => b s y-1) x = _
      rw [orderedDerivative_map isOpen_univ _ spatialOperatorEntries ((hb s).sub contDiff_const).contDiffOn
        (mem_univ x),Function.comp_apply,orderedDerivative_sub isOpen_univ _ (hb s).contDiffOn
        contDiff_const.contDiffOn (mem_univ x),
        orderedDerivative_const_nonempty (1 : Space →L[ℝ] Space) _ hne']
      simp only [Pi.zero_apply,sub_zero]
    change ∀ᵐ x ∂(volume : Measure Space), K (s:ℝ) (l.map axis) u x = _
    filter_upwards [hKt l hl u] with x hx
    rw [hs,hx,hPert x,spatialMatrixAction_entries_apply,show b s = (fun x => H (s,x)) from rfl,hSmoothJet]
    exact congrArg (fun r : ℝ =>
      orderedDerivative ((l.map axis).map fun e => ((0,e) : SpaceTime)) H (r,x) (u x)) hs.symm

end ChaplyginBlowup.Acoustic
