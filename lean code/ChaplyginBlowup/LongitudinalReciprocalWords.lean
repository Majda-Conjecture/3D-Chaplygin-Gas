import ChaplyginBlowup.ClosedProfileAngularWordCalculus
import ChaplyginBlowup.SoundProfileAcousticProjectionOnLabels
import ChaplyginBlowup.OrderedDerivativeSums

/-! At a moving label the coefficient denominator is nonzero. On the
closed slab the reciprocal word is a sum with strictly fewer derivatives
on that reciprocal. Only the germs at the given point enter the formula. -/
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

theorem ordered_slab_reciprocal_lower_words {T : ℝ} (ht : 0 < T) (D : SpaceTime → ℝ)
    (l : List SpaceTime) (hl : l ≠ []) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ D S → ∀ z ∈ S, D z ≠ 0 →
    orderedDerivativeWithin S l (fun y => (D y)⁻¹) z = -(D z)⁻¹*
      ((commutatorPartitions l).map fun q =>
        orderedDerivativeWithin S q.1 D z * orderedDerivativeWithin S q.2 (fun y => (D y)⁻¹) z).sum := by
  intro S sd z hz nz
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  obtain ⟨f,sf,agree⟩ := exists_profile_smooth_inv (sq_pos_of_ne_zero nz)
  let G := f ∘ D
  let U (w : List SpaceTime) := orderedDerivativeWithin S w (fun y => (D y)⁻¹) z
  have sg : ContDiffOn ℝ ∞ G S := sf.comp_contDiffOn sd
  have near : G =ᶠ[𝓝[S] z] (fun y => (D y)⁻¹) := (sd.continuousOn z hz).eventually (agree (D z) le_rfl)
  have atW (w : List SpaceTime) : orderedDerivativeWithin S w G z = U w :=
    (orderedDerivativeWithin_eventuallyEq near w).self_of_nhdsWithin hz
  have ne : {u : ℝ | u ≠ 0} ∈ 𝓝 (D z) := isOpen_compl_singleton.mem_nhds nz
  have product : (fun y => D y*G y) =ᶠ[𝓝[S] z] fun _ => (1:ℝ) := by
    filter_upwards [near,(sd.continuousOn z hz).eventually ne] with y hy ny
    exact (congrArg (D y*·) hy).trans (mul_inv_cancel₀ ny)
  have constWord (v : SpaceTime) (w : List SpaceTime) (r : ℝ) :
      orderedDerivativeWithin S (v::w) (fun _ => r) = 0 := by
    induction w generalizing v with
    | nil => funext x; simp [orderedDerivativeWithin]
    | cons u w ih =>
      funext x
      change fderivWithin ℝ (orderedDerivativeWithin S (u::w) (fun _ => r)) S x v = 0
      rw [ih u]
      simp
  have zero : orderedDerivativeWithin S l (fun y => D y*G y) z = 0 := by
    have eq := (orderedDerivativeWithin_eventuallyEq product l).self_of_nhdsWithin hz
    cases l with
    | nil => exact (hl rfl).elim
    | cons v w => exact eq.trans (congrFun (constWord v w 1) z)
  let M := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let F (v u : List SpaceTime) := orderedDerivativeWithin S v D z * U u
  have h := orderedDerivativeWithin_slab_clm_apply ht l (M.contDiff.comp_contDiffOn sd) sg hz
  have formula : orderedDerivativeWithin S l (fun y => D y*G y) z =
      ((derivativePartitions l).map fun q => F q.1 q.2).sum := by
    refine h.trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    rw [orderedDerivativeWithin_map hs sd M q.1 hz,atW q.2]
    rfl
  let remainder := ((commutatorPartitions l).map (fun q => F q.1 q.2)).sum
  have eq : D z * U l + remainder = 0 :=
    (sum_derivativePartitions_principalTerm l F).symm.trans (formula.symm.trans zero)
  change U l = -(D z)⁻¹*remainder
  calc
    U l = (D z)⁻¹*(D z*U l) := by rw [← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left eq,mul_neg,neg_mul]

end ChaplyginBlowup.Acoustic
