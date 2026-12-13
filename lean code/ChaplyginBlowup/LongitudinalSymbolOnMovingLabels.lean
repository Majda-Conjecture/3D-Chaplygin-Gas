import ChaplyginBlowup.SoundProfileAcousticProjectionOnLabels
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Use the true inverse symbol near the moving label support. A smooth
continuation across the complement lets the ordinary closed-slab product
formula apply. No derivative of the auxiliary cutoff is charged on the
support of the profile. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

theorem exists_smooth_longitudinal_inverse_on_labels {T : ℝ} (ht : 0 < T) {K : Set Space}
    (hk : IsCompact K) (X Y m : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    ContinuousOn X S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ m S →
    (∀ t ∈ I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ m (t,X (t,y)) ≠ 0) →
    ∃ B : SpaceTime → Space, ContDiffOn ℝ ∞ B S ∧
      ∀ z ∈ S, Y z ∈ K → B =ᶠ[𝓝[S] z] b := by
  intro I S b cx sc sm inverse nz
  by_cases existsK : K.Nonempty
  · let D (z : SpaceTime) := c z*‖m z‖^2
    let path (z : SpaceTime) : SpaceTime := (z.1,X z)
    let Q := I ×ˢ K
    have sd : ContDiffOn ℝ ∞ D S := sc.mul ((contDiff_norm_sq ℝ).comp_contDiffOn sm)
    have qs : Q ⊆ S := prod_mono Subset.rfl (subset_univ K)
    have cp : ContinuousOn path Q := continuous_fst.continuousOn.prodMk (cx.mono qs)
    have maps : MapsTo path Q S := fun _ h => ⟨h.1,mem_univ _⟩
    have cont : ContinuousOn (fun v => (D (path v))^2) Q := (sd.continuousOn.comp cp maps).pow 2
    have compact : IsCompact Q := isCompact_Icc.prod hk
    have ne : Q.Nonempty := (nonempty_Icc.mpr ht.le).prod existsK
    obtain ⟨w,hw,minimal⟩ := compact.exists_isMinOn ne cont
    obtain ⟨cn,mn⟩ := nz w.1 hw.1 w.2 hw.2
    have d₀ : D (path w) ≠ 0 := mul_ne_zero cn (pow_ne_zero _ (norm_ne_zero_iff.mpr mn))
    obtain ⟨f,sf,agree⟩ := exists_profile_smooth_inv (sq_pos_of_ne_zero d₀)
    refine ⟨fun z => f (D z) • m z,(sf.comp_contDiffOn sd).smul sm,?_⟩
    intro z hz inside
    obtain ⟨t,x⟩ := z
    have loc : (t,Y (t,x)) ∈ Q := ⟨hz.1,inside⟩
    have lower := minimal loc
    change (D (path w))^2 ≤ (D (t,X (t,Y (t,x))))^2 at lower
    rw [inverse t hz.1 x] at lower
    have near := (sd.continuousOn (t,x) hz).eventually (agree (D (t,x)) lower)
    exact near.mono (fun u h => congrArg (· • m u) h)
  · exact ⟨fun _ => 0,contDiffOn_const,fun z _ h => (existsK ⟨Y z,h⟩).elim⟩

end ChaplyginBlowup.Acoustic
