import ChaplyginBlowup.SeedTransverseNormalOnSameFlow

/-! At a completed index the longitudinal remainder is uniquely determined
by the completed profiles through that index. The transverse field drops
out of the fast scalar multiplier by perpendicularity. Continuity then
determines the remainder at the two time endpoints as well. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

/-- The physical residual determining the next incoming profile at an
interior point of the slab, in terms of the completed fields. -/
def completedProfileRemainder (n : ℕ) (Z : SpaceTime → SoundState)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (e : SpaceTime × ℝ) : SoundState :=
  profileLinearized Z (V n) e+profileKnownForce n (m e.1) V e+
    (⟪m e.1,(V n e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)

private theorem known_force_congr_positive {n : ℕ} {A B : ℕ → SoundProfile}
    (eq : ∀ i, 1 ≤ i → i < n → A i = B i) (m : Space) (e : SpaceTime × ℝ) :
    profileKnownForce n m A e = profileKnownForce n m B e := by
  unfold profileKnownForce
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    simp only [profileLevelPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hij
    rw [eq i (by omega) (by omega),eq j (by omega) (by omega)]

theorem closed_step_remainder_from_completed {T p : ℝ} {n : ℕ} (hn : 2 ≤ n)
    {Z L : SpaceTime → SoundState} {m : SpaceTime → Space} {before V : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {J J' : Set Space}
    (step : ClosedProfileStepEquations T p n Z L m before κ P J J') :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let O := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    (∀ e ∈ Ω, ⟪m e.1,κ e⟫_ℝ = 0) → (∀ j, 1 ≤ j → j < n → before j = V j) →
    V n = (fun e => before n e+L e.1+(κ e,0)) →
    ∃ F : SoundProfile, ContDiffOn ℝ ∞ F Ω ∧ EqOn F (completedProfileRemainder n Z m V) O ∧
      (∀ e ∈ Ω, P e = -phaseAcousticInverse (Z e.1).snd (m e.1)
        (normalizedPrimitive p (fun θ => F (e.1,θ)) e.2)) := by
  intro S Ω O perp early shape
  obtain ⟨_,_,_,F,_,sF,_,law,_,_,_,_,_,form⟩ := step
  refine ⟨F,sF,?_,form⟩
  intro e he
  have hy : e ∈ Ω := ⟨⟨Ioo_subset_Icc_self he.1.1,he.1.2⟩,he.2⟩
  have fast : ⟪m e.1,(L e.1+before n e).fst⟫_ℝ = ⟪m e.1,(V n e).fst⟫_ℝ := by
    rw [shape]
    simp only [Prod.fst_add,inner_add_right,perp e hy,add_zero]
    exact add_comm _ _
  have force := known_force_congr_positive early (m e.1) e
  have rep := law he
  change F e = profileLinearized Z (fun y => before n y+L y.1+(κ y,0)) e+
    profileKnownForce n (m e.1) before e+
    (⟪m e.1,(L e.1+before n e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0) at rep
  unfold completedProfileRemainder
  rwa [← shape,force,fast,early 1 le_rfl (by omega)] at rep

theorem incoming_eq_of_completed_remainder {T p : ℝ} (hT : 0 < T)
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {A B F G U V : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let O := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ContinuousOn F Ω → ContinuousOn G Ω → EqOn F A O → EqOn G B O → EqOn A B O →
    (∀ e ∈ Ω, U e = -phaseAcousticInverse (Z e.1).snd (m e.1)
      (normalizedPrimitive p (fun θ => F (e.1,θ)) e.2)) →
    (∀ e ∈ Ω, V e = -phaseAcousticInverse (Z e.1).snd (m e.1)
      (normalizedPrimitive p (fun θ => G (e.1,θ)) e.2)) → EqOn F G Ω ∧ EqOn U V Ω := by
  intro S Ω O cf cg left right common u v
  have sub : O ⊆ Ω := prod_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) Subset.rfl
  have cl : Ω ⊆ closure O := by
    simp only [Ω,S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have same := EqOn.of_subset_closure ((left.trans common).trans right.symm) cf cg sub cl
  refine ⟨same,?_⟩
  intro e he
  have angle : (fun θ => F (e.1,θ)) = fun θ => G (e.1,θ) :=
    funext fun θ => same (show (e.1,θ) ∈ Ω from ⟨he.1,mem_univ _⟩)
  rw [u e he,v e he,angle]

end ChaplyginBlowup.Seed
