import ChaplyginBlowup.SoundProfileMean

/-! Outside the oscillatory support the exact periodic remainder is
angle-independent, so the mean equation forces it to vanish there. -/

noncomputable section

open Set Finset Filter ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

open Angle

private theorem profileJets_eq_of_locally_angleIndependent {O : Set SpaceTime} (hO : IsOpen O)
    {z : SpaceTime} (hz : z ∈ O) (θ : ℝ) {V : SoundProfile} {M : SpaceTime → SoundState}
    (hM : DifferentiableAt ℝ M z) (hEq : EqOn V (M ∘ Prod.fst) (O ×ˢ (univ : Set ℝ))) :
    profileSlowJet V (z,θ) = fderiv ℝ M z ∧ profileAngleDerivative V (z,θ) = 0 := by
  have he : V =ᶠ[𝓝 (z,θ)] M ∘ Prod.fst :=
    Filter.mem_of_superset ((hO.prod isOpen_univ).mem_nhds ⟨hz,mem_univ θ⟩) hEq
  have hD : fderiv ℝ V (z,θ) = (fderiv ℝ M z).comp (fst ℝ SpaceTime ℝ) :=
    he.fderiv_eq.trans ((hM.hasFDerivAt.comp (z,θ) (fst ℝ SpaceTime ℝ).hasFDerivAt).fderiv)
  constructor
  · unfold profileSlowJet
    rw [hD]
    apply ContinuousLinearMap.ext
    intro x
    rfl
  · unfold profileAngleDerivative
    rw [hD]
    change fderiv ℝ M z 0 = 0
    exact map_zero _

set_option maxHeartbeats 2750000 in
theorem profileRemainder_zero_on_angleIndependent_exterior {O : Set SpaceTime} (hO : IsOpen O)
    {z : SpaceTime} (hz : z ∈ O) {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n)
    (Z : SpaceTime → SoundState) (m : Space) (V : ℕ → SoundProfile) (M : SpaceTime → SoundState)
    (S : ℕ → SpaceTime → SoundState) (hM : DifferentiableAt ℝ M z)
    (hS : ∀ j ∈ Finset.Icc 1 n, DifferentiableAt ℝ (S j) z)
    (hV : ∀ j ∈ Finset.Icc 1 n, EqOn (V j) (S j ∘ Prod.fst) (O ×ˢ (univ : Set ℝ))) :
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n m V w+
      (inner ℝ m (W w).fst • (profileAngleDerivative (V 1) w).fst,0)
    averageOf p (fun θ => F (z,θ)) = 0 → ∀ θ, F (z,θ) = 0 := by
  intro W F hAverage
  have hFirst : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  have hLast : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hValue (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (θ : ℝ) : V j (z,θ) = S j z :=
    hV j hj ⟨hz,mem_univ θ⟩
  have hJets (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (θ : ℝ) :
      profileSlowJet (V j) (z,θ) = fderiv ℝ (S j) z ∧ profileAngleDerivative (V j) (z,θ) = 0 :=
    profileJets_eq_of_locally_angleIndependent hO hz θ (hS j hj) (hV j hj)
  have hKnown (θ : ℝ) : profileKnownForce n m V (z,θ) = profileKnownForce n m V (z,0) := by
    unfold profileKnownForce
    congr 1
    · apply sum_congr rfl
      rintro ⟨i,j⟩ hij
      simp only [profileLevelPairs,mem_filter,mem_product,Finset.mem_Icc] at hij
      have hi : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hij.1.1.1,by omega⟩
      have hj : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hij.1.2.1,by omega⟩
      simp only [hValue i hi,(hJets j hj θ).1,(hJets j hj 0).1]
    · apply sum_congr rfl
      rintro ⟨i,j⟩ hij
      simp only [profileLevelPairs,mem_filter,mem_product,Finset.mem_Icc] at hij
      have hi : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have hj : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      simp only [hValue i hi,(hJets j hj θ).2,(hJets j hj 0).2]
  let A (y : SpaceTime) := M y+S n y
  have hA : DifferentiableAt ℝ A z := hM.add (hS n hLast)
  have hWEq : EqOn W (A ∘ Prod.fst) (O ×ˢ (univ : Set ℝ)) := fun w hw =>
    congrArg (M w.1+·) (hV n hLast hw)
  have hEq (θ : ℝ) : F (z,θ) = F (z,0) := by
    have hWθ : W (z,θ) = A z := hWEq ⟨hz,mem_univ θ⟩
    have hW₀ : W (z,0) = A z := hWEq ⟨hz,mem_univ _⟩
    have hLθ := (profileJets_eq_of_locally_angleIndependent hO hz θ hA hWEq).1
    have hL₀ := (profileJets_eq_of_locally_angleIndependent hO hz 0 hA hWEq).1
    simp only [F,profileLinearized,hWθ,hW₀,hLθ,hL₀,hKnown θ,(hJets 1 hFirst θ).2,(hJets 1 hFirst 0).2]
  rw [show (fun θ => F (z,θ)) = (fun _ => F (z,0)) from funext hEq] at hAverage
  unfold averageOf at hAverage
  rw [intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at hAverage
  exact fun θ => (hEq θ).trans hAverage

end ChaplyginBlowup.Acoustic
