import ChaplyginBlowup.ProfileTimeProductWeight
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.ProfileSpatialDifferentialWeight

/-! One physical time grade, computed in labels. Time differentiation
uses the next pure time jet or the actual transport coefficient times
one extra spatial jet. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 22500000 in
theorem exists_profile_transport_timeStep_le_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
      {ν : Measure X} {p : ℝ≥0∞} (_hp : 1 ≤ p) {T : ℝ} (_hT : 0 < T)
      {O : Set (Space × ℝ)} (hO : IsOpen O) (label : X → Space × ℝ)
      (hLabel : Continuous label) (hIn : ∀ x, label x ∈ O)
      (u next : ℝ × (Space × ℝ) → E) (A : ℝ × (Space × ℝ) → (Space × ℝ))
      (n : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a R θ : ℝ} (C H : ℕ → ℝ),
      0 ≤ a → 1 ≤ R → 0 < θ → θ ≤ 1 → (∀ j ≤ n, 0 ≤ C j) → (∀ j ≤ n+1, 0 ≤ H j) →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ O
      let P (z : ℝ × (Space × ℝ)) := (ContinuousLinearMap.apply ℝ E) (A z)
      let D (z : ℝ × (Space × ℝ)) := fderiv ℝ (fun x => u (z.1,x)) z.2
      ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ A S →
      EqOn next (fun z => derivWithin (fun s => u (s,z.2)) I z.1 - P z (D z)) S →
      let a' := a+θ*(1+a)
      let R' := 8*R
      let K := 4*R*Real.exp (Cshift*(1+a)*2^16*(θ⁻¹)^15)
      let bJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun r => P (r,x)) I t
      let uJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun r => u (r,x)) I t
      let vJ (x : Space × ℝ) := iteratedDerivWithin n (fun r => next (r,x)) I t
      let J (f : Space × ℝ → E) (m : ℕ) (x : X) :=
        q • orderedWordJet transverseLabelAngleAxis f (label x) m
      (∀ j ≤ n, ∀ m x, ‖orderedWordJet transverseLabelAngleAxis (bJ j) (label x) m‖ ≤ C j*weight m a' R') →
      (∀ j ≤ n+1, ∀ m, MemLp (J (uJ j) m) p ν ∧ lpNorm (J (uJ j) m) p ν ≤ H j*weight m a R) →
      ∀ m, MemLp (J vJ m) p ν ∧ lpNorm (J vJ m) p ν ≤
        (H (n+1)+∑ j ∈ range (n+1), (n.choose j:ℝ)*(3*C j*(K*H (n-j))))*weight m a' R' := by
  obtain ⟨Cshift,hCshift,hGrad⟩ := exists_profile_spatialDifferential_le_shifted_weight (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro X _ _ _ _ ν p hp T hT O hO label hLabel hIn u next A n t q a R θ C H ha hR hθ hθ₁ hC hH
    I S P D hu hA hRel a' R' K bJ uJ vJ J hB hU m
  let ev : (Space × ℝ) →L[ℝ] (((Space × ℝ) →L[ℝ] E) →L[ℝ] E) := ContinuousLinearMap.apply ℝ E
  have hev := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Space × ℝ)
    (F := ((Space × ℝ) →L[ℝ] E) →L[ℝ] E) ev
  have hP : ContDiffOn ℝ ∞ P S := hev.comp_contDiffOn hA
  have hD : ContDiffOn ℝ ∞ D S := (profile_timeJet_spatialSliceDerivative hT hO hu 0).1
  let dJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun r => D (r,x)) I t
  let gJ (x : Space × ℝ) := iteratedDerivWithin n (fun r => P (r,x) (D (r,x))) I t
  have hSlice : MapsTo (fun x : Space × ℝ => ((t:ℝ),x)) O S := fun _ hx => ⟨t.property,hx⟩
  have hUs (j : ℕ) : ContDiffOn ℝ ∞ (uJ j) O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hu j).comp (contDiff_const.prodMk contDiff_id).contDiffOn hSlice
  have hG : ContDiffOn ℝ ∞ gJ O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO (hP.clm_apply hD) n).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hSlice
  have hA' : 0 ≤ a' := by dsimp only [a']; positivity
  have hR' : 0 ≤ R' := by dsimp only [R']; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hDNorm (j : ℕ) (hj : j ≤ n) (m : ℕ) :
      let jet (x : X) := q • orderedWordJet transverseLabelAngleAxis (dJ j) (label x) m
      MemLp jet p ν ∧ lpNorm jet p ν ≤ (K*H j)*weight m a' R' := by
    have hEq : EqOn (dJ j) (fderiv ℝ (uJ j)) O := fun x hx =>
      (profile_timeJet_spatialSliceDerivative hT hO hu j).2 (x := (t,x)) ⟨t.property,hx⟩
    have hEqJ : (fun x : X => q • orderedWordJet transverseLabelAngleAxis (dJ j) (label x) m) =
        fun x : X => q • orderedWordJet transverseLabelAngleAxis (fderiv ℝ (uJ j)) (label x) m := by
      funext x
      congr 1
      apply PiLp.ext
      intro w
      exact orderedDerivative_congr hO (List.ofFn (transverseLabelAngleAxis ∘ w)) hEq (hIn x)
    rw [hEqJ]
    obtain ⟨hMem,hL⟩ := hGrad hO (hUs j) label hLabel hIn q (ν := ν) (p := p)
      ha hR (hH j (hj.trans (Nat.le_succ n))) hθ hθ₁ (fun k => hU j (hj.trans (Nat.le_succ n)) (k+1)) m
    exact ⟨hMem,hL.trans_eq (by dsimp only [a',R',K]; ring)⟩
  have hGNorm := profile_timeProduct_le_weight hp hT hO label hLabel hIn transverseLabelAngleAxis P D n t q
    C (fun j => K*H j) hA' hR' hC (fun j hj => mul_nonneg hK (hH j (hj.trans (Nat.le_succ n))))
    hP hD hB hDNorm m
  have hEq : EqOn vJ (fun x => uJ (n+1) x-gJ x) O := by
    intro x hx
    have hTime : MapsTo (fun r : ℝ => (r,x)) I S := fun _ hr => ⟨hr,hx⟩
    have hUt : ContDiffOn ℝ ∞ (fun r => u (r,x)) I :=
      hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn hTime
    have hPdt : ContDiffOn ℝ ∞ (fun r => P (r,x) (D (r,x))) I :=
      (hP.clm_apply hD).comp (contDiff_id.prodMk contDiff_const).contDiffOn hTime
    have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
    have hUr := hUt.derivWithin hI (m := ∞) (by simp)
    have hE : EqOn (fun r => next (r,x))
        ((derivWithin (fun r => u (r,x)) I) - fun r => P (r,x) (D (r,x))) I :=
      fun r hr => hRel (x := (r,x)) ⟨hr,hx⟩
    change iteratedDerivWithin n (fun r => next (r,x)) I t = uJ (n+1) x-gJ x
    rw [iteratedDerivWithin_congr hE t.property,
      iteratedDerivWithin_sub t.property hI (contDiffOn_infty.mp hUr n t t.property)
        (contDiffOn_infty.mp hPdt n t t.property)]
    simp only [uJ,gJ,iteratedDerivWithin_succ']
    rfl
  have hJ : J vJ m = J (uJ (n+1)) m - J gJ m := by
    funext x
    have he : orderedWordJet transverseLabelAngleAxis vJ (label x) m =
        orderedWordJet transverseLabelAngleAxis (uJ (n+1)) (label x) m -
          orderedWordJet transverseLabelAngleAxis gJ (label x) m := by
      apply PiLp.ext
      intro w
      let ds := List.ofFn (transverseLabelAngleAxis ∘ w)
      change orderedDerivative ds vJ (label x) = orderedDerivative ds (uJ (n+1)) (label x) -
        orderedDerivative ds gJ (label x)
      exact (orderedDerivative_congr hO ds hEq (hIn x)).trans
        (orderedDerivative_sub hO ds (hUs (n+1)) hG (hIn x))
    simp only [J,he,Pi.sub_apply,smul_sub]
  rw [hJ]
  have hWeight : weight m a R ≤ weight m a' R' := by
    unfold weight
    have hA : a ≤ a' := le_add_of_nonneg_right (by positivity)
    have hRr : R ≤ R' := by dsimp only [R']; linarith
    gcongr
  have hUn := hU (n+1) le_rfl m
  refine ⟨hUn.1.sub hGNorm.1,(lpNorm_sub_le hUn.1 hp).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hUn.2.trans (mul_le_mul_of_nonneg_left hWeight (hH (n+1) le_rfl))) hGNorm.2

end ChaplyginBlowup.Ray
