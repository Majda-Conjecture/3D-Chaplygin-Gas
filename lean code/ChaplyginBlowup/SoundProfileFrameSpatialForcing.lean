import ChaplyginBlowup.SoundProfileClosedTransverseSpatialSource
import ChaplyginBlowup.GramInverseFrameBound

/-! The Gram coordinate of the true transverse forcing uses the
unprojected spatial formula. The frame adjoint annihilates the normal
part, so the source retains its spatial formula in the same trace. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem gramCoordinate_phaseTransverse_eq (Q : E →L[ℝ] Space) (m u : Space)
    (hOrth : ∀ a, ⟪m,Q a⟫ = 0) :
    let P := (Ring.inverse (gramOperator Q)).comp Q.adjoint
    P (phaseTransverse m u) = P u := by
  intro P
  have hAdj : Q.adjoint m = 0 := by
    have hInner := (Q.adjoint_inner_left (Q.adjoint m) m).trans (hOrth (Q.adjoint m))
    have hNorm : ‖Q.adjoint m‖^2 = 0 := (real_inner_self_eq_norm_sq _).symm.trans hInner
    by_contra hne
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne) hNorm
  change (Ring.inverse (gramOperator Q)) (Q.adjoint (phaseTransverse m u)) = _
  rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply,map_sub,map_smul,hAdj,smul_zero,sub_zero]
  rfl

theorem closedProfile_gramRate_eq_spatialInput {T p : ℝ} (hT : 0 < T) {O : Set Space}
    (X v m : SpaceTime → Space) (c : SpaceTime → ℝ) (ell sigma : SpaceTime × ℝ → ℝ) (G R : SoundProfile)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (W : Space × ℝ → Trace T E) :
    let I := Icc (0:ℝ) T
    let D := I ×ˢ (O ×ˢ (univ : Set ℝ))
    let pull (w : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((w.1,X (w.1,w.2.1)),w.2.2)
    let F (w : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v m c ell sigma G (pull w)
    EqOn (fun w => -phaseTransverse (m (pull w).1) (R (pull w)).fst)
      (fun w => -phaseTransverse (m (pull w).1) (F w)) D →
    (∀ y ∈ O, ∀ t : I, range (Q y t) = {a : Space | ⟪m (t,X (t,y)),a⟫ = 0}) →
    (∀ y ∈ O, ∀ (t : I) θ,
      let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
      let z : SpaceTime := (t,X (t,y))
      HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
        ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (phaseTransverse (m z) (R (z,θ)).fst)) I (t:ℝ)) →
    ∀ y ∈ O, ∀ (t : I) θ,
      let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
      HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
        ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (F (t,(y,θ)))) I (t:ℝ) := by
  intro I D pull F hEq hRange hRate y hy t θ P
  let z : SpaceTime := (t,X (t,y))
  have hOrth (a : E) : ⟪m z,Q y t a⟫ = 0 := by
    have h : Q y t a ∈ range (Q y t) := ⟨a,rfl⟩
    rw [hRange y hy t] at h
    exact h
  have h := hEq (show ((t:ℝ),(y,θ)) ∈ D from ⟨t.property,hy,mem_univ _⟩)
  change -phaseTransverse (m z) (R (z,θ)).fst = -phaseTransverse (m z) (F (t,(y,θ))) at h
  have hForce : P (phaseTransverse (m z) (R (z,θ)).fst) = P (F (t,(y,θ))) :=
    (congrArg P (neg_injective h)).trans (gramCoordinate_phaseTransverse_eq _ _ _ hOrth)
  rw [← hForce]
  exact hRate y hy t θ

end ChaplyginBlowup.Acoustic
