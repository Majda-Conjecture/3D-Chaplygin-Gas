import ChaplyginBlowup.AcousticWeightedCoefficientTransport
import ChaplyginBlowup.AcousticVelocityCoefficientNorms
import ChaplyginBlowup.AcousticFeedbackPerturbation
import ChaplyginBlowup.SmoothBilinearSobolev
import ChaplyginBlowup.SpatialOperatorEntries

/-! In the material derivative of the skew coefficient, the Hessian of
enthalpy cancels. The quadratic term is estimated with just one high
norm of the velocity. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 19000000 in
theorem exists_materialVelocitySkew_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Set ℝ} (hI : IsOpen I) (t : ℝ), t ∈ I →
    ∀ {v : SpaceTime → Space} {h : SpaceTime → ℝ},
      ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ ∞ h (I ×ˢ (univ : Set Space)) →
    ∀ (b m : ℕ), 4 ≤ b → b ≤ m →
    ∀ {V₀ V₁ M : ℝ}, 0 < V₀ →
    let f (x : Space) := v (t,x)
    let e (z : SpaceTime) := materialDerivative v v z+spatialGradient h z
    let Q (x : Space) := velocityJacobian e (t,x)
    (∀ k ≤ m+1, MemLp (iteratedFDeriv ℝ k f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ k f) 2 volume ≤ V₁) →
    (∀ k ≤ b+1, lpNorm (iteratedFDeriv ℝ k f) 2 volume ≤ V₀) →
    ∀ (l : List (Fin 3)), l.length ≤ m →
    (MemLp (orderedDerivative (l.map axis) Q) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (l.map axis) Q) 2 volume ≤ M) →
    let D := orderedDerivative (l.map axis)
      (fun x => spatialOperatorEntries (materialDerivative v (velocitySkew v) (t,x)))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ C*(M+(2:ℝ)^l.length*V₁*V₀) := by
  obtain ⟨D,hD,hTame⟩ := exists_tame_smoothBilinear_wordLp_bound
    (K := SpatialMatrixEntries) (L := SpatialMatrixEntries) (E := SpatialMatrixEntries)
  let Op := Space →L[ℝ] Space
  let adj : Op ≃ₗᵢ[ℝ] Op := ContinuousLinearMap.adjoint
  let S : Op →L[ℝ] SpatialMatrixEntries :=
    spatialOperatorEntries.comp (ContinuousLinearMap.id ℝ Op-adj.toContinuousLinearEquiv.toContinuousLinearMap)
  let P := ((compL ℝ SpatialMatrixEntries Op SpatialMatrixEntries) S).comp
    ((compL ℝ Space Space Space).bilinearComp spatialMatrixAction spatialMatrixAction)
  let A := ‖spatialOperatorEntries‖+1
  let C := 1+‖S‖+D*‖P‖*A^2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro I hI t ht v h hv hh b m hb hbm V₀ V₁ M hV₀ f e Q hHigh hLow l hl hQₙ W
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hVs : ContDiff ℝ ∞ f := contDiffOn_univ.mp (hv.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  let J (x : Space) := velocityJacobian v (t,x)
  have hJ : ContDiff ℝ ∞ J := hVs.fderiv_right (by simp)
  have hEs : ContDiff ℝ ∞ (fun x : Space => e (t,x)) := by
    have hE : ContDiffOn ℝ ∞ e O :=
      (materialDerivative_contDiffOn hO hv hv).add (spatialGradient_contDiffOn hO hh)
    exact contDiffOn_univ.mp (hE.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have hQ : ContDiff ℝ ∞ Q := hEs.fderiv_right (by simp)
  have hV₁ : 0 ≤ V₁ := lpNorm_nonneg.trans (hHigh 0 (Nat.zero_le _)).2
  let F := spatialOperatorEntries ∘ J
  have hF : ContDiff ℝ ∞ F := spatialOperatorEntries.contDiff.comp hJ
  have hFn (k : List (Fin 3)) (hk : k.length ≤ m) :
      MemLp (orderedDerivative (k.map axis) F) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (k.map axis) F) 2 volume ≤
        A*lpNorm (iteratedFDeriv ℝ (k.length+1) f) 2 volume := by
    have hMem := (hHigh (k.length+1) (Nat.succ_le_succ hk)).1
    have hJ' := lpNorm_velocityJacobian_coordinate_le hVs k hMem
    have h := orderedDerivative_linearLp spatialOperatorEntries hJ (k.map axis) hJ'.1
    refine ⟨h.1,h.2.trans (mul_le_mul ?_ hJ'.2 lpNorm_nonneg (by positivity))⟩
    exact le_add_of_nonneg_right zero_le_one
  have hP₀ : 0 < A*V₀ := by positivity
  have hProduct := hTame F F hF hF P hb hbm hP₀ hP₀
    (fun k hk => by
      have hFk := hFn k hk
      have hBound := hFk.2.trans
        (mul_le_mul_of_nonneg_left (hHigh (k.length+1) (Nat.succ_le_succ hk)).2 (by positivity))
      exact ⟨hFk.1,hFk.1,hBound,hBound⟩)
    (fun k hk => by
      have hBound := (hFn k (hk.trans hbm)).2.trans
        (mul_le_mul_of_nonneg_left (hLow (k.length+1) (Nat.succ_le_succ hk)) (by positivity))
      exact ⟨hBound,hBound⟩) l hl
  have hLin := orderedDerivative_linearLp S hQ (l.map axis) hQₙ.1
  have hPEq (x : Space) : P (F x) (F x) = S (J x*J x) := by
    have hA : spatialMatrixAction (F x) = J x := by
      exact ContinuousLinearMap.ext (spatialMatrixAction_entries_apply (J x))
    simp only [P,comp_apply,compL_apply,bilinearComp_apply,hA] <;> rfl
  have hPoint (x : Space) : spatialOperatorEntries (materialDerivative v (velocitySkew v) (t,x)) =
      S (Q x)-P (F x) (F x) := by
    rw [hPEq]
    have h := materialDerivative_velocitySkew_of_residual hO hv hh
      (show (t,x) ∈ O from ⟨ht,mem_univ x⟩)
    change materialDerivative v (velocitySkew v) (t,x) =
      -(J x*(J x-adj (J x)))-(J x-adj (J x))*adj (J x)+Q x-adj (Q x) at h
    have hAdj : adj (J x*J x) = adj (J x)*adj (J x) := adjoint_comp _ _
    rw [h]
    change spatialOperatorEntries
      (-(J x*(J x-adj (J x)))-(J x-adj (J x))*adj (J x)+Q x-adj (Q x)) =
      spatialOperatorEntries (Q x-adj (Q x))-spatialOperatorEntries (J x*J x-adj (J x*J x))
    rw [← map_sub,hAdj,mul_sub,sub_mul]
    congr 1
    abel
  let L := l.map axis
  have hF₂ : ContDiff ℝ ∞ (fun x => P (F x) (F x)) := (P.contDiff.comp hF).clm_apply hF
  have he : W = orderedDerivative L (S ∘ Q) -
      orderedDerivative L (fun x => P (F x) (F x)) := by
    funext x
    change orderedDerivative L (fun y => spatialOperatorEntries
      (materialDerivative v (velocitySkew v) (t,y))) x = _
    rw [show (fun y => spatialOperatorEntries (materialDerivative v (velocitySkew v) (t,y))) =
      (S ∘ Q)-(fun y => P (F y) (F y)) from funext hPoint]
    exact orderedDerivative_sub isOpen_univ L (S.contDiff.comp hQ).contDiffOn hF₂.contDiffOn (mem_univ x)
  rw [he]
  have hM : 0 ≤ M := lpNorm_nonneg.trans hQₙ.2
  have hA₁ : 0 ≤ D*‖P‖*A^2 := by positivity
  refine ⟨hLin.1.sub hProduct.1,(lpNorm_sub_le hLin.1 (by norm_num)).trans ?_⟩
  calc
    _ ≤ ‖S‖*M+(2:ℝ)^l.length*(D*‖P‖*max ((A*V₁)*(A*V₀)) ((A*V₀)*(A*V₁))) :=
      add_le_add (hLin.2.trans (mul_le_mul_of_nonneg_left hQₙ.2 (norm_nonneg _))) hProduct.2
    _ = ‖S‖*M+(D*‖P‖*A^2)*((2:ℝ)^l.length*V₁*V₀) := by
      rw [mul_comm (A*V₀) (A*V₁),max_self]
      ring
    _ ≤ C*(M+(2:ℝ)^l.length*V₁*V₀) := by
      rw [mul_add]
      have h1 : ‖S‖ ≤ C := by dsimp only [C]; linarith only [hA₁]
      have h2 : D*‖P‖*A^2 ≤ C := by dsimp only [C]; linarith only [norm_nonneg S]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 hM)
        (mul_le_mul_of_nonneg_right h2 (by positivity))

end ChaplyginBlowup.Acoustic
