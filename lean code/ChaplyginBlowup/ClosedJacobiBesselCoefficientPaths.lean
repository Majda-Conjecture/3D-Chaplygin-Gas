import ChaplyginBlowup.ClampedCoefficientTime
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.ConjugatingWeightSpatialJets

/-! The coefficient paths for the actual (G_1) row and its time
derivative. The time derivative uses only the first two joint
derivatives of the velocity and the same Sobolev space representatives. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private def jacobiBesselRowValue (a R : ℝ) (i j : Fin 3) (u : Space) (M : Space →L[ℝ] Space)
    (x : Space) : ℝ :=
  (M-M.adjoint) (axis j) i-⟪u,conjugatingLogGradient a R x⟫_ℝ*axis j i

set_option maxHeartbeats 12000000 in
private theorem exists_boundedJacobiBesselRow_paths {T a R : ℝ} (hR : 0 < R)
    (w : SpaceTime → Space)
    (hw : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => w (t,x)))
    (hB : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => w (t,x)))
    (i j : Fin 3) :
    ∃ A : Icc (0:ℝ) T → Space →ᵇ ℝ,
      Continuous A ∧ ∀ t x, A t x = jacobiBesselRowValue a R i j (w (t,x)) (velocityJacobian w (t,x)) x := by
  let I := Icc (0:ℝ) T
  let g := conjugatingLogGradient a R
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hG : HasContinuousBoundedSpatialDerivativesTo (T := T) 0 (fun _ => g) := by
    apply HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg
    intro l hl
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst l
    refine ⟨|a| * (max 1 R⁻¹)^(0+1 : ℕ) * (2:ℝ)^((0+1 : ℕ)^2),fun x => ?_⟩
    simpa only [List.map_nil] using
      (norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR (n := 0) [] (by decide) x)
  have hV : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : I) x => w (t,x)) :=
    fun l hl => hB l (hl.trans (by decide))
  let A : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let P : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (axis j))).comp
      (ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)-A)
  let Q : ℝ →L[ℝ] ℝ := axis j i • ContinuousLinearMap.id ℝ ℝ
  have hM := hB.fderiv (n := 0) hw
  have hMs (t : I) : ContDiff ℝ ∞ (fun x => velocityJacobian w (t,x)) :=
    (hw t).fderiv_right (by simp)
  have hInner := hV.bilinear (innerSL ℝ (E := Space)) hG hw (fun _ => hg)
  have hIs (t : I) : ContDiff ℝ ∞ (fun x => ⟪w (t,x),g x⟫_ℝ) := (hw t).inner ℝ hg
  have hL := hM.map P hMs
  have hR' := hInner.map Q hIs
  obtain ⟨F,hF,hFRep⟩ := (hL.sub hR'
    (fun t => P.contDiff.comp (hMs t)) (fun t => Q.contDiff.comp (hIs t))) [] (by decide)
  refine ⟨F,hF,fun t x => (hFRep t x).trans ?_⟩
  unfold jacobiBesselRowValue
  change P (velocityJacobian w (t,x))-Q ⟪w (t,x),g x⟫_ℝ = _
  simp only [P,Q,A,comp_apply,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul]
  rw [mul_comm (axis j i)] <;> rfl

set_option maxHeartbeats 15000000 in
theorem exists_jacobiBesselRows_closedPaths_of_timeDerivative {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (v : SpaceTime → Space) (hv : ContDiffOn ℝ 2 v O) :
    let I := Icc (0:ℝ) T
    let dt := directional (1,0) v
    let v' := v ∘ clampTime hT.le
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => dt (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => v (t,x)) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => dt (t,x)) →
    let A (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) :=
      jacobiBesselValueCoefficient a R v' i j z • ContinuousLinearMap.id ℝ ℂ
    ∃ (C D : Fin 3 → (Bool × Fin 3) → I → Space →ᵇ (ℂ →L[ℝ] ℂ))
      (B : Fin 3 → (Bool × Fin 3) → SpaceTime → ℂ →L[ℝ] ℂ),
      (∀ i j, Continuous (C i j)) ∧ (∀ i j, Continuous (D i j)) ∧
      (∀ i j t x, C i j t x = A i j (t,x)) ∧ (∀ i j t x, D i j t x = B i j (t,x)) ∧
      (∀ i j (t : I) x, HasDerivWithinAt (fun s => A i j (s,x)) (B i j (t,x)) I (t:ℝ)) := by
  intro I dt v' hvS hdS hV hD A
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)
  let A₀ (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) := jacobiBesselValueCoefficient a R v i j z
  let B₀ (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) : ℝ :=
    if j.1 then jacobiBesselRowValue a R i j.2 (dt z) (velocityJacobian dt z) z.2 else 0
  have hAeq (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) (x : Space) :
      A i j (t,x) = L (A₀ i j (t,x)) := by
    change jacobiBesselValueCoefficient a R v' i j (t,x) • ContinuousLinearMap.id ℝ ℂ = _
    rw [jacobiBesselValueCoefficient_clampTime hT.le a R v i j,Function.comp_apply,
      clampTime_eq_of_mem hT.le (z := (t,x)) ht] <;> rfl
  have hRate (i : Fin 3) (j : Bool × Fin 3) (t : I) (x : Space) :
      HasDerivAt (fun s => A₀ i j (s,x)) (B₀ i j (t,x)) (t:ℝ) := by
    rcases j with ⟨flag,k⟩
    cases flag
    · exact hasDerivAt_const (t:ℝ) (conjugatingLogGradient a R x i)
    let P : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (axis k))
    let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    let Q : Space →L[ℝ] ℝ := (axis k i) • (innerSL ℝ (E := Space)).flip (conjugatingLogGradient a R x)
    have hIn := hSlab (show ((t:ℝ),x) ∈ I ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩)
    have hP := velocityJacobian_timeDerivative_of_contDiffTwo hO hv hIn
    have hRight := (adj.hasFDerivAt.comp_hasDerivAt (t:ℝ) hP)
    have hDiff := hP.sub hRight
    have hLeft := (P.hasFDerivAt.comp_hasDerivAt (t:ℝ) hDiff)
    have hdv := hasDerivAt_timeSlice (z := ((t:ℝ),x))
      ((hv.contDiffAt (hO.mem_nhds hIn)).differentiableAt (by norm_num))
    have hQ := Q.hasFDerivAt.comp_hasDerivAt (t:ℝ) hdv
    have hValue : HasDerivAt (fun s =>
        P (velocityJacobian v (s,x)-adj (velocityJacobian v (s,x)))-Q (v (s,x)))
        (P (velocityJacobian dt (t,x)-adj (velocityJacobian dt (t,x)))-Q (dt (t,x))) (t:ℝ) :=
      hLeft.sub hQ
    have hFunction : (fun s => A₀ i (true,k) (s,x)) = fun s =>
        P (velocityJacobian v (s,x)-adj (velocityJacobian v (s,x)))-Q (v (s,x)) := by
      funext s
      change jacobiBesselRowValue a R i k (v (s,x)) (velocityJacobian v (s,x)) x = _
      simp only [jacobiBesselRowValue,P,Q,adj,comp_apply,ContinuousLinearMap.apply_apply,
        PiLp.proj_apply,smul_apply,smul_eq_mul,flip_apply,innerSL_apply_apply]
      rw [mul_comm (axis k i)] <;> rfl
    rw [hFunction]
    apply hValue.congr_deriv
    change _ = jacobiBesselRowValue a R i k (dt (t,x)) (velocityJacobian dt (t,x)) x
    simp only [jacobiBesselRowValue,P,Q,adj,comp_apply,ContinuousLinearMap.apply_apply,
      PiLp.proj_apply,smul_apply,smul_eq_mul,flip_apply,innerSL_apply_apply]
    rw [mul_comm (axis k i)] <;> rfl
  have hPath (i : Fin 3) (j : Bool × Fin 3) (d : Bool) :
      ∃ E : I → Space →ᵇ (ℂ →L[ℝ] ℂ),
        Continuous E ∧ ∀ t x, E t x = L ((if d then B₀ else A₀) i j (t,x)) := by
    rcases j with ⟨j,k⟩
    cases j
    · cases d
      · let g (x : Space) := conjugatingLogGradient a R x i
        have hc : Continuous g := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
          (conjugatingLogGradient_contDiff a hR).continuous
        let C := |a| * (max 1 R⁻¹)^(0+1 : ℕ) * (2:ℝ)^((0+1 : ℕ)^2)
        have hBound (x : Space) : ‖g x‖ ≤ C :=
          ((PiLp.norm_apply_le (conjugatingLogGradient a R x) i)).trans
            (norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR (n := 0) [] (by decide) x)
        let B := BoundedContinuousFunction.ofNormedAddCommGroup g hc C hBound
        exact ⟨fun _ => L.compLeftContinuousBounded Space B,continuous_const,fun _ _ => rfl⟩
      · exact ⟨fun _ => 0,continuous_const,fun _ _ => (L.map_zero).symm⟩
    · cases d
      · obtain ⟨E,hE,hRep⟩ := exists_boundedJacobiBesselRow_paths hR v hvS hV i k
        refine ⟨fun t => L.compLeftContinuousBounded Space (E t),
          (L.compLeftContinuousBounded Space).continuous.comp hE,fun t x => ?_⟩
        rw [ContinuousLinearMap.compLeftContinuousBounded_apply,hRep] <;> rfl
      · obtain ⟨E,hE,hRep⟩ := exists_boundedJacobiBesselRow_paths hR dt hdS hD i k
        refine ⟨fun t => L.compLeftContinuousBounded Space (E t),
          (L.compLeftContinuousBounded Space).continuous.comp hE,fun t x => ?_⟩
        rw [ContinuousLinearMap.compLeftContinuousBounded_apply,hRep] <;> rfl
  choose C hC hCRep using fun i j => hPath i j false
  choose D hDcont hDRep using fun i j => hPath i j true
  refine ⟨C,D,fun i j z => L (B₀ i j z),hC,hDcont,?_,fun i j t x => hDRep i j t x,?_⟩
  · intro i j t x
    exact (hCRep i j t x).trans (hAeq i j t t.property x).symm
  · intro i j t x
    have h := (L.hasFDerivAt.comp_hasDerivAt (t:ℝ) (hRate i j t x)).hasDerivWithinAt (s := I)
    apply h.congr
    · intro s hs
      exact hAeq i j s hs x
    · exact hAeq i j t t.property x

end ChaplyginBlowup.Acoustic
