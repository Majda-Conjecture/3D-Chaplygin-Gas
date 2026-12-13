import ChaplyginBlowup.PiolaFullTrajectory
import ChaplyginBlowup.PiolaCoerciveForm

/-! Coercivity passes from the actual double-endpoint displacement form
to the fixed projected equation by the same Piola change of variable. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 2900000 in
theorem piolaMassFlow_norm_lower {T C : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (U : SlabEndomorphism T)
    (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a,
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (q : TimeL2 T SpatialL2) :
    ‖q‖ ≤ C * ‖U q‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hU q,ae_restrict_mem measurableSet_Ioc] with t hUt ht
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hUt] with a ha
  let N := Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)
  have hN := massScaledFlowJacobian_inverse_apply (hw t ht' a) (hInv t ht' a) (q t a)
  change N (massScaledFlowJacobian X ρ (t,a) (q t a)) = q t a at hN
  calc
    ‖q t a‖ = ‖N (massScaledFlowJacobian X ρ (t,a) (q t a))‖ := congrArg norm hN.symm
    _ ≤ C*‖massScaledFlowJacobian X ρ (t,a) (q t a)‖ :=
      N.le_of_opNorm_le (hCbd t ht' a) _
    _ = C*‖U q t a‖ := congrArg (fun y : Space => C*‖y‖) ha.symm

set_option maxHeartbeats 19000000 in
theorem piolaJacobiOperator_coercive_of_labelForm {T a k κ C : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hC : 0 < C)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (U M J J' Γ K B : SlabEndomorphism T)
    (hU : ∀ p : TimeL2 T SpatialL2, (U p : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (f.forward t (p t)))
    (hM : ∀ p : TimeL2 T SpatialL2, (M p : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (p t))
    (hJ : ∀ p : TimeL2 T SpatialL2, (J p : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => f.gradient t (p t))
    (hJ' : ∀ p : TimeL2 T SpatialL2, (J' p : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => f.gradientTimeDerivative t (p t))
    (hΓ : ∀ p : TimeL2 T SpatialL2, (Γ p : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.halfResidual t (p t))
    (hCurv : ∀ p, K p = Γ (J p)+Γ (J p)-(J' p+J (J p)))
    (hComm : ∀ p, J (Γ p) = Γ (J p))
    (hSym : ∀ p q, ⟪p,Γ q⟫ = ⟪Γ p,q⟫)
    (hLow : ∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖)
    (hK : ∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2)
    (hP : ∀ z : Graph T SpatialL2, z ∈ H10 T → ‖M z.fst‖ ≤ a*‖M z.snd‖)
    (hMargin : κ ≤ 1-k*a^2-‖B‖*a-‖B.comp J‖*a^2) :
    ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      (κ/(C^2*(1+a*‖J‖)^2))*‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫ := by
  intro y hy
  let η : Graph T SpatialL2 := WithLp.toLp 2 (timeForwardIntegral hT.le y,y)
  have hη : η ∈ H10 T := ((H10_timeSubspace_iff_primitive hT PiolaSolenoidal η).mpr ⟨hy,rfl⟩).1
  let D (t : ℝ) := f.gradient t * f.forward t
  have hD : ContinuousOn D (Icc 0 T) := f.gradient_continuous.mul f.forward_continuous
  obtain ⟨F,hF⟩ := exists_timeOperator_action f.forward f.forward_continuous
  obtain ⟨F',hF'⟩ := exists_timeOperator_action D hD
  let z := timeOperatorProductGraph F F' η
  have hz : z ∈ H10 T := timeOperatorProductGraph_mem_H10 hT f.forward D f.forward_continuous
    hD f.forward_derivative F F' hF hF' hη
  let x := M z.fst
  let d := M z.snd
  have hx : x = U η.fst := by
    apply Lp.ext
    filter_upwards [hM z.fst,hU η.fst,hF η.fst] with t hm hu hf
    change M z.fst t = m.normalise t (F η.fst t) at hm
    rw [hm,hf,hu]
  have hd : d = U y+J x := by
    apply Lp.ext
    filter_upwards [hM z.snd,hU y,hJ x,hF y,hF' η.fst,hU η.fst,
      Lp.coeFn_add (F' η.fst) (F y),Lp.coeFn_add (U y) (J x),
      ae_restrict_mem measurableSet_Ioc] with t hm hu hj hf hf' hux hsd hsu ht
    change M z.snd t = m.normalise t ((F' η.fst+F y) t) at hm
    change (F' η.fst+F y) t = F' η.fst t+F y t at hsd
    change (U y+J x) t = U y t+J x t at hsu
    change M z.snd t = (U y+J x) t
    rw [hm,hsd,hsu,hf',hf,hu,hj,hx,hux,map_add]
    change m.normalise t (f.gradient t (f.forward t (η.fst t)))+
      m.normalise t (f.forward t (y t)) = _
    rw [m.normalise_commutes f (Ioc_subset_Icc_self ht),add_comm]
  let Z := WithLp.toLp 2 (x,d-Γ x)
  have hZ : Z ∈ H10 (E := SpatialL2) T := massNormalisedGraph_mem_H10 hT m M Γ hM hΓ hz
  let w : H10 (E := SpatialL2) T := ⟨Z,hZ⟩
  let H := timeOperatorProductGraph J J' Z
  have hH : H ∈ H1 (E := SpatialL2) T :=
    timeOperatorProductGraph_mem_H1 hT f.gradient f.gradientTimeDerivative f.gradient_continuous
      f.gradientTimeDerivative_continuous f.gradient_derivative J J' hJ hJ' (H10_le_H1 T hZ)
  have hParts := H1_inner_time_parts hT (⟨H,hH⟩ : H1 (E := SpatialL2) T) (H10InH1 T w)
  obtain ⟨h0,h1⟩ := H10_trace_endpoints hT w
  simp only [h0,h1,inner_zero_right,sub_zero] at hParts
  change ⟪J' x+J (d-Γ x),x⟫+⟪J x,d-Γ x⟫ = 0 at hParts
  have hV : d-J x = U y := by rw [hd,add_sub_cancel_right]
  have hDiag := piolaJacobiOperator_quadratic_eq_displacementForm hT U J J' K Γ B
    hCurv hComm hSym y x d hx.symm hV.symm hParts
  let V := H10 (E := SpatialL2) T
  have hMain := jacobiForm_coercive_derivative V M K B (B.comp J) ha hk hK
    (fun z => hP z z.property) hMargin (⟨z,hz⟩ : V)
  rw [jacobiForm_apply] at hMain
  change κ*‖d‖^2 ≤ ⟪d,d⟫-⟪K x,x⟫+⟪B d,x⟫-⟪B (J x),x⟫ at hMain
  exact piolaJacobiOperator_coercive_of_displacement ha (norm_nonneg J) hC hκ hT U J B
    le_rfl y x d (hP z hz) hV.symm (hLow y) (hMain.trans_eq hDiag.symm)

end ChaplyginBlowup.Acoustic
