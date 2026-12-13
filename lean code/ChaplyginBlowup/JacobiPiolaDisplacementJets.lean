import ChaplyginBlowup.JacobiLabelDisplacementIdentity
import ChaplyginBlowup.JacobiDriftSource
import ChaplyginBlowup.SlabSpatialPiolaProjection
import ChaplyginBlowup.SlabSpatialTimeIntegral
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.TimeSpatialWeakGraph
import ChaplyginBlowup.ContinuousSpatialProductTrace
import ChaplyginBlowup.JacobiLabelVelocityTrace
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! The exact time primitive of the fixed-label derivative gives the
displacement of the original Jacobi solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz

/-- Continuous Sobolev traces also supply the spatial derivatives in the
time-integrated fields used by the kinematic identity. -/
theorem hasTimeL2SpatialWeakDerivativesTo_of_traceJets {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    HasTimeL2SpatialWeakDerivativesTo n (fun l => traceToLp hT (U l)) := by
  intro l e hl
  filter_upwards [traceToLp_ae hT (U l),traceToLp_ae hT (U (e::l))] with t h₀ h₁
  change IsSpatialWeakDerivative e (traceToLp hT (U l) t) (traceToLp hT (U (e::l)) t)
  rw [h₀,h₁]
  exact hU (projIcc 0 T hT t) l e hl

theorem piolaPhysicalField_pullback_eq {T : ℝ}
    {X f : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    {U : SlabEndomorphism T} (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (p : TimeL2 T SpatialL2)
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      U p t a = pullNormalised X ρ f (t,a)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      ((lagrangianMass X ρ (t,a))⁻¹ • velocityJacobian X (t,a)) (p t a) = f (flowLift X (t,a)) := by
  filter_upwards [hU p,h,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hf htI
  filter_upwards [ht,hf] with a hA hB
  let W := lagrangianMass X ρ (t,a)
  let s := Real.sqrt W
  let V := velocityJacobian X (t,a) (p t a)
  have hW : 0 < W := hw t (Ioc_subset_Icc_self htI) a
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hEq : s⁻¹ • V = s • f (flowLift X (t,a)) := by
    simpa only [massScaledFlowJacobian,pullNormalised,smul_apply,W,s,V] using hA.symm.trans hB
  have hBoth := congrArg (fun y : Space => s⁻¹ • y) hEq
  change s⁻¹ • (s⁻¹ • V) = s⁻¹ • (s • f (flowLift X (t,a))) at hBoth
  have hSq : s*s = W := by
    simpa only [s,pow_two] using Real.sq_sqrt hW.le
  have hInv : s⁻¹*s⁻¹ = W⁻¹ := by rw [← mul_inv,hSq]
  rw [smul_smul,smul_smul,hInv,inv_mul_cancel₀ hs.ne',one_smul] at hBoth
  exact hBoth

set_option maxHeartbeats 5200000 in
theorem OrdinaryJacobiSolution.piolaVelocity_pullback_eq {T : ℝ}
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (S : OrdinaryJacobiSolution X v ρ b G)
    (hPres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hWp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ G : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L G t a = pullNormalised X ρ G (t,a))
    {U J : SlabEndomorphism T} (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hV : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ))
    (q : TimeL2 T SpatialL2)
    (hq : U q = S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      ((lagrangianMass X ρ (t,a))⁻¹ • velocityJacobian X (t,a)) (q t a) =
        S.velocity (flowLift X (t,a)) := by
  let μ := slabMassMeasure T ρ
  let V := operatorFieldOnL2 μ (hV.toLp (velocityJacobian v))
  let W := S.kinematics
  have hVel : S.velocity = W.Dξ - V W.ξ := by
    apply Lp.ext
    filter_upwards [W.velocity_ae,Lp.coeFn_sub W.Dξ (V W.ξ),
      operatorFieldOnL2_ae μ (hV.toLp (velocityJacobian v)) W.ξ,hV.coeFn_toLp]
      with y h₁ h₂ h₃ h₄
    change (W.Dξ-V W.ξ) y = W.Dξ y-(V W.ξ) y at h₂
    change (V W.ξ) y = (hV.toLp (velocityJacobian v)) y (W.ξ y) at h₃
    change S.velocity y = (W.Dξ-V W.ξ) y
    rw [h₂,h₃,h₄]
    exact h₁
  have hLVel : L S.velocity = S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) := by
    rw [hVel,map_sub,normalisedSlab_coefficient_apply hPres hWm hWp L hL hV hJ,
      normalisedJacobi_eq_of_pullback L hL W.ξ_pullback,normalisedJacobi_eq_of_pullback L hL W.Dξ_pullback]
  exact piolaPhysicalField_pullback_eq hw hU q (by rw [hq,← hLVel]; exact hL S.velocity)

set_option maxHeartbeats 9200000 in
theorem OrdinaryJacobiSolution.exists_piolaDisplacement_labelJets {T C : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ b b₀ : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (S : OrdinaryJacobiSolution X v ρ b₀ G)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (U J : SlabEndomorphism T)
    (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hUL : ∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖)
    {G₀ G₁ : SpaceTime → Space} (hEq : solvesJacobiLabel X v ρ b G₀ G₁ S.displacement)
    (n : ℕ) (p : List Space → spaceFirstL2 T) (hp : HasSpatialWeakDerivativesTo n p)
    (hP : ∀ l : List Space, l.length ≤ n → p l ∈ slabSpatialPiolaSubspace hT)
    (hUq : U ((slabSpatialSlices T).symm (p [])) =
      S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst)) :
    ∃ (Z : List Space → spaceFirstL2 T) (V : List Space → Trace T SpatialL2),
      HasSpatialWeakDerivativesTo n Z ∧
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        let s := projIcc 0 T hT.le t
        ((lagrangianMass X ρ (s,a))⁻¹ • velocityJacobian X (s,a))
          (traceToLp hT.le (V []) t a) =
            S.kinematics.ξ (flowLift X (t,a))) ∧
      (∀ l, slabSpatialSlices T (traceToLp hT.le (V l)) = Z l ∧
        ‖V l‖ ≤ Real.sqrt T*‖p l‖) ∧
      ∀ l : List Space, l.length ≤ n → ‖Z l‖ ≤ (T/Real.pi)*‖p l‖ := by
  let e := slabSpatialSlices T
  let I := timeForwardIntegral (E := Space) hT.le
  let J₀ := I.compLpL 2 (volume : Measure Space)
  let Z (l : List Space) := J₀ (p l)
  let V (l : List Space) := primitiveTrace hT.le (e.symm (p l))
  have hE (l : List Space) : Z l = e (timeForwardIntegral hT.le (e.symm (p l))) := by
    rw [slabSpatialSlices_timeForwardIntegral hT.le]
    exact congrArg J₀ (e.apply_symm_apply _).symm
  have hZ : HasSpatialWeakDerivativesTo n Z := fun l d hl => (hp l d hl).compLpL I
  have hV (l : List Space) : e (traceToLp hT.le (V l)) = Z l :=
    (hE l).symm
  have hSpatial (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun l => V l t) := by
    intro l d hl
    apply traceToLp_isSpatialWeakDerivative hT (V l) (V (d::l)) _ t
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    rw [hV l,hV (d::l)]
    exact hZ l d hl
  have hVNorm (l : List Space) : ‖V l‖ ≤ Real.sqrt T*‖p l‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖primitiveTrace hT.le (e.symm (p l)) t‖ ≤ _
    rw [primitiveTrace_apply]
    refine (norm_intervalIntegral_le le_rfl t.property.1 t.property.2 (e.symm (p l))).trans ?_
    rw [e.symm.norm_map,sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t.property.2) (norm_nonneg _)
  have hQ := piolaLabelPrimitive_eq_of_originalSolution hT f m U S.massScaling J hU
    S.massScaling_rep hJ hUL S.displacement hEq (e.symm (p [])) hUq
  have hSource : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      U (e.symm (Z [])) t a = pullNormalised X ρ S.kinematics.ξ (t,a) := by
    rw [hE [],e.symm_apply_apply,hQ]
    exact S.kinematics.ξ_pullback
  refine ⟨Z,V,hZ,hSpatial,?_,fun l => ⟨hV l,hVNorm l⟩,?_⟩
  · have hVP : traceToLp hT.le (V []) = e.symm (Z []) :=
      e.injective ((hV []).trans (e.apply_symm_apply _).symm)
    have hRep := piolaPhysicalField_pullback_eq hw hU (e.symm (Z [])) hSource
    filter_upwards [hRep,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht hi
    have hs : (projIcc 0 T hT.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self hi))
    simpa only [hVP,hs] using ht
  · intro l hl
    let w := e.symm (p l)
    let P := (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
    have hw' : w ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal :=
      (mem_slabSpatialPiolaSubspace hT (p l)).mp (hP l hl)
    have hFix : P w = w := Submodule.starProjection_eq_self_iff.mpr hw'
    have hNorm := timeForwardIntegral_meanZeroSubspace_norm_le hT PiolaSolenoidal
    rw [hE,e.norm_map]
    change ‖timeForwardIntegral hT.le w‖ ≤ _
    calc
      _ = ‖((timeForwardIntegral hT.le).comp P) w‖ := by rw [comp_apply,hFix]
      _ ≤ (T/Real.pi)*‖w‖ := ContinuousLinearMap.le_of_opNorm_le _ hNorm _
      _ = _ := by rw [e.symm.norm_map]

set_option maxHeartbeats 7500000 in
theorem exists_piolaPhysicalField_labelTraceJets {T : ℝ} (hT : 0 < T)
    (n : ℕ) {X u : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (V : List Space → Trace T SpatialL2)
    (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) :
    let A (t : Icc (0:ℝ) T) (x : Space) :=
      (lagrangianMass X ρ (t,x))⁻¹ • velocityJacobian X (t,x)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      A (projIcc 0 T hT.le t) x (traceToLp hT.le (V []) t x) = u (flowLift X (t,x))) →
    ∀ (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
      (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hA t) b (hb t) l)) →
    ∃ W : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (W []) t x = u (flowLift X (t,x))) ∧
      ∀ (l : List Space), l.length ≤ n → ∀ t,
        let K := spatialOrderedMultiplier (hA t) b (hb t)
        W l t = K [] (V l t)+spatialWeakCommutator K (fun j => V j t) l := by
  intro A hBase hA b hb hTmul
  obtain ⟨W,hW,hW₀,hWord⟩ := exists_trace_spatialJets_of_continuousMultiplier n A hA b hb hTmul V hV
  refine ⟨W,hW,?_,hWord⟩
  filter_upwards [hBase,traceToLp_ae hT.le (V [])] with t h₀ hv
  let s := projIcc 0 T hT.le t
  change traceToLp hT.le (V []) t = V [] s at hv
  filter_upwards [hW₀ s,h₀] with x hx hy
  change W [] s x = u (flowLift X (t,x))
  rw [hx,← hv]
  exact hy

set_option maxHeartbeats 11500000 in
/-- The velocity and displacement use the same Piola multiplier and the
same inverse change of coordinates. Here the input is either the fixed
label derivative or its time primitive, with its actual continuous trace. -/
theorem exists_eulerianTraceJets_of_piolaPhysicalField {T : ℝ} (hT : 0 < T)
    (n : ℕ) (X : ℝ → Space ≃ₜ Space) {u : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hXC : ContinuousOn (fun z : SpaceTime => X z.1 z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hYC : ContinuousOn (fun z : SpaceTime => (X z.1).symm z.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    (hX : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (X t : Space → Space))
    (hY : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space))
    (hQ : ∀ t ∈ Icc 0 T, Measure.QuasiMeasurePreserving ((X t).symm : Space → Space) volume volume)
    {d : ℝ} (hd : 0 < d)
    (hLo : ∀ t ∈ Icc 0 T, ∀ x, d ≤ (fderiv ℝ ((X t).symm : Space → Space) x).det)
    (hDet : ∀ t ∈ Icc 0 T, ∀ x, 0 < (fderiv ℝ (X t : Space → Space) x).det)
    (b : Space → Fin 3 → List Space → ℝ) (L : Space → Fin 3 → List Space → ℝ≥0) :
    let F (z : SpaceTime) := X z.1 z.2
    let Y (t : ℝ) := (X t).symm
    let K (e : Space) (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      ((fderiv ℝ (Y t : Space → Space) x) e i) • ContinuousLinearMap.id ℝ Space
    (∀ e i t l x, ‖orderedDerivative l (K e i t) x‖ ≤ b e i l) →
    (∀ e i l (t s : Icc (0:ℝ) T) x,
      ‖orderedDerivative l (K e i t) x-orderedDerivative l (K e i s) x‖ ≤ L e i l*dist t s) →
    ∀ (Z : List Space → Trace T SpatialL2),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t)) →
    let A (t : Icc (0:ℝ) T) (a : Space) :=
      (lagrangianMass F ρ (t,a))⁻¹ • velocityJacobian F (t,a)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      A (projIcc 0 T hT.le t) a (traceToLp hT.le (Z []) t a) = u (flowLift F (t,a))) →
    ∀ (hA : ∀ t, ContDiff ℝ ∞ (A t)) (c : List Space → ℝ)
      (hc : ∀ t l a, ‖orderedDerivative l (A t) a‖ ≤ c l),
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hA t) c (hc t) l)) →
    ∃ U W : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceToLp hT.le (U []) t x = u (t,x)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = W [] t (Y t x)) ∧
      ∀ (l : List Space), l.length ≤ n → ∀ t,
        let M := spatialOrderedMultiplier (hA t) c (hc t)
        W l t = M [] (Z l t)+spatialWeakCommutator M (fun j => Z j t) l := by
  intro F Y K hB hL Z hZ A hRep hA c hc hCont
  obtain ⟨W,hW,hW₀,hWJet⟩ :=
    exists_piolaPhysicalField_labelTraceJets hT n Z hZ hRep hA c hc hCont
  obtain ⟨U,hU,hU₀,_,hPull⟩ :=
    exists_jacobiEulerianVelocity_traceJets_of_labelTrace hT Y hYC hXC hY hX hQ
      hd hLo hDet b L hB hL n W u hW hW₀
  refine ⟨U,W,hU,hW,?_,hPull,hWJet⟩
  filter_upwards [hU₀,traceToLp_ae hT.le (U [])] with t ht hu
  change traceToLp hT.le (U []) t = traceExtension hT.le (U []) t at hu
  rw [hu]
  exact ht

end ChaplyginBlowup.Acoustic
