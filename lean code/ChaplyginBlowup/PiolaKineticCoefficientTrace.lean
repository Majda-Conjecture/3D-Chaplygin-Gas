import ChaplyginBlowup.PiolaSpatialKineticTrace
import ChaplyginBlowup.PiolaGramCoefficients
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.GramTransport
import ChaplyginBlowup.ContinuousSlabCoefficient

/-! The operator in the time-trace reconstruction is the actual
mass-scaled kinetic coefficient of the original flow. Coercivity
follows pointwise from the same inverse flow bound. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 12500000 in
/-- The time derivative of every spatial kinetic coefficient comes from
the first background velocity derivative and the actual mass residual. -/
theorem piolaKinetic_spatialJets_timeDerivative {O V : Set SpaceTime}
    (hO : IsOpen O) (hV : IsOpen V)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) V)
    (l : List Space) :
    let M := massScaledFlowJacobian X ρ
    let A (z : SpaceTime) := halfResidualVelocityJacobian v γ (flowLift X z)
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let dG (z : SpaceTime) :=
      (A z * M z).adjoint.comp (M z) + (M z).adjoint.comp (A z * M z)
    let word := l.map fun e => ((0,e) : SpaceTime)
    EqOn (directional (1,0) (orderedDerivative word M))
      (orderedDerivative word (fun z => A z * M z)) O ∧
    EqOn (directional (1,0) (orderedDerivative word G)) (orderedDerivative word dG) O := by
  intro M A G dG word
  let F := velocityJacobian X
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hF := velocityJacobian_contDiffOn hO hX
  have hm := (lagrangianMass_contDiffOn hO hX hρ hMap).inv (fun z hz => (hw z hz).ne')
  have hG : ContDiffOn ℝ ∞ G O :=
    hm.smul ((adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF).mul hF)
  have hMSmooth : ContDiffOn ℝ ∞ M O := massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw
  have hMD : EqOn (directional (1,0) M) (fun z => A z*M z) O := by
    intro z hz
    have hM := massScaledFlowJacobian_hasDerivAt hO hV hX hv hρ hMap hFlow hMass
      (t := z.1) (a := z.2) hz (hw z hz)
    have hd := hasDerivAt_timeSlice (z := z)
      ((hMSmooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    exact hd.unique hM
  have hD : EqOn (directional (1,0) G) dG O := by
    intro z hz
    have hM := massScaledFlowJacobian_hasDerivAt hO hV hX hv hρ hMap hFlow hMass
      (t := z.1) (a := z.2) hz (hw z hz)
    have h := gramOperator_hasDerivAt hM
    have hLift : Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 z) := by
      have hCont : Continuous (fun t : ℝ => (t,z.2)) := continuous_id.prodMk continuous_const
      change Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 (z.1,z.2))
      exact hCont.tendsto z.1
    have hIdent : (fun t : ℝ => G (t,z.2)) =ᶠ[𝓝 z.1] fun t => gramOperator (M (t,z.2)) := by
      filter_upwards [hLift.eventually (hO.mem_nhds hz)] with t ht
      change piolaKinetic (lagrangianMass X ρ (t,z.2)) (F (t,z.2)) = gramOperator (M (t,z.2))
      exact (piolaKinetic_eq_scaledGram (hw _ ht).le (F (t,z.2))).symm
    have hd := hasDerivAt_timeSlice (z := z) ((hG.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    exact hd.unique (h.congr_of_eventuallyEq hIdent)
  exact ⟨((orderedDerivative_directional hO word (1,0) hMSmooth).symm).trans
      (orderedDerivative_congr hO word hMD),
    ((orderedDerivative_directional hO word (1,0) hG).symm).trans
      (orderedDerivative_congr hO word hD)⟩

set_option maxHeartbeats 18000000 in
theorem exists_piolaKinetic_coefficientTraces {T C : ℝ} (hT : 0 < T) (hC : 0 < C) (n : ℕ)
    {O V : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    (hBound : ∀ t ∈ Icc 0 T, ∀ a,
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (G : List Space → SpaceTime → Space →L[ℝ] Space) :
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let J (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) H
    (∀ l : List Space, l.length ≤ n → EqOn (G l) (J l) (Ioo 0 T ×ˢ (univ : Set Space))) →
    (∀ l : List Space, l.length ≤ n → ∃ B D : ℝ, 0 ≤ D ∧
      (∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖J l z‖ ≤ B) ∧
      ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) (J l) z‖ ≤ D) →
    ∃ K : ℝ → List Space → SpatialL2 →L[ℝ] SpatialL2,
      (∀ l : List Space, l.length ≤ n → ContinuousOn (fun t => K t l) (Icc 0 T)) ∧
      (∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
        ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space), K t l u a = G l (t,a) (u a)) ∧
      ∀ t ∈ Icc 0 T, ∀ u ∈ PiolaSolenoidal, (C^2)⁻¹*‖u‖^2 ≤ ⟪K t [] u,u⟫ := by
  classical
  intro H J hG hReg
  let F := velocityJacobian X
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hF := velocityJacobian_contDiffOn hO hX
  have hm := (lagrangianMass_contDiffOn hO hX hρ hMap).inv (fun z hz => (hw z hz).ne')
  have hH : ContDiffOn ℝ ∞ H O :=
    hm.smul ((adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF).mul hF)
  obtain ⟨L,hRep,_⟩ := exists_orderedSlabCoefficient_traceOperators
    n hO hSlab hH hReg
  let K (t : ℝ) (l : List Space) := traceExtension hT.le (L l) t
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 T) (l : List Space) (hl : l.length ≤ n) (u : SpatialL2) :
      ∀ᵐ a ∂(volume : Measure Space), K t l u a = J l (t,a) (u a) := by
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    have hKs : K t l = L l s := by
      change L l (projIcc 0 T hT.le t) = L l s
      rw [projIcc_of_mem hT.le ht]
    rw [hKs]
    exact hRep s l hl u
  refine ⟨K,fun l _ => ((L l).continuous.comp continuous_projIcc).continuousOn,?_,?_⟩
  · intro l hl
    have hInterior : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
      rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hInterior] with t ht
    intro u
    filter_upwards [hPoint t (Ioo_subset_Icc_self ht) l hl u] with a ha
    rw [hG l hl (show (t,a) ∈ Ioo 0 T ×ˢ (univ : Set Space) from ⟨ht,mem_univ a⟩)]
    exact ha
  · intro t ht u hu
    let U := movingVelocityRange f m t ⟨u,hu⟩
    have hUL : ∀ᵐ a ∂(volume : Measure Space), U a = massScaledFlowJacobian X ρ (t,a) (u a) :=
      movingVelocityRange_ae f m ht ⟨u,hu⟩
    have hK₀ : (K t [] u : Space → Space) =ᵐ[volume] fun a => H (t,a) (u a) := by
      exact hPoint t ht [] (Nat.zero_le n) u
    have hKin : ⟪K t [] u,u⟫ = ⟪U,U⟫ := by
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hUL,hK₀] with a ha ha'
      rw [ha,ha']
      change ⟪piolaKinetic (lagrangianMass X ρ (t,a)) (F (t,a)) (u a),u a⟫ =
        ⟪massScaledFlowJacobian X ρ (t,a) (u a),massScaledFlowJacobian X ρ (t,a) (u a)⟫
      rw [← piolaKinetic_eq_scaledGram (hw (t,a) (hSlab ⟨ht,mem_univ a⟩)).le (F (t,a))]
      exact adjoint_inner_left _ _ _
    have hNorm : ‖u‖ ≤ C*‖U‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hUL] with a ha
      let N := Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)
      rw [ha]
      calc
        _ = ‖N (massScaledFlowJacobian X ρ (t,a) (u a))‖ :=
          congrArg norm (massScaledFlowJacobian_inverse_apply
            (hw (t,a) (hSlab ⟨ht,mem_univ a⟩)) (hInv t ht a) (u a)).symm
        _ ≤ _ := N.le_of_opNorm_le (hBound t ht a) _
    rw [hKin,real_inner_self_eq_norm_sq]
    apply (inv_mul_le_iff₀ (pow_pos hC 2)).2
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hNorm 2

end ChaplyginBlowup.Acoustic
