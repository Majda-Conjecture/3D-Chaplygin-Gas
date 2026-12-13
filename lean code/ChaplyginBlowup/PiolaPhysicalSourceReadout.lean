import ChaplyginBlowup.PiolaSourceCoefficientJets
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.SlabSpatialTimeIntegral
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier
import ChaplyginBlowup.ContinuousSpatialProductTrace
import ChaplyginBlowup.JacobiSlabProductTrace

/-! Read the two actual sources in label coordinates. The mass
normalisations cancel to give the transposed deformation gradient in
the manuscript's projected equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

private theorem piolaSource_mass_cancel {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {z : SpaceTime} (hMass : 0 < lagrangianMass X ρ z) (w : Space) :
    (massScaledFlowJacobian X ρ z).adjoint (Real.sqrt (lagrangianMass X ρ z) • w) =
      (velocityJacobian X z).adjoint w := by
  let A : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  let s := Real.sqrt (lagrangianMass X ρ z)
  have hs : 0 < s := Real.sqrt_pos.2 hMass
  change A (s⁻¹ • velocityJacobian X z) (s • w) = A (velocityJacobian X z) w
  rw [A.map_smul,smul_apply,map_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

set_option maxHeartbeats 11300000 in
theorem piolaJacobiSources_ae_original {T : ℝ}
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (U A : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2) (G₀ G₁ : SpaceTime → Space)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hA : ActsAsSlabCoefficient (U.adjoint.comp A.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint))
    (h₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g₀ t a = pullNormalised X ρ G₀ (t,a))
    (h₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g₁ t a = pullNormalised X ρ G₁ (t,a))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), 0 < lagrangianMass X ρ (t,a)) :
    let d₀ := U.adjoint g₁
    let d₁ := (U.adjoint.comp A.adjoint) g₁-U.adjoint g₀
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      d₀ t a = (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a)))) ∧
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      d₁ t a = (velocityJacobian X (t,a)).adjoint
        ((velocityJacobian v (flowLift X (t,a))).adjoint (G₁ (flowLift X (t,a)))-G₀ (flowLift X (t,a))) := by
  intro d₀ d₁
  have hPull (g : TimeL2 T SpatialL2) (G : SpaceTime → Space)
      (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        g t a = pullNormalised X ρ G (t,a)) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        U.adjoint g t a = (velocityJacobian X (t,a)).adjoint (G (flowLift X (t,a))) := by
    filter_upwards [hU g,h,hMass] with t hUt hgt hMt
    filter_upwards [hUt,hgt,hMt] with a hu hg hm
    rw [hu,hg,pullNormalised,piolaSource_mass_cancel hm]
  refine ⟨hPull g₁ G₁ h₁,?_⟩
  let J := (U.adjoint.comp A.adjoint) g₁
  let K := U.adjoint g₀
  filter_upwards [hA g₁,h₁,hMass,hPull g₀ G₀ h₀,Lp.coeFn_sub J K] with t hAj hgt hMt hKt ht
  change d₁ t = J t-K t at ht
  rw [ht]
  filter_upwards [hAj,hgt,hMt,hKt,Lp.coeFn_sub (J t) (K t)] with a ha hg hm hk hs
  change J t a = ((massScaledFlowJacobian X ρ (t,a)).adjoint.comp
    (velocityJacobian v (flowLift X (t,a))).adjoint) (g₁ t a) at ha
  rw [show (J t-K t) a = J t a-K t a from hs,ha,hk,hg,pullNormalised,comp_apply,map_smul,
    piolaSource_mass_cancel hm,map_sub]

set_option maxHeartbeats 9500000 in
/-- The two physical pullbacks give the original projected source after
reordering the spatial and time variables. -/
theorem slabSpatialSlices_piolaJacobiSource_eq_of_physicalFields {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (U J : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2) (G₀ G₁ : SpaceTime → Space)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hJ : ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint))
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g₀ t a = pullNormalised X ρ G₀ (t,a))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g₁ t a = pullNormalised X ρ G₁ (t,a))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), 0 < lagrangianMass X ρ (t,a))
    (d₀ d₁ : spaceFirstL2 T)
    (hBase₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      (slabSpatialSlices T).symm d₀ t a = (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a))))
    (hBase₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      (slabSpatialSlices T).symm d₁ t a = (velocityJacobian X (t,a)).adjoint
        ((velocityJacobian v (flowLift X (t,a))).adjoint (G₁ (flowLift X (t,a)))-G₀ (flowLift X (t,a)))) :
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    d₀+I d₁ = slabSpatialSlices T (piolaJacobiSource hT.le U J g₀ g₁) := by
  intro I
  let S := slabSpatialSlices T
  obtain ⟨hF₀,hF₁⟩ := piolaJacobiSources_ae_original U J g₀ g₁ G₀ G₁ hU hJ hg₀ hg₁ hMass
  have hRead {F : SpaceTime → Space} {a : spaceFirstL2 T} {b : TimeL2 T SpatialL2}
      (ha : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S.symm a t x = F (t,x))
      (hb : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, b t x = F (t,x)) :
      a = S b := by
    apply S.symm.injective
    rw [S.symm_apply_apply]
    apply Lp.ext
    filter_upwards [ha,hb] with t ht ht'
    apply Lp.ext
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.trans hx'.symm
  have h₀ : d₀ = S (U.adjoint g₁) :=
    hRead (F := fun z => (velocityJacobian X z).adjoint (G₁ (flowLift X z))) hBase₀ hF₀
  have h₁ : d₁ = S ((U.adjoint.comp J.adjoint) g₁-U.adjoint g₀) :=
    hRead (F := fun z => (velocityJacobian X z).adjoint
      ((velocityJacobian v (flowLift X z)).adjoint (G₁ (flowLift X z))-G₀ (flowLift X z))) hBase₁ hF₁
  let f := U.adjoint (J.adjoint g₁-g₀)
  have hf : f = (U.adjoint.comp J.adjoint) g₁-U.adjoint g₀ :=
    map_sub U.adjoint (J.adjoint g₁) g₀
  have hInt : S ((timeBackwardIntegral (E := SpatialL2) hT.le) f) = I (S f) :=
    slabSpatialSlices_timeBackwardIntegral hT.le f
  have hd₁base : d₁ = S f := h₁.trans (congrArg S hf.symm)
  calc
    d₀+I d₁ = S (U.adjoint g₁)+I (S f) := by
      exact congrArg₂ (fun a b : spaceFirstL2 T => a+b) h₀ (congrArg I hd₁base)
    _ = S (U.adjoint g₁+(timeBackwardIntegral (E := SpatialL2) hT.le) f) :=
      (congrArg (fun w : spaceFirstL2 T => S (U.adjoint g₁)+w) hInt.symm).trans
        (map_add S (U.adjoint g₁) ((timeBackwardIntegral (E := SpatialL2) hT.le) f)).symm
    _ = _ := rfl

set_option maxHeartbeats 6800000 in
/-- The derivatives in the fixed projected equation are the derivatives
of the physical right hand sides after pulling them back to the labels. -/
theorem piolaJacobiSourceJets_eq_of_physicalFields {T : ℝ} (n : ℕ)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (U A : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2) (G₀ G₁ : SpaceTime → Space)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hA : ActsAsSlabCoefficient (U.adjoint.comp A.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint))
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₀ t a = pullNormalised X ρ G₀ (t,a))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₁ t a = pullNormalised X ρ G₁ (t,a))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      0 < lagrangianMass X ρ (t,a))
    (d₀ d₁ : List Space → spaceFirstL2 T)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀) (hd₁ : HasSpatialWeakDerivativesTo n d₁)
    (hd₀Base : d₀ [] = slabSpatialSlices T (U.adjoint g₁))
    (hd₁Base : d₁ [] = slabSpatialSlices T ((U.adjoint.comp A.adjoint) g₁-U.adjoint g₀))
    (F₀ F₁ : List Space → TimeL2 T SpatialL2)
    (hF₀ : HasTimeL2SpatialWeakDerivativesTo n F₀)
    (hF₁ : HasTimeL2SpatialWeakDerivativesTo n F₁)
    (hF₀Base : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      F₀ [] t a = (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a))))
    (hF₁Base : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      F₁ [] t a = (velocityJacobian X (t,a)).adjoint
        ((velocityJacobian v (flowLift X (t,a))).adjoint (G₁ (flowLift X (t,a)))-
          G₀ (flowLift X (t,a)))) :
    ∀ l : List Space, l.length ≤ n →
      d₀ l = slabSpatialSlices T (F₀ l) ∧ d₁ l = slabSpatialSlices T (F₁ l) := by
  obtain ⟨h₀,h₁⟩ := piolaJacobiSources_ae_original U A g₀ g₁ G₀ G₁ hU hA hg₀ hg₁ hMass
  have hTime₀ : U.adjoint g₁ = F₀ [] := by
    apply Lp.ext
    filter_upwards [h₀,hF₀Base] with t ht hF
    apply Lp.ext
    filter_upwards [ht,hF] with x hx hFx
    exact hx.trans hFx.symm
  have hTime₁ : (U.adjoint.comp A.adjoint) g₁-U.adjoint g₀ = F₁ [] := by
    apply Lp.ext
    filter_upwards [h₁,hF₁Base] with t ht hF
    apply Lp.ext
    filter_upwards [ht,hF] with x hx hFx
    exact hx.trans hFx.symm
  have hR₀ : HasSpatialWeakDerivativesTo n (fun l => slabSpatialSlices T (F₀ l)) :=
    fun l e hl => isSpatialWeakDerivative_slabSpatialSlices (hF₀ l e hl)
  have hR₁ : HasSpatialWeakDerivativesTo n (fun l => slabSpatialSlices T (F₁ l)) :=
    fun l e hl => isSpatialWeakDerivative_slabSpatialSlices (hF₁ l e hl)
  intro l hl
  exact ⟨hd₀.eq_of_base hR₀ (hd₀Base.trans (congrArg (slabSpatialSlices T) hTime₀)) l hl hl,
    hd₁.eq_of_base hR₁ (hd₁Base.trans (congrArg (slabSpatialSlices T) hTime₁)) l hl hl⟩

set_option maxHeartbeats 12500000 in
/-- Construct both differentiated source fields directly from the physical
pullbacks, using just the two matrix coefficients of the fixed equation. -/
theorem exists_piolaJacobiSource_timeJets_of_pullbacks {T : ℝ} (hT : 0 < T) (n : ℕ)
    {X v : SpaceTime → Space} {G₀ G₁ : SpaceTime → Space}
    (U₀ U₁ : List Space → TimeL2 T SpatialL2)
    (hU₀ : HasTimeL2SpatialWeakDerivativesTo n U₀)
    (hU₁ : HasTimeL2SpatialWeakDerivativesTo n U₁)
    (hRep₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      U₀ [] t a = G₀ (flowLift X (t,a)))
    (hRep₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      U₁ [] t a = G₁ (flowLift X (t,a))) :
    let C (t : Icc (0:ℝ) T) (a : Space) := (velocityJacobian X (t,a)).adjoint
    let D (t : Icc (0:ℝ) T) (a : Space) := (C t a).comp
      (velocityJacobian v (flowLift X (t,a))).adjoint
    ∀ (hC : ∀ t, ContDiff ℝ ∞ (C t)) (hD : ∀ t, ContDiff ℝ ∞ (D t))
      (b c : List Space → ℝ)
      (hB : ∀ t l a, ‖orderedDerivative l (C t) a‖ ≤ b l)
      (hBd : ∀ t l a, ‖orderedDerivative l (D t) a‖ ≤ c l),
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hC t) b (hB t) l)) →
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hD t) c (hBd t) l)) →
    ∃ F₀ F₁ : List Space → TimeL2 T SpatialL2,
      HasTimeL2SpatialWeakDerivativesTo n F₀ ∧ HasTimeL2SpatialWeakDerivativesTo n F₁ ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        F₀ [] t a = (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a)))) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        F₁ [] t a = (velocityJacobian X (t,a)).adjoint
          ((velocityJacobian v (flowLift X (t,a))).adjoint (G₁ (flowLift X (t,a)))-
            G₀ (flowLift X (t,a)))) ∧
      ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT.le t
        let P := spatialOrderedMultiplier (hC s) b (hB s)
        let Q := spatialOrderedMultiplier (hD s) c (hBd s)
        F₀ l t = orderedJetProduct P (fun j => U₁ j t) l ∧
        F₁ l t = orderedJetProduct Q (fun j => U₁ j t) l-orderedJetProduct P (fun j => U₀ j t) l := by
  intro C D hC hD b c hB hBd hCt hDt
  obtain ⟨V₀,hV₀,hV₀Jet,hV₀Base⟩ :=
    exists_timeL2_spatialJets_of_continuousMultiplier hT.le n C hC b hB hCt U₀ hU₀
  obtain ⟨V₁,hV₁,hV₁Jet,hV₁Base⟩ :=
    exists_timeL2_spatialJets_of_continuousMultiplier hT.le n C hC b hB hCt U₁ hU₁
  obtain ⟨W,hW,hWJet,hWBase⟩ :=
    exists_timeL2_spatialJets_of_continuousMultiplier hT.le n D hD c hBd hDt U₁ hU₁
  refine ⟨V₁,W-V₀,hV₁,hW.sub hV₀,?_,?_,?_⟩
  · filter_upwards [hV₁Base,hRep₁,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t hV hR ht
    filter_upwards [hV,hR] with a ha hr
    have htime := projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)
    simpa only [C,htime,hr] using ha
  · filter_upwards [hWBase,hV₀Base,hRep₀,hRep₁,Lp.coeFn_sub (W []) (V₀ []),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t hW₀ hV hR₀ hR₁ hSub ht
    change (W []-V₀ []) t = W [] t-V₀ [] t at hSub
    change ∀ᵐ a ∂(volume : Measure Space), (W []-V₀ []) t a = _
    rw [hSub]
    filter_upwards [hW₀,hV,hR₀,hR₁,Lp.coeFn_sub (W [] t) (V₀ [] t)] with a ha hb h₀ h₁ hs
    have htime := projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)
    rw [show (W [] t-V₀ [] t) a = W [] t a-V₀ [] t a from hs,ha,hb]
    simp only [D,C,htime,h₀,h₁,comp_apply,map_sub]
  · intro l hl
    filter_upwards [hV₀Jet l hl,hV₁Jet l hl,hWJet l hl,Lp.coeFn_sub (W l) (V₀ l)]
      with t h₀ h₁ h₂ hs
    change (W l-V₀ l) t = W l t-V₀ l t at hs
    exact ⟨h₁,hs.trans (congrArg₂ Sub.sub h₂ h₀)⟩

set_option maxHeartbeats 7800000 in
/-- The first right hand side in the fixed equation has the continuous
trace obtained by multiplying the physical pullback of the value source. -/
theorem exists_piolaJacobiSource_valueTraceJets_of_pullback {T : ℝ} (hT : 0 < T) (n : ℕ)
    {X G₁ : SpaceTime → Space} (S : List Space → Trace T SpatialL2)
    (hS : ∀ t, HasSpatialWeakDerivativesTo n (fun l => S l t))
    (hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      traceExtension hT.le (S []) t a = G₁ (flowLift X (t,a)))
    (d₀ : List Space → spaceFirstL2 T) (hd₀ : HasSpatialWeakDerivativesTo n d₀)
    (hD₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (d₀ []) t a =
        (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a)))) :
    let C (t : Icc (0:ℝ) T) (a : Space) := (velocityJacobian X (t,a)).adjoint
    ∀ (hC : ∀ t, ContDiff ℝ ∞ (C t)) (b : List Space → ℝ)
      (hB : ∀ t l a, ‖orderedDerivative l (C t) a‖ ≤ b l),
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hC t) b (hB t) l)) →
    ∃ R : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => R l t)) ∧
      (∀ l : List Space, l.length ≤ n →
        slabSpatialSlices T (traceToLp hT.le (R l)) = d₀ l ∧ ‖d₀ l‖ ≤ Real.sqrt T*‖R l‖) ∧
      ∀ l : List Space, l.length ≤ n → ∀ t,
        let A := spatialOrderedMultiplier (hC t) b (hB t)
        R l t = A [] (S l t)+spatialWeakCommutator A (fun j => S j t) l := by
  intro C hC b hB hCt
  obtain ⟨R,hR,hRBase,hJet⟩ := exists_trace_spatialJets_of_continuousMultiplier
    n C hC b hB hCt S hS
  let E := slabSpatialSlices T
  have hBase : traceToLp hT.le (R []) = E.symm (d₀ []) := by
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (R []),hD₀,hRep,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hd hG hI
    let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self hI⟩
    have hTime : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change traceToLp hT.le (R []) t = R [] (projIcc 0 T hT.le t) at ht
    change ∀ᵐ a ∂(volume : Measure Space), S [] (projIcc 0 T hT.le t) a = _ at hG
    rw [hTime] at ht hG
    rw [ht]
    apply Lp.ext
    filter_upwards [hRBase s,hd,hG] with a ha hb hc
    rw [ha,hb,hc]
  have hRD := hasSpatialWeakDerivativesTo_slabTrace hT.le n R hR
  have he : E (traceToLp hT.le (R [])) = d₀ [] := by rw [hBase,E.apply_symm_apply]
  have hOp : ‖(traceToLp hT.le : Trace T SpatialL2 →L[ℝ] TimeL2 T SpatialL2)‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  refine ⟨R,hR,?_,hJet⟩
  intro l hl
  have h := hRD.eq_of_base hd₀ he l hl hl
  refine ⟨h,?_⟩
  rw [← h,(slabSpatialSlices T).norm_map]
  exact (traceToLp hT.le).le_of_opNorm_le hOp (R l)

end ChaplyginBlowup.Acoustic

