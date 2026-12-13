import ChaplyginBlowup.ManuscriptCorrectedVelocityClass
import ChaplyginBlowup.ManuscriptCorrectedStateTraceClass
import ChaplyginBlowup.ManuscriptExactFlowInputEnvelope
import ChaplyginBlowup.ClosedFlowCompleteTimeClass
import ChaplyginBlowup.WeightedFlowPhysicalRawJets
import ChaplyginBlowup.WeightedFlowMatrixHilbertJets

/-! Read the complete-flow Sobolev and pointwise classes from one exact
corrected graph and its own trial geometry, on the same closed slab. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev Newton DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 23000000 in
theorem exists_manuscriptExactFlow_physicalClasses {dLow Bphys : ℝ} (hLow : 0 ≤ dLow) (hPhys : 0 ≤ Bphys) :
    ∃ Cflow : ℝ, 1 ≤ Cflow ∧ ∀ {T freq a R G d D ν Cinv κ₀ Qmax ε C : ℝ}
      (hT : 0 < T) (hf : 1 ≤ freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hTR : T ≤ R)
      (hG : 1 ≤ G) (hLog : Real.log freq ≤ G) (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
      (bLin b : ℕ) (hb : 4 ≤ b),
      let p := zero_lt_one.trans_le hf
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let E := ScaledSoundCorrectionSpace hT.le p b
      let Lower (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
        (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
        (Φ : ℝ → Space ≃ₜ Space) (base z : E) (u : I → Space → AcousticFibre),
      Continuous c → ContDiff ℝ 2 v → ContDiffOn ℝ ∞ v S → ClosedBackgroundSobolevPath hT v 0 →
      (∀ t, Continuous (u t)) → (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) →
      (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u t x) →
      carlemanOrderNorm G freq Lower base ≤ ENNReal.ofReal (Real.exp (2*G)) →
      carlemanOrderNorm ((3/2:ℝ)*G) freq Lower z ≤ 1 →
      let X (w : SpaceTime) := Φ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      ClosedSlabFlowRegularity T X v → (∀ x, Φ 0 x = x) →
      (∀ w ∈ S, ‖velocityJacobian X w‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X w‖ ≤ g.flow_bound) →
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
      (∀ m, ContDiffOn ℝ 1 (fun w : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (w.1,x)) w.2) S) →
      let X₁ (w : SpaceTime) := v (flowLift X w)
      let X₂ (w : SpaceTime) := materialDerivative v v (flowLift X w)
      let Y₁ (w : SpaceTime) := -(velocityJacobian Y w (v w))
      let Y₂ (w : SpaceTime) := -(velocityJacobian Y₁ w (v w))-velocityJacobian Y w (directional (1,0) v w)
      let M := velocityJacobian v ∘ flowLift X
      let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
      let F := velocityJacobian X
      let Q := inverseFlowJacobian X
      let F₁ (w : SpaceTime) := M w*F w
      let F₂ (w : SpaceTime) := (N w+M w*M w)*F w
      let Q₁ (w : SpaceTime) := -(Q w*M w)
      let Q₂ (w : SpaceTime) := Q w*(M w*M w-N w)
      let Ux : Fin 2 → Fin 3 → SpaceTime → Space :=
        ![![(fun w => X w-w.2),X₁,X₂],![(fun w => Y w-w.2),Y₁,Y₂]]
      let UJ : Fin 2 → Fin 3 → SpaceTime → (Space →L[ℝ] Space) :=
        ![![(fun w => F w-1),F₁,F₂],![(fun w => Q w-1),Q₁,Q₂]]
      let weightedJet {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
          (f : Space → A) (m : ℕ) (i : Fin m → Fin 3) :=
        orderedDerivative ((List.ofFn i).map axis) (fun y => χ y • f y)
      let normAtOrder {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Space → A) (m : ℕ) :=
        Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
          ∑ i : Fin k → Fin 3, (lpNorm (weightedJet f k i) 2 volume)^2)
      ∃ (ζ : Fin 3 → ℝ → Space → AcousticFibre) (H A : ℝ),
      1 ≤ H ∧ 0 ≤ A ∧ Real.log H+Real.log 1+A ≤ Cflow*G ∧
      (∀ (t : I) x, ζ 0 t x = u t x) ∧
      (∀ (h : Fin 2) t x, HasDerivAt (fun s => ζ h.castSucc s x) (ζ h.succ t x) t) ∧
      (∀ (h : Fin 3) (t : I),
        let f := ζ h t
        (∀ m i, MemLp (weightedJet f m i) 2 volume) ∧
        (∀ m, let J (x : Space) := orderedWordJet axis f x m
          MemLp J 2 μ ∧ lpNorm J 2 μ ≤ H*weight m A 1) ∧
        ∀ (m : ℕ) x, normAtOrder f m+χ x*‖orderedWordJet axis f x m‖ ≤ H*weight m A 1) ∧
      (∀ (j h : Fin 2) (t : I) x,
        HasDerivWithinAt (fun s => Ux j h.castSucc (s,x)) (Ux j h.succ (t,x)) I t ∧
        HasDerivWithinAt (fun s => UJ j h.castSucc (s,x)) (UJ j h.succ (t,x)) I t) ∧
      ∀ (j : Fin 2) (h : Fin 3) (t : I),
        let η (x : Space) := Ux j h (t,x)
        let A₀ (x : Space) := UJ j h (t,x)
        let Aentries := spatialOperatorEntries ∘ A₀
        (∀ m i, MemLp (weightedJet η m i) 2 volume ∧ MemLp (weightedJet Aentries m i) 2 volume) ∧
        (∀ m, let J (x : Space) := orderedWordJet axis η x m
          let M (x : Space) := orderedWordJet axis Aentries x m
          (MemLp J 2 μ ∧ lpNorm J 2 μ ≤ H*weight m A 1) ∧
          (MemLp M 2 μ ∧ lpNorm M 2 μ ≤ H*weight m A 1)) ∧
        ∀ (m : ℕ) x,
          normAtOrder η m+χ x*‖orderedWordJet axis η x m‖ ≤ H*weight m A 1 ∧
          normAtOrder Aentries m+χ x*‖orderedWordJet axis Aentries x m‖ ≤ H*weight m A 1 := by
  let Cv := exists_manuscriptCorrectedVelocityClass.choose
  have hCv := exists_manuscriptCorrectedVelocityClass.choose_spec.1
  have vel := @exists_manuscriptCorrectedVelocityClass.choose_spec.2
  let Cs := exists_weightedCorrectedState_orderEnvelope_of_timeTraces.choose
  have state := @exists_weightedCorrectedState_orderEnvelope_of_timeTraces.choose_spec.2
  let inputData := @exists_manuscriptExactFlow_inputEnvelope dLow Bphys Cv hLow hPhys hCv
  let Ci := inputData.choose
  have hCi := inputData.choose_spec.1
  have inputs := @inputData.choose_spec.2
  let Ct := exists_closedFlow_completeTimeClass.choose
  have hCt := exists_closedFlow_completeTimeClass.choose_spec.1
  have flow := @exists_closedFlow_completeTimeClass.choose_spec.2
  let S₀ := Cs*(Cv+10)
  let D₀ := max S₀ (Ct*Ci+‖spatialOperatorEntries‖)
  let B := ((2:ℝ)^16+6)*D₀+2
  let Cflow := (1+(2:ℝ)^16)*B
  have hDle : Ct*Ci ≤ D₀ := (le_add_of_nonneg_right (norm_nonneg spatialOperatorEntries)).trans
    (le_max_right S₀ (Ct*Ci+‖spatialOperatorEntries‖))
  have hSle : S₀ ≤ D₀ := le_max_left S₀ (Ct*Ci+‖spatialOperatorEntries‖)
  have hD₀ : 1 ≤ D₀ := (one_le_mul_of_one_le_of_one_le hCt hCi).trans hDle
  have hB : 1 ≤ B := by
    have p : 1 ≤ ((2:ℝ)^16+6)*D₀ := one_le_mul_of_one_le_of_one_le (by norm_num) hD₀
    exact p.trans (le_add_of_nonneg_right zero_le_two)
  refine ⟨Cflow,one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hB,?_⟩
  intro T freq a R G d D ν Cinv κ₀ Qmax ε C hT hf ha ha' hR hTR hG hLog hd hD hν hSub bLin b hb
    p I S E Lower W χ μ c v Bg g Φ base z u hc hv hVs Pv hu hField hRep hBase hCorr X Y hFlow hInit hJac hFaces hYj
    X₁ X₂ Y₁ Y₂ M N F Q F₁ F₂ Q₁ Q₂ Ux UJ weightedJet normAtOrder
  obtain ⟨U,ζ,Hu,Ku,Au,hHu,hKu,hAu,hCost,_,hζ₀,hζ,hζTime,hζRep,hU,hSob,_,hRates⟩ :=
    @vel T freq a R G hT hf ha ha' hR hG hLog b hb base z u v hu hv hVs
      (fun t x => (hField t x).2) hRep hBase hCorr
  have hPhysical (t : I) (x : Space) : ζ 0 t x = soundPerturbation v c (t,x) := by
    rw [hζ₀ t x]
    apply WithLp.ofLp_injective 2
    change ((u t x).fst,(u t x).snd) = (c (t,x)-1,v (t,x))
    rw [(hField t x).1,(hField t x).2,add_sub_cancel_right]
  have hU₀ (t : I) : (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => χ x • soundPerturbation v c (t,x) :=
    (hζRep 0 t).mono fun x hx => hx.trans (congrArg (χ x • ·) (hPhysical t x))
  let V : Fin 2 → SpaceTime → Space := ![v,directional (1,0) v]
  have hVelocity (i : Fin 2) (t : I) (m : ℕ) :
      let L := iteratedFDeriv ℝ m (fun x => V i (t,x))
      let Bv := Real.exp (Cv*G*((m:ℝ)+1)^16)
      MemLp L 2 μ ∧ lpNorm L 2 μ ≤ Bv ∧ ∀ x, χ x*‖L x‖ ≤ Bv := by
    fin_cases i
    · exact (hRates 0 t).2 m
    · exact (hRates 1 t).2 m
  obtain ⟨hLowMap,hMap,hDisp,hSpeed⟩ := inputs g hT hd hD hν hSub ha ha' hR hTR hG hv hc Pv Φ (U 0)
    (hU 0) hHu hKu hAu hCost hFlow hInit hJac hFaces hU₀ (hSob 0) hVelocity
  obtain ⟨hTime,hJet⟩ := @flow T a R Ci G hT ha ha' hR hCi hG Φ v hv hFlow hVs hInit hFaces hYj
    hLowMap hMap hDisp hSpeed
  have hAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg ha]
  let H := Real.exp (B*G)
  let A := (2:ℝ)^16*(B*G)
  have hBG : 0 ≤ B*G := mul_nonneg (zero_le_one.trans hB) (zero_le_one.trans hG)
  have hLogClass : Real.log H+Real.log 1+A ≤ Cflow*G := by
    dsimp only [H,A,Cflow]
    rw [Real.log_exp,Real.log_one,add_zero]
    exact le_of_eq (by ring)
  have hWiden {D : ℝ} (hD : D ≤ D₀) (m : ℕ) :
      Real.exp (D*G*((m:ℝ)+1)^16) ≤ Real.exp (D₀*G*((m:ℝ)+1)^16) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hG)) (by positivity))
  have hState := state ha ha' hR hHu hKu hAu hCv hG hCost U ζ hζ hU hζRep hSob
  refine ⟨ζ,H,A,Real.one_le_exp hBG,mul_nonneg (by positivity) hBG,hLogClass,hζ₀,hζTime,?_,hTime,?_⟩
  · intro h t f
    obtain ⟨hSmooth,hBounds⟩ := hState h t
    have hL (m : ℕ) := And.intro (hBounds m).1 ((hBounds m).2.1.trans (hWiden hSle m))
    exact weightedFlow_physicalSlice_manuscriptClass hSmooth hAbs hR hD₀ hG hL
      (fun m x => ((hBounds m).2.2 x).trans (hWiden hSle m))
  · intro j h t η A₀ Aentries
    obtain ⟨hη,hA₀,hBounds⟩ := hJet j h t
    have hMat := weightedFlow_matrixEntries_orderEnvelope hG (fun x => (conjugatingWeight_pos a R x).le) hA₀
      (fun m => ⟨(hBounds m).2.1,(hBounds m).2.2.1⟩) (fun m x => (hBounds m).2.2.2 x)
    have hAentries : ContDiff ℝ ∞ Aentries := spatialOperatorEntries.contDiff.comp hA₀
    have hMle : Ct*Ci+‖spatialOperatorEntries‖ ≤ D₀ := le_max_right _ _
    have hLx (m : ℕ) := And.intro (hBounds m).1.1 ((hBounds m).1.2.1.trans (hWiden hDle m))
    have hLj (m : ℕ) := And.intro (hMat m).1 ((hMat m).2.1.trans (hWiden hMle m))
    have hx := weightedFlow_physicalSlice_manuscriptClass hη hAbs hR hD₀ hG hLx
      (fun m x => ((hBounds m).1.2.2 x).trans (hWiden hDle m))
    have hj := weightedFlow_physicalSlice_manuscriptClass hAentries hAbs hR hD₀ hG hLj
      (fun m x => ((hMat m).2.2 x).trans (hWiden hMle m))
    exact ⟨fun m i => ⟨hx.1 m i,hj.1 m i⟩,fun m => ⟨hx.2.1 m,hj.2.1 m⟩,
      fun m x => ⟨hx.2.2 m x,hj.2.2 m x⟩⟩

end ChaplyginBlowup.Acoustic
