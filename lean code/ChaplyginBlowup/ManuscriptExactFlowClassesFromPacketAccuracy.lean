import ChaplyginBlowup.ManuscriptExactFlowPhysicalClasses

/-! Read the full physical classes on the exact packet itself. The finite
correction bound supplies the small Carleman norm needed by the flow estimate. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev Newton DerivativeWeight

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 21000000 in
theorem exists_manuscriptExactFlow_physicalClasses_of_packet_accuracy {dLow Bphys : ℝ} (hLow : 0 ≤ dLow) (hPhys : 0 ≤ Bphys) :
    ∃ Cflow : ℝ, 1 ≤ Cflow ∧ ∀ {T freq a R G d D ν Cinv κ₀ Qmax ε C : ℝ}
      (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
      1 ≤ G → Real.log freq ≤ G → 0 < d → d ≤ D → 0 ≤ ν → ν < 1 →
      ∀ bLin b : ℕ, 4 ≤ b →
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
      ContDiff ℝ 2 c → ContDiff ℝ 2 v → ContDiffOn ℝ ∞ v S → ClosedBackgroundSobolevPath hT v 0 →
      ContDiffOn ℝ ∞ (fun w : SpaceTime => u (projIcc 0 T hT.le w.1) w.2) S →
      (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) →
      (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u t x) →
      carlemanOrderNorm G freq Lower base ≤ ENNReal.ofReal (Real.exp (2*G)) →
      ∀ {N : ℕ} {Dq : ℝ}, Dq ≤ (N:ℝ) →
      carlemanOrderNorm ((3/2:ℝ)*G) freq Lower z ≤ ENNReal.ofReal (freq^(-(N:ℝ)+Dq)) →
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
      let Jrate := materialDerivative v (velocityJacobian v) ∘ flowLift X
      let F := velocityJacobian X
      let Q := inverseFlowJacobian X
      let F₁ (w : SpaceTime) := M w*F w
      let F₂ (w : SpaceTime) := (Jrate w+M w*M w)*F w
      let Q₁ (w : SpaceTime) := -(Q w*M w)
      let Q₂ (w : SpaceTime) := Q w*(M w*M w-Jrate w)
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
  obtain ⟨Cflow,hCflow,read⟩ := exists_manuscriptExactFlow_physicalClasses hLow hPhys
  refine ⟨Cflow,hCflow,?_⟩
  intro T freq a R G d D ν Cinv κ₀ Qmax ε C hT hf ha ha' hR hTR hG hLog hd hD hν hSub bLin b hb
    p I S E Lower W χ μ c v Bg g Φ base z u hc hv hvS Pv hu hField hRep hBase N Dq hDq hAccuracy
    X Y hFlow hInit hJac hFaces hYj
  have hSlice (t : I) : Continuous (u t) := by
    have hs : ContDiff ℝ ∞ (fun x => u (projIcc 0 T hT.le (t:ℝ)) x) :=
      hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
    simpa only [projIcc_of_mem hT.le t.property] using hs.continuous
  have hExp : -(N:ℝ)+Dq ≤ 0 := by linarith only [hDq]
  have hCorr : carlemanOrderNorm ((3/2:ℝ)*G) freq Lower z ≤ 1 :=
    hAccuracy.trans (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hf hExp))
  exact @read T freq a R G d D ν Cinv κ₀ Qmax ε C hT hf ha ha' hR hTR hG hLog hd hD hν hSub
    bLin b hb c v Bg g Φ base z u hc.continuous hv hvS Pv hSlice hField hRep hBase hCorr
    hFlow hInit hJac hFaces hYj

end ChaplyginBlowup.Acoustic
