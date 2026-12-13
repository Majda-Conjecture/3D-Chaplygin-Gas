import ChaplyginBlowup.ClosedFlowMassSpatialJets
import ChaplyginBlowup.FiniteFlowJacobianSlabWordsC1
import ChaplyginBlowup.PiolaSlabCoefficients

/-! The actual Gram and drift coefficients of the fixed Jacobi equation
have jointly C¹ spatial derivatives under the finite-time hypotheses. -/

noncomputable section

open Set ContinuousLinearMap Function
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 17000000 in
theorem piolaFixedCoefficient_spatialWords_of_C1 {T : ℝ}
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ}
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hvs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hρs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => ρ (t,x)))
    (hβs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => β (t,x)))
    (hX : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) (slabInterior T))
    (hv : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) (slabInterior T))
    (hρ : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => ρ (z.1,x)) z.2) (slabInterior T))
    (hβ : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => β (z.1,x)) z.2) (slabInterior T))
    (hw : ∀ t ∈ Icc 0 T, ∀ x, 0 < lagrangianMass X ρ (t,x)) :
    let M := massScaledFlowJacobian X ρ
    let L (z : SpaceTime) := velocityJacobian v (flowLift X z) -
      (velocityJacobian v (flowLift X z)).adjoint + β (flowLift X z) • 1
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let F (z : SpaceTime) := (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => M (t,x))) ∧
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => L (t,x))) ∧
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => G (t,x))) ∧
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => D (t,x))) ∧
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) G) (slabInterior T)) ∧
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) D) (slabInterior T)) ∧
    ∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T) := by
  intro M L G D F
  let I := Icc (0:ℝ) T
  let O : Set SpaceTime := slabInterior T
  let CL := Space →L[ℝ] Space
  let A := velocityJacobian X
  let w := lagrangianMass X ρ
  let V := velocityJacobian v
  let J := V ∘ flowLift X
  let B := β ∘ flowLift X
  let P (z : SpaceTime) := (w z,(A z,(J z,B z)))
  let adj : CL ≃ₗᵢ[ℝ] CL := ContinuousLinearMap.adjoint
  let f (p : ℝ × (CL × (CL × ℝ))) : CL := p.2.2.1 - adj p.2.2.1 + p.2.2.2 • 1
  let pM (p : ℝ × (CL × (CL × ℝ))) : CL := (Real.sqrt p.1)⁻¹ • p.2.1
  let pG (p : ℝ × (CL × (CL × ℝ))) : CL := p.1⁻¹ • ((adj p.2.1)*p.2.1)
  let pD (p : ℝ × (CL × (CL × ℝ))) : CL := p.1⁻¹ • adj ((adj p.2.1)*f p*p.2.1)
  let pF (p : ℝ × (CL × (CL × ℝ))) : CL := p.1⁻¹ • p.2.1
  have hL : ContDiff ℝ ∞ f := by
    have hJ := (contDiff_fst.comp (contDiff_snd.comp contDiff_snd) :
      ContDiff ℝ ∞ (fun p : ℝ × (CL × (CL × ℝ)) => p.2.2.1))
    have hB := (contDiff_snd.comp (contDiff_snd.comp contDiff_snd) :
      ContDiff ℝ ∞ (fun p : ℝ × (CL × (CL × ℝ)) => p.2.2.2))
    exact ((hJ.sub (adj.toContinuousLinearEquiv.contDiff.comp hJ))).add
      (hB.smul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (CL × (CL × ℝ)) => (1:CL))))
  have hMaps (p : ℝ × (CL × (CL × ℝ))) (hp : 0 < p.1) :
      ContDiffAt ℝ ∞ pM p ∧ ContDiffAt ℝ ∞ pG p ∧
      ContDiffAt ℝ ∞ pD p ∧ ContDiffAt ℝ ∞ pF p := by
    have hA : ContDiffAt ℝ ∞ (fun p : ℝ × (CL × (CL × ℝ)) => p.2.1) p :=
      (contDiff_fst.comp contDiff_snd).contDiffAt
    have hW : ContDiffAt ℝ ∞ (fun p : ℝ × (CL × (CL × ℝ)) => p.1⁻¹) p :=
      contDiff_fst.contDiffAt.inv hp.ne'
    have hSqrt : ContDiffAt ℝ ∞ (fun p : ℝ × (CL × (CL × ℝ)) => (Real.sqrt p.1)⁻¹) p :=
      ((Real.contDiffAt_sqrt hp.ne').comp p contDiff_fst.contDiffAt).inv (Real.sqrt_pos.2 hp).ne'
    have hAdj : ContDiffAt ℝ ∞ (fun p : ℝ × (CL × (CL × ℝ)) => adj p.2.1) p :=
      adj.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hA
    refine ⟨hSqrt.smul hA,hW.smul (hAdj.mul hA),?_,hW.smul hA⟩
    have hD := adj.toContinuousLinearEquiv.contDiff.contDiffAt.comp p
      ((hAdj.mul hL.contDiffAt).mul hA)
    exact hW.smul hD
  obtain ⟨hws,hwa⟩ := lagrangianMass_spatialSliceJets_of_C1 hXs hρs hX hρ
  have hAs (t : I) : ContDiff ℝ ∞ (fun x => A (t,x)) := (hXs t).fderiv_right (by simp)
  have hVs (t : I) : ContDiff ℝ ∞ (fun x => V (t,x)) := (hvs t).fderiv_right (by simp)
  have hJs (t : I) : ContDiff ℝ ∞ (fun x => J (t,x)) := (hVs t).comp (hXs t)
  have hBs (t : I) : ContDiff ℝ ∞ (fun x => B (t,x)) := (hβs t).comp (hXs t)
  have hPs (t : I) : ContDiff ℝ ∞ (fun x => P (t,x)) :=
    (hws t).prodMk ((hAs t).prodMk ((hJs t).prodMk (hBs t)))
  have hPoint {Q : (ℝ × (CL × (CL × ℝ))) → CL}
      (hQ : ∀ p, 0 < p.1 → ContDiffAt ℝ ∞ Q p) (t : I) :
      ContDiff ℝ ∞ (fun x => Q (P (t,x))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hQ (P (t,x)) (hw t t.property x)).comp x (hPs t).contDiffAt
  have hMs : ∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x)) := hPoint (fun p hp => (hMaps p hp).1)
  have hLs : ∀ t : I, ContDiff ℝ ∞ (fun x => L (t,x)) := hPoint (fun _ _ => hL.contDiffAt)
  have hGs : ∀ t : I, ContDiff ℝ ∞ (fun x => G (t,x)) := hPoint (fun p hp => (hMaps p hp).2.1)
  have hDs : ∀ t : I, ContDiff ℝ ∞ (fun x => D (t,x)) := hPoint (fun p hp => (hMaps p hp).2.2.1)
  have hFs : ∀ t : I, ContDiff ℝ ∞ (fun x => F (t,x)) := hPoint (fun p hp => (hMaps p hp).2.2.2)
  let i (z : SpaceTime) (hz : z ∈ O) : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
  have hA := velocityJacobian_spatialJet_contDiffOn_one (X := X) hX
  have hV := velocityJacobian_spatialJet_contDiffOn_one (X := v) hv
  have hJ := contDiffOn_one_pullSpatialSliceJets hXs hVs hX hV
  have hB := contDiffOn_one_pullSpatialSliceJets hXs hβs hX hβ
  have hPj (k : ℕ) :
      ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => P (z.1,x)) z.2) O :=
    contDiffOn_one_iteratedSpatialPair (S := O) (f := w)
      (g := fun z : SpaceTime => (A z,(J z,B z))) k
      (fun z hz => (hws (i z hz)).contDiffAt)
      (fun z hz => ((hAs (i z hz)).prodMk ((hJs (i z hz)).prodMk (hBs (i z hz)))).contDiffAt)
      (hwa k)
      (contDiffOn_one_iteratedSpatialPair (S := O) (f := A) (g := fun z : SpaceTime => (J z,B z)) k
        (fun z hz => (hAs (i z hz)).contDiffAt)
        (fun z hz => ((hJs (i z hz)).prodMk (hBs (i z hz))).contDiffAt) (hA k)
        (contDiffOn_one_iteratedSpatialPair (S := O) (f := J) (g := B) k
          (fun z hz => (hJs (i z hz)).contDiffAt) (fun z hz => (hBs (i z hz)).contDiffAt)
          (hJ k) (hB k)))
  have hJets {Q : (ℝ × (CL × (CL × ℝ))) → CL}
      (hQ : ∀ p, 0 < p.1 → ContDiffAt ℝ ∞ Q p) (k : ℕ) :
      ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => Q (P (z.1,x))) z.2) O :=
    contDiffOn_one_iteratedSpatialMap (f := P) (L := Q) k
      (fun z hz => (hPs (i z hz)).contDiffAt) (fun z hz => hQ (P z) (hw z.1 (i z hz).property z.2)) hPj
  refine ⟨hMs,hLs,hGs,hDs,hFs,?_,?_,?_⟩
  · exact orderedSpatialWords_of_sliceJets (fun t ht => hGs ⟨t,Ioo_subset_Icc_self ht⟩)
      (hJets (fun p hp => (hMaps p hp).2.1))
  · exact orderedSpatialWords_of_sliceJets (fun t ht => hDs ⟨t,Ioo_subset_Icc_self ht⟩)
      (hJets (fun p hp => (hMaps p hp).2.2.1))
  · exact orderedSpatialWords_of_sliceJets (fun t ht => hFs ⟨t,Ioo_subset_Icc_self ht⟩)
      (hJets (fun p hp => (hMaps p hp).2.2.2))

end ChaplyginBlowup.Acoustic
