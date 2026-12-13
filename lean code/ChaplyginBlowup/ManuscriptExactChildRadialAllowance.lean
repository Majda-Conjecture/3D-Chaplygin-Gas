import ChaplyginBlowup.ManuscriptTrialGeometryFromExactCorrection
import ChaplyginBlowup.ManuscriptSameFieldRadialAllowance
import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.AcousticEnergyProjection

/-! Read the smaller radial allowance on the already constructed child.
Its closed physical field and both particle maps come from the same solve. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Newton Sobolev TimeSobolev

set_option synthInstance.maxHeartbeats 700000 in
set_option maxHeartbeats 12500000 in
theorem ManuscriptNewtonTrialNeighborhood.sameExactChild_radialAllowance
    {T freq d D ν Cinv κ₀ Qmax ε εsolver C dLow Bphys G a R γ Cq : ℝ}
    {hT : 0 < T} {hf : 0 < freq} {bLin b N : ℕ}
    {base : ScaledSoundCorrectionSpace hT.le hf b}
    (trial : ManuscriptNewtonTrialNeighborhood hT.le hf d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base)
    (z : ScaledSoundCorrectionSpace hT.le hf b) (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (Bg : List Space → Trace T EnergySpace)
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax εsolver C dLow Bphys G a R bLin c v Bg) :
    let I := Icc (0:ℝ) T
    let lower (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤
      ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) →
    (Cq+γ)*G ≤ (N:ℝ)*Real.log freq →
    scaledSoundCorrectionConstraint hT.le hf b z = 0 →
    ContDiff ℝ 2 c → ContDiff ℝ 2 v →
    (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) →
    (∀ t, (trace (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • u t x) →
    ∃ g' : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg,
      g'.X = g.X ∧ g'.Y = g.Y ∧ g'.coercivity = g.coercivity ∧ g'.flow_bound = g.flow_bound := by
  intro I lower trace hNorm hGate hConstraint hc hv hField hWeighted
  have hcS := (Pc.physical_coefficients isOpen_univ hc.contDiffOn (subset_univ _)).1
  have hvS := (Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)).1
  let BgRadial (l : List Space) : Trace T EnergySpace :=
    acousticScalarInsert.compLeftContinuous ℝ I (Pc.value l)+acousticVectorInsert.compLeftContinuous ℝ I (Pv.value l)
  have hBg (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun l => BgRadial l t) := by
    intro l e hl
    exact ((Pc.valueSpatial m t l e hl).compLpL (energyPairMap.comp (ContinuousLinearMap.inl ℝ ℝ Space))).add
      ((Pv.valueSpatial m t l e hl).compLpL (energyPairMap.comp (ContinuousLinearMap.inr ℝ ℝ Space)))
  have hRep (t : I) : (BgRadial [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x) := by
    change ((acousticScalarInsert (Pc.value [] t)+acousticVectorInsert (Pv.value [] t) : EnergySpace) :
      Space → AcousticFibre) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (acousticScalarInsert (Pc.value [] t)) (acousticVectorInsert (Pv.value [] t)),
      acousticScalarInsert_ae (Pc.value [] t),acousticVectorInsert_ae (Pv.value [] t),Pc.represents t,Pv.represents t]
      with x hAdd hScalar hVector hC hV
    rw [hAdd,Pi.add_apply,hScalar,hVector,hC,hV,← map_add]
    congr 1
    ext <;> simp
  have hGraph (t : I) : (trace (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    refine (hWeighted t).trans (.of_forall fun x => ?_)
    change conjugatingWeight a R x • u t x = conjugatingWeight a R x • soundPerturbation v c (t,x)
    apply congrArg (fun w : AcousticFibre => conjugatingWeight a R x • w)
    apply WithLp.ofLp_injective 2
    change (u t x).ofLp = (c (t,x)-1,v (t,x))
    obtain ⟨hc,hv⟩ := hField t x
    rw [hc,hv,add_sub_cancel_right]
    rfl
  obtain ⟨radial⟩ := trial.geometry_of_carlemanCorrection z c v BgRadial
    hNorm hGate hConstraint hc hv hcS hvS hGraph hBg hRep
  obtain ⟨g',hX,hY,hCoerc,hFlow,_⟩ := g.exists_sameFlow_with_radialAllowance radial
  exact ⟨g',hX,hY,hCoerc,hFlow⟩

end ChaplyginBlowup.Acoustic
