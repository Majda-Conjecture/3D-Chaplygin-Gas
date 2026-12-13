import ChaplyginBlowup.PiolaFixedLabelL2OfPhysicalSourcesC1
import ChaplyginBlowup.PiolaFixedPhysicalSourcePullbackC1
import ChaplyginBlowup.JacobiFixedPhysicalL2PairC1
import ChaplyginBlowup.JacobiFixedPhysicalRateL2
import ChaplyginBlowup.ClosedPiolaFixedCoefficientWords

/-! The fixed-order kinematic estimate starting with the actual two
physical sources. Their pullbacks, the coercive solve, and the inverse
change of variables are used on the same original displacement. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxRecDepth 4000 in
set_option maxHeartbeats 25000000 in
theorem OrdinaryJacobiSolution.exists_fixed_kinematicL2_from_physicalDoubleSourceC1
    (b a : ℕ) (hb : 4 ≤ b) :
    ∃ (d₀ : ℕ) (C K Kread : ℝ), 0 < C ∧ 0 < K ∧ 0 < Kread ∧
    ∀ {T P aₚ k κ Cv Cβ Jmax : ℝ} (hT : 0 < T), 2 ≤ P →
    0 ≤ aₚ → 0 ≤ k → 0 < κ → 0 < Cv → 0 ≤ Cβ → 0 ≤ Jmax →
    Cv ≤ P^a → κ⁻¹ ≤ P^a → 1+aₚ*Jmax ≤ P^a → 1+T/Real.pi ≤ P^a →
    ∀ {m : ℕ}, 1 ≤ m → m ≤ b →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (t : ℝ) := (Φ t).symm
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let S := slabSpatialSlices T
    let O := slabInterior T
    Measurable X → Measurable (fun z : SpaceTime => Y z.1 z.2) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (Φ z.1 : Space → Space) z.2) O) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (Y z.1 : Space → Space) z.2) O) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (fun x => v (z.1,x)) z.2) O) →
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ {dx dy Jx Jy Lx Ly : ℝ}, 0 < dx → 0 < dy → 0 ≤ Jx → 0 ≤ Jy →
    let Geom (F : ℝ → Space ≃ₜ Space) (d J L : ℝ) :=
      ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (F t : Space → Space) ∧
        (∀ x, d ≤ (fderiv ℝ (F t : Space → Space) x).det) ∧
        (volume : Measure Space).map (F t) ≤ ENNReal.ofReal J • volume ∧
        ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (F t : Space → Space) x‖ ≤ L^i
    Geom Φ dx Jx Lx → Geom Y dy Jy Ly →
    ∀ {ρ β βseed : SpaceTime → ℝ} {F : MassSlabL2 T ρ},
    ∀ (sol : OrdinaryJacobiSolution X v ρ βseed F),
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => β (t,x))) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (fun x => ρ (z.1,x)) z.2) O) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (fun x => β (z.1,x)) z.2) O) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    (∀ t ∈ I, ∀ x, 0 < lagrangianMass X ρ (t,x)) →
    let γ := relativeMassResidual ρ v
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, let y := flowLift X (t,x)
      jacobiCurvature ρ v y = γ y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y)) →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ),
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cv) →
    ∀ (Kop B : SlabEndomorphism T),
    ActsAsSlabCoefficient Kop (jacobiCurvature ρ v ∘ flowLift X) →
    (∀ p : TimeL2 T SpatialL2, ⟪Kop p,p⟫ ≤ k*‖p‖^2) →
    ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ Cβ) →
    (∀ z : Graph T SpatialL2, z ∈ H10 T → ‖sol.massScaling z.fst‖ ≤ aₚ*‖sol.massScaling z.snd‖) →
    κ ≤ 1-k*aₚ^2-‖B‖*aₚ-Cβ*aₚ^2 →
    let M := massScaledFlowJacobian X ρ
    let Av := velocityJacobian v ∘ flowLift X
    let Dr (z : SpaceTime) := Av z-(Av z).adjoint+β (flowLift X z) • 1
    let Read (z : SpaceTime) := (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z
    MemLp M ∞ (labelSlabMeasure T) → MemLp Av ∞ (labelSlabMeasure T) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖Av (t,x)‖ ≤ Jmax) →
    MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ) →
    ∀ {Nsrc Nmat Nread : ℝ}, 0 < Nsrc → 0 < Nmat → Nmat ≤ P^a → 0 ≤ Nread →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) (b+2) Nsrc ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (Av (t,x))) (b+2) Nsrc) →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) (b+2) Nmat ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (Dr (t,x))) (b+2) Nmat) →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (Read (t,x)-1)) (b+2) Nread) →
    ∀ (A : List Space → SpaceTime → Space →L[ℝ] Space), FinitePiolaSpatialCoefficients T (b+2) A →
    (∀ y ∈ (O : Set SpaceTime), A [] y = velocityJacobian v y-γ y • (1 : Space →L[ℝ] Space)) →
    ∀ {c₀ Brate : ℝ}, 0 < c₀ → (∀ᵐ y ∂slabVolume T, c₀ ≤ ρ y) → 0 ≤ Brate →
    (∀ l : List (Fin 3), l.length ≤ m → ∀ᵐ y ∂labelSlabMeasure T, ‖A (l.map axis) y‖ ≤ Brate) →
    ∀ (G₀ G₁ : MassSlabL2 T ρ), solvesJacobiLabel X v ρ β G₀ G₁ sol.displacement →
    ∀ (U₀ : List Space → spaceFirstL2 T) (U₁ : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ → (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) →
    let Fflow (J L : ℝ) := (2:ℝ)^m*(((m.factorial:ℝ)*(max 1 L)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m))*(3:ℝ)^(m+1)
    let Fmat (B : ℝ) := (2:ℝ)^m*(1+(2:ℝ)^m)*B
    let Csrc := (1+(2:ℝ)^m)*Fmat (1+C*(K*(1+(2:ℝ)^(b+2)*Nsrc)*Nsrc))*Fflow Jx Lx
    let Cread := Fflow Jy Ly*Fmat (1+Kread*Nread)
    let H := labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)
    let bound := Cread*(P^d₀*(Csrc*H))
    ∃ U rate disp : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m U ∧ HasSpatialWeakDerivativesTo m rate ∧
      HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (U []) t x = sol.velocity (t,x)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (rate []) t x =
        sol.kinematics.Dξ (t,x)-γ (t,x) • sol.kinematics.ξ (t,x) ∧
        S.symm (disp []) t x = sol.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm U m ≤ bound ∧
      labelTimeSobolevNorm rate m ≤ (2:ℝ)^m*(bound+Fmat Brate*((T/Real.pi)*bound)) ∧
      labelTimeSobolevNorm disp m ≤ (T/Real.pi)*bound := by
  obtain ⟨d₀,hLabel⟩ := OrdinaryJacobiSolution.exists_fixedPiolaLabelL2_of_physicalDoubleSourceC1 b a hb
  obtain ⟨C,K,hC,hK,hSources⟩ := exists_fixed_piolaSources_L2_of_C1
  obtain ⟨Kread,hKread,hFixed⟩ := exists_piolaFixedCoefficientSlab_of_spatialSlices
  refine ⟨d₀,C,K,Kread,hC,hK,hKread,?_⟩
  intro T P aₚ k κ Cv Cβ Jmax hT hP ha hk hκ hCv hCβ hJmax hCvP hκP hJmaxP hTp m hm hmb
    Φ v X Y I τ S O hXm hYm hX hY hv hXs hvs dx dy Jx Jy Lx Ly hdx hdy hJx hJy
    Geom hGX hGY ρ β βseed F sol hρs hβs hρ hβ hPres hWm hWp hw γ hCurv flow mass
    hInv hInvCap Kop B hKop hKv hB hBdr hPon hκm M Av Dr Read hMm hAv hAvmax hVel
    Nsrc Nmat Nread hNs hNm hNmP hNr hSrc hMat hRead A hA hRate
    c₀ Brate hc₀ hρLow hBrate hRatecap G₀ G₁ hTwo U₀ U₁ hU₀ hU₁ hU₀r hU₁r Fflow Fmat Csrc Cread H bound
  have hx (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (Φ t : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ (Φ t : Space → Space) x).det :=
    ⟨(hGX t ht).1,fun x => hdx.trans_le ((hGX t ht).2.1 x)⟩
  have hy (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (Y t : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ (Y t : Space → Space) x).det :=
    ⟨(hGY t ht).1,fun x => hdy.trans_le ((hGY t ht).2.1 x)⟩
  obtain ⟨d₁,d₀',hd₁,hd₀,hd₁r,hd₀r,hD⟩ := hSources hT hm hmb hb Φ v hXm hX hv hXs hvs
    hNs hdx hJx hSrc hGX hy G₀ G₁ U₀ U₁ hU₀ hU₁ hU₀r hU₁r
  obtain ⟨use,hUse⟩ := exists_normalisedSlabL2Equiv hPres hYm
    (fun z _ => Prod.ext rfl ((Φ z.1).symm_apply_apply z.2)) hWm hWp
  obtain ⟨hMs,hDrs,hGram,hDrift,hReadS,hGword,hDword,hReadWord⟩ :=
    piolaFixedCoefficient_spatialWords_of_C1 (T := T) (X := X) (v := v) (ρ := ρ) (β := β)
      hXs hvs hρs hβs hX hv hρ hβ hw
  obtain ⟨Nu,Nj,p,hNu,hNj,hLower,hp,hP,hId,hPN⟩ :=
    hLabel hT hP ha hk hκ hCv hCβ hJmax hCvP hκP hJmaxP hTp hmb sol hw hCurv flow mass hInv hInvCap
      Kop B hKop hKv hB hBdr hPon hκm hMs hDrs hGram hDrift hGword hDword hMm hAv hAvmax
      (use G₀) (use G₁) (hUse G₀) (hUse G₁) hTwo d₁ d₀' hd₁ hd₀ hd₁r hd₀r hNm hNmP hMat
  obtain ⟨Ar,hAr,hArrep,hArcap⟩ := hFixed (show 1 ≤ b by omega) (F := Read) 1 hNr
    (fun t ht => hReadS ⟨t,Ioo_subset_Icc_self ht⟩) hReadWord
    ((ae_timeInterior T).mono fun t ht => hRead ⟨t,Ioo_subset_Icc_self ht⟩)
  have hArcap' (l : List (Fin 3)) (hl : l.length ≤ m) :
      ∀ᵐ y ∂labelSlabMeasure T, ‖Ar (l.map axis) y‖ ≤ 1+Kread*Nread := by
    simpa only [norm_one] using hArcap l (hl.trans hmb)
  obtain ⟨U,Z,hU,hZ,hUr,hZr,hUN,hZN⟩ := sol.exists_fixed_physicalL2_pair_of_piola_C1 hT hm
    (show 4 ≤ b+2 by omega) (show m+2 ≤ b+2 by omega) Φ hPres hWm hWp hw flow mass hNu hNj hLower
    hVel hTwo p hp hP hId Ar hAr (hArrep []) (by positivity) hArcap' hYm hY hdy hJy hGY hx
  obtain ⟨R,hR,hRr,hRN⟩ := sol.exists_fixed_physicalRate_L2 (show 4 ≤ b+2 by omega)
    (show m+2 ≤ b+2 by omega) hc₀ hρLow A hA hBrate hRatecap hRate U Z hU hZ hUr hZr
  have hpN : labelTimeSobolevNorm p m ≤ P^d₀*(Csrc*H) :=
    hPN.trans (mul_le_mul_of_nonneg_left hD (by positivity))
  have hCread : 0 ≤ Cread := by dsimp only [Cread,Fflow,Fmat]; positivity
  have hCompose : Fflow Jy Ly*(Fmat (1+Kread*Nread)*labelTimeSobolevNorm p m) ≤ bound := calc
    _ = Cread*labelTimeSobolevNorm p m :=
      (mul_assoc (Fflow Jy Ly) (Fmat (1+Kread*Nread)) (labelTimeSobolevNorm p m)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpN hCread
  have hZbound : labelTimeSobolevNorm Z m ≤ (T/Real.pi)*bound :=
    hZN.trans (mul_le_mul_of_nonneg_left hCompose (by positivity))
  have hUbound : labelTimeSobolevNorm U m ≤ bound := hUN.trans hCompose
  refine ⟨U,R,Z,hU,hR,hZ,hUr,?_,hUbound,hRN.trans ?_,hZbound⟩
  · filter_upwards [hRr,hZr] with t ht hz
    filter_upwards [ht,hz] with x hr hz
    exact ⟨hr,hz⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hC : 0 ≤ Fmat Brate := by dsimp only [Fmat]; positivity
    exact add_le_add hUbound (mul_le_mul_of_nonneg_left hZbound hC)

end ChaplyginBlowup.Acoustic
