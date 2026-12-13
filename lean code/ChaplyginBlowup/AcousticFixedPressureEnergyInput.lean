import ChaplyginBlowup.AcousticPressureLeadingTimeSources
import ChaplyginBlowup.AcousticPressureRemainderSliceBudget
import ChaplyginBlowup.AcousticFinitePressureEnergySource
import ChaplyginBlowup.AcousticFixedFeedbackTimeBudget
import ChaplyginBlowup.AcousticPressureFixedFeedbackCap
import ChaplyginBlowup.AcousticFiniteLowCoefficientPolynomialBounds

/-! The pressure input of (3.65) on the original ordered acoustic field. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 49000000 in
/-- Bound the actual differentiated pressure remainder at a fixed step.
The commutators use the finite background and one fewer derivative of the
kinetic trace. The density term is the same pressure projection as in the
original undifferentiated equation. -/
theorem exists_original_fixedAcousticPressureEnergyInput
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d dComm : ℕ,
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 → ∀ {n : ℕ}, n < b →
    ∀ {c γ f : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f J),
    let m := n+1
    ∀ {hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)}
      {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (fun x => (c (z.1,x))⁻¹)) z.2) ∞ (labelSlabMeasure T)}
      {H : spaceFirstL2 T}
      (D : AcousticFinitePressureSpatialData T m κ (fun t x => (c (t,x))⁻¹) hρ A Y.source H),
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let I := Icc (0:ℝ) T
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ (s : I) x, (P^a₀)⁻¹ ≤ c (s,x)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B W : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (U : List Space → Trace T SpatialL2) (V : List Space → Variables ℝ)
      (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) → W [] = Y.energyTrace →
    (∀ j (s : I), (fun x => (V j).kineticPair (s,x)) =ᵐ[volume] W j s) →
    (∀ j, MemLp (V j).kineticPair 2 μ) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (X [] t x).snd = conjugatingWeight a R x • F (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) →
    ∀ (hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => ((c (z.1,x))⁻¹)⁻¹) z.2)
      ∞ (labelSlabMeasure T)),
    let U₁ (j : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U j)
    let S (Z : List Space → Trace T EnergySpace) :=
      (2:ℝ)^m*P^dComm*‖timeSpatialWordControl (fun j => traceToLp hT.le (Z j)) n‖
    let V₀ := (3*P^d+P^d*(|a|/(2*R)))*(Real.sqrt T*‖spatialSobolevTraceSize U m‖)
    ∀ w : List (Fin 3), w.length = m →
    let l := w.map axis
    let C := spatialWeakCommutator (piolaSlabMultiplierTo m A) (fun j => D.raw j-D.gradient j) l
    let K := extendTime (Ioo (0:ℝ) T) (fun z => -(velocitySkew v z) ((V l).q z))
    let L (z : SpaceTime) := conjugatingPressureSource (c z) ((V l).p z) (v z) ((V l).q z)
      (conjugatingLogGradient a R z.2)
    ∃ (J₁ : SlabFields T) (Z : SpaceTime → Space),
      IsMassSource τ (fun t x => (c (t,x))⁻¹) (J₁ : SpaceTime → Space) (D.potential l) ∧
      MemLp Z 2 μ ∧ (J₁ : SpaceTime → Space) =ᵐ[μ] K+L+Z ∧
      ordinaryNorm τ Z ≤ ENNReal.ofReal (Real.sqrt T*
        (‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m+V₀+
          ‖spaceFirstSlabMultiplier hInv C‖+S W+S U₁)) := by
  obtain ⟨d,_,hLow⟩ := exists_finiteLowCoefficient_polynomial_bounds b a₀
  obtain ⟨dComm,hComm⟩ := exists_physicalAcousticFeedback_fixed_polynomial_cap basis b a₀
  refine ⟨d,dComm,?_⟩
  intro T a R P κ hT hR hP ha n hn c γ f v u F J Y m hρ A H D τ μ I hRange hLower hc hv hγ
    B W Γ E U V X hB hΓ hB₀ hΓ₀ hBLo hW hW₀ hRep hV hU hu hX hX₀ hRaw hInv U₁ S V₀ w hw l C K L
  have hm : m ≤ b := Nat.succ_le_of_lt hn
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hB' (s : I) : HasSpatialWeakDerivativesTo (m+3) (fun j => B j s) :=
    fun j e hj => hB s j e (by omega)
  have hΓ' (s : I) : HasSpatialWeakDerivativesTo (m+2) (fun j => Γ j s) :=
    fun j e hj => hΓ s j e (by omega)
  let p := projIcc 0 T hT.le
  let Q (s : I) (x : Space) := weightedKineticPressureFeedback a R c v (s,x)
  let N (s : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (s,x)
  let Cq (t : ℝ) := acousticFeedbackCommutatorWord (Q (p t)) (fun j => W j (p t)) w
  let Cu (t : ℝ) := acousticFeedbackCommutatorWord (N (p t)) (fun j => U₁ j (p t)) w
  have hl : l.length ≤ m := by simp [l, hw]
  have hU₁ (s : I) : HasSpatialWeakDerivativesTo m (fun j => U₁ j s) := by
    intro j e hj
    exact IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) (hU s j e hj)
      (energyPairMap.comp (inr ℝ ℝ Space))
  obtain ⟨⟨hN,hNj⟩,⟨hQ,hQj⟩⟩ := pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR₀ m hv hc hγ B Γ hB' hΓ' hB₀ hΓ₀
  let Cap := P^dComm
  have hCap : 0 ≤ Cap := pow_nonneg (zero_le_two.trans hP) _
  have hWords := hComm (a := a) hR hP ha c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hBLo
  obtain ⟨hMq,gq,hgq,hgqN⟩ := exists_acousticFeedbackCommutator_fixed_timeControl hT.le
    w hw.le Q hQ hQj hCap
    (fun t j _ hj x => hWords staticPressureFeedbackMap Q hQ (fun _ => Or.inl ⟨rfl,rfl⟩)
      t j (hj.trans hm) x) W
  obtain ⟨hMu,gu,hgu,hguN⟩ := exists_acousticFeedbackCommutator_fixed_timeControl hT.le
    w hw.le N hN hNj hCap
    (fun t j _ hj x => hWords staticScalarFeedbackMap N hN (fun _ => Or.inr (Or.inr ⟨rfl,rfl⟩))
      t j (hj.trans hm) x) U₁
  obtain ⟨F₁,hF₁,hF₁b⟩ := exists_pressureForce_timeSource X w hw.le
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hD₀ : 0 ≤ P^d := pow_nonneg hP₀ d
  have hCoeff := hLow hP B Γ E (fun s j e hj => hB s j e (by omega))
    (fun s j e hj => hΓ s j e (by omega)) hB₀ hΓ₀ hv
    (fun s => (hγ s).continuous) hBLo hLower
  obtain ⟨F₂,hF₂,hF₂b⟩ := exists_pressureVelocity_timeSource (a := a) (c := c) hT.le hR₀ U hU
    hD₀ hD₀ hD₀ (fun s x => ⟨(hCoeff s x).1,(hCoeff s x).2.1,(hCoeff s x).2.2.1⟩)
    w hw.le hN (fun j hj => hNj j (hj.trans (Nat.zero_le m)))
  have hPos : ∀ᵐ z ∂labelSlabMeasure T, (c z)⁻¹ ≠ 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)] with z hz
    exact inv_ne_zero (((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le
      (hRange ⟨z.1,Ioo_subset_Icc_self hz⟩ z.2).1).ne')
  obtain ⟨J₁,Z,hJ,hZ,hJZ,hZRep⟩ := D.exists_orderedMassSource_for_energy hT.le hPos hInv
    (fun j hj => hQj j (hj.trans (Nat.zero_le m))) l hl (V l) (hV l)
  have hRawl := D.raw_eq_fixed_ordered_physicalFeedbacks hT hR₀ Y hc hv hγ B Γ hB' hΓ' hB₀ hΓ₀
    U W hU hW hW₀ X hX hX₀ hu hRaw w hw.le
  let D₁ := spaceFirstSlabMultiplier hInv C
  let F₃ := (slabSpatialSlices T).symm D₁
  let Fsum := F₁+F₂+F₃
  have hSum : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      Z (t,x) = Fsum t x+((Cq t x).snd+(Cu t x).snd) := by
    filter_upwards [hZRep,hRawl,hF₁,hF₂,spaceFirstSlabMultiplier_slices_ae hInv C,
      Lp.coeFn_add (F₁+F₂) F₃,Lp.coeFn_add F₁ F₂,ae_timeInterior T]
      with t hz hraw h₁ h₂ h₃ hAdd hAdd' ht
    let s := p t
    have hs : (s:ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have hK : ∀ x : Space, K (t,x) = -(velocitySkew v (t,x)) ((V l).q (t,x)) := fun x =>
      Set.indicator_of_mem (show (t,x) ∈ Prod.fst ⁻¹' Ioo (0:ℝ) T from ht) _
    change Fsum t = (F₁+F₂) t+F₃ t at hAdd
    change (F₁+F₂) t = F₁ t+F₂ t at hAdd'
    rw [hAdd,hAdd']
    filter_upwards [hz,hraw,h₁,h₂,h₃,hRep l s,Lp.coeFn_add (F₁ t) (F₂ t),
      Lp.coeFn_add (F₁ t+F₂ t) (F₃ t)] with x hz' hr' h₁x h₂x h₃x hWrep ha' ha
    have hPair : ((W l s x).fst,(W l s x).snd) = ((V l).p (t,x),(V l).q (t,x)) := by
      change (V l).kineticPair (s,x) = W l s x at hWrep
      rw [← hWrep]
      change ((V l).p (s,x),(V l).q (s,x)) = _
      rw [hs]
    have hp' := congrArg Prod.fst hPair
    have hq' := congrArg Prod.snd hPair
    change (W l s x).fst = (V l).p (t,x) at hp'
    change (W l s x).snd = (V l).q (t,x) at hq'
    change Z (t,x) = (slabSpatialSlices T).symm (D.raw l) t x+
      c (t,x) • (slabSpatialSlices T).symm C t x-(K (t,x)+L (t,x)) at hz'
    change F₃ t x = ((c (t,x))⁻¹)⁻¹ • (slabSpatialSlices T).symm C t x at h₃x
    change (F₁ t+F₂ t) x = F₁ t x+F₂ t x at ha'
    change (F₁ t+F₂ t+F₃ t) x = (F₁ t+F₂ t) x+F₃ t x at ha
    rw [inv_inv] at h₃x
    rw [hz',hr',hp',hq',hK,ha,ha',h₁x,h₂x,h₃x]
    change _+(-(velocitySkew v (t,x)) ((V l).q (t,x))+L (t,x))+_+_+_-
      (-(velocitySkew v (t,x)) ((V l).q (t,x))+L (t,x)) = _
    abel
  have hGq : ∀ᵐ t ∂τ, MemLp (Cq t) 2 (volume : Measure Space) ∧ lpNorm (Cq t) 2 volume ≤ ‖gq t‖ :=
    hgq.mono fun t ht => ⟨hMq (p t),ht⟩
  have hGu : ∀ᵐ t ∂τ, MemLp (Cu t) 2 (volume : Measure Space) ∧ lpNorm (Cu t) 2 volume ≤ ‖gu t‖ :=
    hgu.mono fun t ht => ⟨hMu (p t),ht⟩
  have hOrd := ordinaryNorm_pressureRemainder_le_of_feedback_slices hT.le Z Fsum gq gu Cq Cu hZ hSum hGq hGu
  have hDen : ‖F₃‖ = ‖D₁‖ := (slabSpatialSlices T).symm.norm_map D₁
  have hV₀ : ‖F₂‖ ≤ V₀ := hF₂b.trans_eq (by dsimp only [V₀]; ring)
  have hMain : ‖Fsum‖ ≤ ‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m+V₀+‖D₁‖ := by
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hF₁b hV₀)) hDen.le)
  have hbq : ‖gq‖ ≤ S W := (by simpa only [Cap,hw,S] using hgqN.le)
  have hbu : ‖gu‖ ≤ S U₁ := (by simpa only [Cap,hw,S] using hguN.le)
  exact ⟨J₁,Z,hJ,hZ,hJZ,hOrd.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hMain hbq) hbu) (Real.sqrt_nonneg _)))⟩

end ChaplyginBlowup.Acoustic
