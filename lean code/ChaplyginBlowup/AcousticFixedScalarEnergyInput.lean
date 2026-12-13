import ChaplyginBlowup.AcousticFixedScalarExogenousBudget
import ChaplyginBlowup.AcousticFixedMassSourceBudget
import ChaplyginBlowup.AcousticFixedPhysicalExogenous
import ChaplyginBlowup.AcousticMassBalanceL2

/-! The two scalar budgets of (3.65) for the original weighted drive. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 27000000 in
/-- Starting from the original weighted mass balance, construct its
inhomogeneous and lower commutator inputs on the same ordered sound
field. The symmetric external source uses the given recovered velocity
and original weighted forcing in both components. -/
theorem exists_original_fixedAcousticScalarEnergyInput
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ dExt dComm : ℕ,
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 → ∀ {n : ℕ}, n < b →
    ∀ {c f f' : SpaceTime → ℝ} {v u F K : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' K),
    let m := n+1
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let S := weightedScalarBase a R c f u
    let G₀ (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ContinuousOn γ (Ioo 0 T ×ˢ (univ : Set Space)) →
    ∀ (B W : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (U : List Space → Trace T SpatialL2) (V : List Space → Variables ℝ)
      (J : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun l => B l s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun l => W l s)) → W [] = Y.energyTrace → V [] = Y.state →
    (∀ l (s : I), (fun x => (V l).kineticPair (s,x)) =ᵐ[volume] W l s) →
    (∀ s, HasSpatialWeakDerivativesTo m (fun l => U l s)) → HasTimeL2SpatialWeakDerivativesTo m J →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
      (fun z => S z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) →
    let Rw (j : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^j*(3:ℝ)^(j+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^j*(2:ℝ)^((j+1)^2)))*
      ‖acousticVectorInsert‖
    let H (j : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J j+
      Rw j*(Real.sqrt T*‖spatialSobolevTraceSize U j‖)
    let Cext := ((2:ℝ)^m*(3:ℝ)^(m+1))*((‖ContinuousLinearMap.mul ℝ ℝ‖*P^dExt)*H m)
    let Ccomm := (2:ℝ)^m*P^dComm*‖timeSpatialWordControl (fun j => traceToLp hT.le (W j)) n‖
    ∃ (D : List Space → TimeL2 T EnergySpace) (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
      (G : List Space → SpaceTime → ℝ),
      HasTimeL2SpatialWeakDerivativesTo m D ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), D [] t x =
        energyPairMap (c (t,x)^2*S (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      HasTimeL2SpatialWeakDerivativesTo m X ∧ G [] = G₀ ∧
      WeakBalanceOn (Ioo 0 T) (V []).p
        (fun z => vectorFlux (c z) (v z) ((V []).q z) ((V []).p z)) (G []) ∧
      (∀ l, MemLp (G l) 2 μ) ∧
      (∀ l d, l.length < m → IsSlabWeakSpatialDerivative (Ioo 0 T) d (G l) (G (d::l))) ∧
      ∀ w : List (Fin 3), w.length = m →
        let l := w.map axis
        ‖X l‖ ≤ Cext ∧ ∃ (B₁ : ℝ → HilbertSpatialL2 ℝ) (g : TimeL2 T ℝ),
          (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
            weightedScalarOperator a R c γ v (t,x) ((V l).p (t,x),(V l).q (t,x))+B₁ t x) ∧
          (∀ᵐ t ∂τ, ‖B₁ t‖ ≤ ‖g t‖) ∧ ‖g‖ ≤ Ccomm := by
  obtain ⟨dComm,hMass⟩ := exists_originalWeightedMassSource_with_fixed_timeBudget basis b a₀
  obtain ⟨dExt,hExt⟩ := exists_originalScalarExogenous_fixed_wordBound b a₀
  refine ⟨dExt,dComm,?_⟩
  intro T a R P hT hR hP ha n hn c f f' v u F K Y m I τ μ γ S G₀ hRange hc hv hγ hγ₀
    B W Γ E U V J hB hΓ hB₀ hΓ₀ hLow hW hW₀ hV₀ hRep hU hJ hU₀ hJ₀ hBal Rw H Cext Ccomm
  have hm : m ≤ b := Nat.succ_le_of_lt hn
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hB' (s : I) : HasSpatialWeakDerivativesTo (m+3) (fun j => B j s) :=
    fun j e hj => hB s j e (by omega)
  have hΓ' (s : I) : HasSpatialWeakDerivativesTo (m+2) (fun j => Γ j s) :=
    fun j e hj => hΓ s j e (by omega)
  have hC (s : I) (x : Space) : c (s,x) ≠ 0 :=
    ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange s x).1).ne'
  obtain ⟨D,hD,hD₀⟩ := exists_weightedAcousticExogenous_fixedSpatialJets
    (a := a) (R := R) (f := f) (u := u) (F := F) hT hR₀ m hc hC hv hγ B Γ hB' hΓ' hB₀ hΓ₀
    U hU hU₀ J hJ hJ₀
  have hDscalar := hD₀.mono fun _ ht => ht.mono fun _ hx => congrArg (fun y : AcousticFibre => y.fst) hx
  obtain ⟨hMem₁,hMem₂⟩ := Y.weightedMassSources_memLp_of_balance (a := a) (R := R) (f := f) (u := u)
    hγ₀ hγ Γ (fun s l d hl => hΓ s l d (by omega)) hΓ₀ hBal
  obtain ⟨M,X,G,hM,hX,hG₀,hGm,hGd,hProduct,hWords⟩ := hMass (a := a) (R := R) (f := f) (u := u)
    hT hR hP ha hn Y hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLow W V hW hW₀ hRep
    D hD hDscalar hMem₁ hMem₂ hBal
  have hXBounds := hExt (a := a) (R := R) (f := f) (u := u) hT hR₀ hP hm hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLow
    J U hJ hU (hJ₀.mono fun _ ht => ht.mono fun _ hx => congrArg (fun y : AcousticFibre => y.fst) hx) hU₀
    D X M hX (fun s y => by
      simpa only [orderedDerivative,smul_apply,id_apply,smul_eq_mul] using hM [] (by simp) s y)
    (hProduct [] (by simp)) hDscalar
  refine ⟨D,X,G,hD,hD₀,hX,hG₀,?_,hGm,hGd,?_⟩
  · rw [hV₀,hG₀]
    exact Y.mass_equation
  · intro w hw l
    have hBd := hXBounds w hw.le
    obtain ⟨B₁,g,hG,hS,hNorm⟩ := hWords w hw
    refine ⟨?_,B₁,g,hG,hS,hNorm.le⟩
    rw [hw] at hBd
    exact hBd

end ChaplyginBlowup.Acoustic
