import ChaplyginBlowup.AcousticFiniteMassSource
import ChaplyginBlowup.AcousticFiniteFeedbackTimeBudget
import ChaplyginBlowup.AcousticScalarRemainderTimeReadout

/-! The actual scalar right-hand side and its commutator budget, read
from one original acoustic trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 24000000 in
/-- Read the differentiated original scalar source with its full physical
feedback and an L² time bound for the actual lower commutator. The bound
uses the same acoustic trace at orders `b` and `m-1`. -/
theorem exists_originalWeightedMassSource_with_timeBudget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 0 < R → 2 ≤ P → ∀ {b m : ℕ}, 4 ≤ b → b < m →
    ∀ {c f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' J),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let F (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let S := weightedScalarBase a R c f u
    let H (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t)) →
    (∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    ∀ (U : List Space → Trace T EnergySpace) (V : List Space → Variables ℝ),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) → U [] = Y.energyTrace →
    (∀ l (t : I), (fun x => (V l).kineticPair (t,x)) =ᵐ[volume] U l t) →
    ∀ (D : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m D →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (D [] t x).fst = c (t,x)^2*S (t,x)) →
    MemLp F 2 (slabVolume T) → MemLp H 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) Y.state.p (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) H →
    let A (j : ℕ) := C₀*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*
      ((3:ℝ)^(j+1)*weightedInverseBackgroundSobolevNorm j B Γ E)
    let K := ‖staticScalarFeedbackMap‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
    let W (l : List Space) := traceToLp hT.le (U l)
    let L (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    ∃ (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ))
      (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (M l t z : Space → ℝ) =ᵐ[volume] fun x => orderedDerivative l (L t) x (z x)) ∧
      HasTimeL2SpatialWeakDerivativesTo m X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < m → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l : List Space, l.length ≤ m → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        X l t = orderedJetProduct (fun j => M j s) (fun j => (acousticScalarL2.compLpL 2 τ (D j)) t) l) ∧
      ∀ w : List (Fin 3), w.length = m →
        let l := w.map axis
        ∃ (S : ℝ → HilbertSpatialL2 ℝ) (g : TimeL2 T ℝ),
          (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
            weightedScalarOperator a R c γ v (t,x) ((V l).p (t,x),(V l).q (t,x))+S t x) ∧
          (∀ᵐ t ∂τ, ‖S t‖ ≤ ‖g t‖) ∧
          ‖g‖ ≤ (2:ℝ)^m*C₁*A m*‖timeSpatialWordControl W b‖+
            (2:ℝ)^m*(C₁*A b+K)*‖timeSpatialWordControl W (m-1)‖ := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hTime⟩ := exists_physicalFeedbackCommutator_timeControl_of_finite_background basis
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T a R P hT hR hP b m hb hbm c f f' v u J Y I τ γ F S H hRange hc hv hγ
    B Γ E hB hΓ hB₀ hΓ₀ U V hU hU₀ hRep D hD hD₀ hF hH hEq A K W L
  have hMin : 0 < P⁻¹ := inv_pos.mpr (zero_lt_two.trans_le hP)
  have hLo (t : I) (x : Space) : P⁻¹ ≤ c (t,x) := (hRange t x).1
  obtain ⟨M,N,X,G,hM,hN,hX,hG₀,hGL,hGd,hXS,hGS⟩ :=
    Y.exists_finite_weightedMassSource_spatialJets (a := a) (R := R) (f := f) (u := u)
      basis hR hMin (by omega : 5 ≤ m) hc hv hLo B hB hB₀ U hU hU₀ D hD hγ Γ
      (fun t l e hl => hΓ t l e (by omega)) hΓ₀ hD₀ hF hH hEq
  obtain ⟨_,_,hQ₀,_⟩ := weightedScalar_coefficients_of_finite_background (a := a) hR hMin m hc hv hLo B hB hB₀
  let Q (s : I) (x : Space) := weightedKineticScalarFeedback a R c γ v (s,x)
  have hQ (s : I) : ContDiff ℝ ∞ (Q s) := weightedKineticScalarFeedback_contDiff_slice (hQ₀ s) (hγ s)
  refine ⟨M,X,G,hM,hX,hG₀,hGL,hGd,hXS,?_⟩
  intro w hw l
  have h' : b < w.length := hw.symm ▸ hbm
  obtain ⟨hL,g,hg,hNorm⟩ := hTime (a := a) hR hP w b hb h' c γ v hRange hc hv hγ B Γ E
    (fun t j e hj => hB t j e (by omega)) (fun t j e hj => hΓ t j e (by omega)) hB₀ hΓ₀
    staticScalarFeedbackMap Q hQ (fun _ => Or.inr (Or.inl ⟨rfl,rfl⟩)) U
    (fun t j e hj => hU t j e (by omega)) hT.le
  obtain ⟨S,hS,hSrc⟩ := exists_scalarRemainder_timeReadout_of_finiteSource (a := a) (R := R) (γ := γ)
    hT.le U V w N X G g hQ₀ hγ (fun j hj => hN j (hj.trans hw.le)) (hRep l) (hGS w hw.le) hL hg
  exact ⟨S,g,hSrc,hS,by simpa only [hw] using hNorm⟩

end ChaplyginBlowup.Acoustic
