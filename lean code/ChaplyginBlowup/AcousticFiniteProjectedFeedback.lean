import ChaplyginBlowup.AcousticFiniteProjectedSource
import ChaplyginBlowup.AcousticFiniteRawFeedback
import ChaplyginBlowup.AcousticFiniteSoundProjection
import ChaplyginBlowup.AcousticMassRawLeibniz

/-! Build the actual finite feedback in the symmetric acoustic equation
using the same mass projection for all input trajectories. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Identification of a genuine projected acoustic source by its raw
scalar and vector terms and the actual pressure projection. -/
abbrev IsFiniteSymmetricAcousticFeedback {d : ℝ} (hd : 0 < d) (m : ℕ) (a R b : ℝ)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2)
    (Y : List Space → Trace d EnergySpace) (F : List Space → TimeL2 d EnergySpace) : Prop :=
  HasTimeL2SpatialWeakDerivativesTo m F ∧
  ∃ raw : List Space → TimeL2 d EnergySpace,
    (∀ᵐ s ∂timeMeasure d, ∀ᵐ x ∂(volume : Measure Space),
      raw [] s x = rawSymmetricAcousticFeedback a R c v (b+s,x) (traceToLp hd.le (Y []) s x)) ∧
    F [] = acousticProjectedSource Q (raw [])

set_option maxHeartbeats 10500000 in
theorem IsFiniteSymmetricAcousticFeedback.sub {d : ℝ} {hd : 0 < d} {m : ℕ} {a R b : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    {Y Z : List Space → Trace d EnergySpace} {F H : List Space → TimeL2 d EnergySpace}
    (hF : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F)
    (hH : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Z H) :
    IsFiniteSymmetricAcousticFeedback hd m a R b c v Q (Y-Z) (F-H) := by
  obtain ⟨hFw,G,hG,hF₀⟩ := hF
  obtain ⟨hHw,J,hJ,hH₀⟩ := hH
  refine ⟨hFw.sub hHw,G-J,?_,?_⟩
  · have hTrace : traceToLp hd.le ((Y-Z) []) =
        traceToLp hd.le (Y [])-traceToLp hd.le (Z []) := by
      simp only [Pi.sub_apply,map_sub]
    rw [hTrace]
    filter_upwards [Lp.coeFn_sub (G []) (J []),hG,hJ,
      Lp.coeFn_sub (traceToLp hd.le (Y [])) (traceToLp hd.le (Z []))]
      with s hGJ hGs hJs hYZ
    change (G-J) [] s = G [] s-J [] s at hGJ
    change (traceToLp hd.le (Y [])-traceToLp hd.le (Z [])) s =
      traceToLp hd.le (Y []) s-traceToLp hd.le (Z []) s at hYZ
    rw [hGJ,hYZ]
    filter_upwards [hGs,hJs,Lp.coeFn_sub (G [] s) (J [] s),
      Lp.coeFn_sub (traceToLp hd.le (Y []) s) (traceToLp hd.le (Z []) s)]
      with x hGx hJx hA hB
    change (G [] s-J [] s) x = G [] s x-J [] s x at hA
    change (traceToLp hd.le (Y []) s-traceToLp hd.le (Z []) s) x =
      traceToLp hd.le (Y []) s x-traceToLp hd.le (Z []) s x at hB
    rw [hA,hB,hGx,hJx,map_sub]
  · simp only [Pi.sub_apply,hF₀,hH₀,map_sub]

set_option maxHeartbeats 6500000 in
/-- The raw formula identifies all finite derivatives of the projected source. -/
theorem IsFiniteSymmetricAcousticFeedback.eq_at_word {d : ℝ} {hd : 0 < d} {m : ℕ} {a R b : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    {Y : List Space → Trace d EnergySpace} {F H : List Space → TimeL2 d EnergySpace}
    (hF : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F)
    (hH : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y H)
    (l : List Space) (hl : l.length ≤ m) : F l = H l := by
  obtain ⟨hFw,G,hG,hF₀⟩ := hF
  obtain ⟨hHw,J,hJ,hH₀⟩ := hH
  have hGJ : G [] = J [] := by
    apply Lp.ext
    filter_upwards [hG,hJ] with s hs ht
    apply Lp.ext
    filter_upwards [hs,ht] with x hsx htx
    exact hsx.trans htx.symm
  exact hFw.eq_of_base hHw (by rw [hF₀,hH₀,hGJ]) l hl hl

set_option maxHeartbeats 23000000 in
/-- The original finite background yields the actual weighted pressure
feedback with a uniform time L² response on every translated subslab. -/
private theorem exists_acousticFinite_symmetricFeedback_onSubintervals_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 0 < m) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hMode : 5 ≤ m ∨ ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℝ) (_hb : 0 ≤ b) (hd : 0 < d) (_hbd : b+d ≤ T),
      let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
      ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
        (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
        IsTimeMassGradientProjection ρ hρ Q ∧
        (∃ (hρjets : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
            orderedDerivative l (Helmholtz.densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure d)) (D : ℝ),
          HasFiniteMassGradientProjectionControl m cMax⁻¹ hρjets Q D) ∧
        ∀ (Y : List Space → Trace d EnergySpace),
          (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
          ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
          ∃ F : List Space → TimeL2 d EnergySpace,
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F ∧
            ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M := by
  obtain ⟨A,hA,hRaw⟩ := hMode.elim
    (fun h => exists_acousticFinite_rawFeedback_onSubintervals basis (a := a) hR h hc hv G hG hG₀)
    (fun h => exists_acousticFinite_fixedRawFeedback_onSubintervals (a := a) hR m hc hv G h hG₀)
  obtain ⟨B,hB,hQ⟩ := exists_acousticFinite_soundProjectionOnSubintervals hMin hMax hm
    hContinuous hc hLower hUpper hv G hG hG₀
  let D := finiteMassProjectionWordFactor m cMax⁻¹ B
  have hD : 0 ≤ D := by dsimp only [D,finiteMassProjectionWordFactor]; positivity
  let P := acousticProjectedSourceWordFactor D
  have hP : 0 ≤ P := acousticProjectedSourceWordFactor_nonneg hD
  refine ⟨A*P,mul_nonneg hA hP,?_⟩
  intro b d hb hd hbd ρ
  obtain ⟨_,hρ,hρjets,Q,_,hProj,hJets⟩ := hQ b d hb hd hbd
  refine ⟨hρ,Q,hProj,⟨hρjets,D,hJets⟩,?_⟩
  intro Y hY M hM hWord
  obtain ⟨G',hG',hG₀',hGB⟩ := hRaw b d hb hd hbd Y hY hM hWord
  obtain ⟨F,hF,hF₀,hBound⟩ := hJets.exists_projectedSource_jets G' hG'
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) hM) hGB
  refine ⟨F,⟨hF,G',hG₀',hF₀⟩,fun w hw => (hBound w hw).trans_eq ?_⟩
  change P*(Real.sqrt d*A*M) = Real.sqrt d*(A*P)*M
  ring

set_option maxHeartbeats 23000000 in
/-- The original finite background yields the actual weighted pressure
feedback with a uniform time L² response on every translated subslab. -/
theorem exists_acousticFinite_symmetricFeedback_onSubintervals
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 5 ≤ m) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℝ) (_hb : 0 ≤ b) (hd : 0 < d) (_hbd : b+d ≤ T),
      let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
      ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
        (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
        IsTimeMassGradientProjection ρ hρ Q ∧
        (∃ (hρjets : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
            orderedDerivative l (Helmholtz.densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure d)) (D : ℝ),
          HasFiniteMassGradientProjectionControl m cMax⁻¹ hρjets Q D) ∧
        ∀ (Y : List Space → Trace d EnergySpace),
          (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
          ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
          ∃ F : List Space → TimeL2 d EnergySpace,
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F ∧
            ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M := by
  exact exists_acousticFinite_symmetricFeedback_onSubintervals_aux basis (a := a) hR hMin hMax (by omega) hContinuous
    hc hLower hUpper hv G hG hG₀ (Or.inl hm)

set_option maxHeartbeats 23000000 in
/-- The original finite background yields the actual weighted pressure
feedback with a uniform time L² response on every translated subslab. -/
theorem exists_acousticFinite_fixedSymmetricFeedback_onSubintervals
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 0 < m) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℝ) (_hb : 0 ≤ b) (hd : 0 < d) (_hbd : b+d ≤ T),
      let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
      ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
        (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
        IsTimeMassGradientProjection ρ hρ Q ∧
        (∃ (hρjets : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
            orderedDerivative l (Helmholtz.densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure d)) (D : ℝ),
          HasFiniteMassGradientProjectionControl m cMax⁻¹ hρjets Q D) ∧
        ∀ (Y : List Space → Trace d EnergySpace),
          (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
          ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
          ∃ F : List Space → TimeL2 d EnergySpace,
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F ∧
            ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M := by
  exact exists_acousticFinite_symmetricFeedback_onSubintervals_aux basis (a := a) hR hMin hMax hm hContinuous
    hc hLower hUpper hv G (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) hG₀ (Or.inr hG)

end ChaplyginBlowup.Acoustic
