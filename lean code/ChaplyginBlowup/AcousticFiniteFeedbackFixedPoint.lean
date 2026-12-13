import ChaplyginBlowup.AcousticFiniteFeedbackContraction
import ChaplyginBlowup.AcousticFiniteSubintervalResponse
import ChaplyginBlowup.AcousticFiniteTraceSpace
import Mathlib.Topology.MetricSpace.Contracting

/-! Solve the finite symmetric acoustic problem on one short slab by
iterating its actual projected pressure feedback. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 25000000 in
/-- A common exogenous source and initial jet determine a finite continuous
solution of the original projected feedback on a sufficiently short slab. -/
theorem exists_acousticFinite_feedback_fixedPoint {d : ℝ} (hd : 0 < d)
    {m : ℕ} {a R b C K : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients d AcousticFibre}
    {Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    (hResponse : AcousticFiniteLocalStrongResponse hd S
      (fun z => c (b+z.1,z.2)) (fun z => v (b+z.1,z.2)) m K)
    (hProduce : ∀ (Y : List Space → Trace d EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
      ∃ F : List Space → TimeL2 d EnergySpace,
        IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M)
    (hShort : d*((Fintype.card (AcousticCoordinateWord m) : ℝ)*C)*Real.exp (K*d) < 1/2)
    (x : List Space → EnergySpace) (hx : HasSpatialWeakDerivativesTo m x)
    (F₀ : List Space → TimeL2 d EnergySpace) (hF₀ : HasTimeL2SpatialWeakDerivativesTo m F₀) :
    ∃ (Y : FiniteAcousticTraceSpace d m) (F : List Space → TimeL2 d EnergySpace),
      IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F ∧
      (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
      S.IsWeakEvolution ⊤ (x []) ((F₀+F) []) (traceToLp hd.le (Y.spatialJet [])) := by
  classical
  let W := AcousticCoordinateWord m
  let E := W → Trace d EnergySpace
  let X := FiniteAcousticTraceSpace d m
  let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
  have hEach (Y : X) : ∃ (U : X) (F : List Space → TimeL2 d EnergySpace),
      IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F ∧
      (∀ α, U.1 α (leftEndpoint hd.le) = x α.directions) ∧
      S.IsWeakEvolution ⊤ (x []) ((F₀+F) []) (traceToLp hd.le (U.1 z)) := by
    have hWord (w : List (Fin 3)) (hw : w.length ≤ m) : ‖Y.spatialJet (w.map axis)‖ ≤ ‖(Y.1 : E)‖ := by
      rw [Y.spatialJet_map_axis w hw]
      exact norm_le_pi_norm Y.1 _
    obtain ⟨F,hF,_⟩ := hProduce Y.spatialJet Y.hasSpatialWeakDerivatives_spatialJet (norm_nonneg _) hWord
    obtain ⟨U,_,_,_,hI,hW,hWeak,_⟩ := hResponse x hx (F₀+F) (hF₀.add hF.1)
    exact ⟨⟨U,hW⟩,F,hF,hI,hWeak⟩
  choose Φ Fs hFeedback hInit hEvolution using hEach
  have hContract : ContractingWith (1/2 : ℝ≥0) Φ := by
    refine ⟨by norm_num,(lipschitzWith_iff_dist_le_mul).mpr ?_⟩
    intro Y Z
    let M := ‖(Y.1 : E)-Z.1‖
    have hM : 0 ≤ M := norm_nonneg _
    have hCap (w : List (Fin 3)) (hw : w.length ≤ m) : ‖(Y.spatialJet-Z.spatialJet) (w.map axis)‖ ≤ M := by
      rw [Pi.sub_apply,Y.spatialJet_map_axis w hw,Z.spatialJet_map_axis w hw]
      exact norm_le_pi_norm ((Y.1 : E)-Z.1) _
    change dist ((Φ Y).1 : E) (Φ Z).1 ≤ (1/2:ℝ)*dist (Y.1 : E) Z.1
    rw [dist_eq_norm,dist_eq_norm]
    have hHalf : 0 ≤ (1/2:ℝ)*M := mul_nonneg (by norm_num) hM
    apply (pi_norm_le_iff_of_nonneg hHalf).mpr
    intro α
    change ‖(Φ Y).1 α-(Φ Z).1 α‖ ≤ (1/2:ℝ)*M
    apply (ContinuousMap.norm_le _ hHalf).mpr
    intro t
    change ‖(Φ Y).1 α t-(Φ Z).1 α t‖ ≤ (1/2:ℝ)*M
    exact (finiteAcoustic_feedback_response_difference hd hResponse hProduce
      Y.hasSpatialWeakDerivatives_spatialJet Z.hasSpatialWeakDerivatives_spatialJet
      (hFeedback Y) (hFeedback Z) hF₀ (Φ Y).2 (Φ Z).2
      (hEvolution Y) (hEvolution Z) hM hCap α t).trans
        (mul_le_mul_of_nonneg_right hShort.le hM)
  let Y := ContractingWith.fixedPoint Φ hContract
  have hY : Φ Y = Y := hContract.fixedPoint_isFixedPt.eq
  refine ⟨Y,Fs Y,hFeedback Y,?_,?_⟩
  · simpa only [hY] using hInit Y
  · rw [show Y.spatialJet [] = Y.1 z from Y.spatialJet_map_axis [] (Nat.zero_le m)]
    simpa only [hY] using hEvolution Y

set_option maxHeartbeats 17500000 in
/-- A uniform time step for the physical finite Cauchy problem. The same
mass projection is used for the given raw source and for the unknown
field's feedback on each translated short slab. -/
private theorem exists_acousticFinite_shortSlabSolution_onSubintervals_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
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
    ∃ (δ : ℝ) (S : SymmetricSlabCoefficients T AcousticFibre), 0 < δ ∧
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (u : EnergySpace), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (u y)) ∧
      ∀ (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T), d < δ →
        let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
        ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
          (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
          IsTimeMassGradientProjection ρ hρ Q ∧
          ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
          ∀ (raw₀ : List Space → TimeL2 d EnergySpace), HasTimeL2SpatialWeakDerivativesTo m raw₀ →
          ∃ (Y : FiniteAcousticTraceSpace d m) (F₀ F : List Space → TimeL2 d EnergySpace),
            HasTimeL2SpatialWeakDerivativesTo m F₀ ∧ F₀ [] = acousticProjectedSource Q (raw₀ []) ∧
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F ∧
            (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
            (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ (x []) ((F₀+F) [])
              (traceToLp hd.le (Y.spatialJet [])) := by
  classical
  obtain ⟨S,hPrincipal,hSLower,K,_,hResponse⟩ := hMode.elim
    (fun h => exists_acousticFinite_physicalSubintervalResponse basis hT h G hc hv hG hG₀)
    (fun h => exists_acousticFinite_fixedSubintervalResponse hT m G hc hv h hG₀)
  obtain ⟨C,_,hFeedback⟩ := hMode.elim
    (fun h => exists_acousticFinite_symmetricFeedback_onSubintervals basis (a := a)
      hR hMin hMax h hContinuous hc hLower hUpper hv G hG hG₀)
    (fun h => exists_acousticFinite_fixedSymmetricFeedback_onSubintervals basis (a := a)
      hR hMin hMax hm hContinuous hc hLower hUpper hv G h hG₀)
  obtain ⟨δ,hδ,hShort⟩ := exists_acousticFinite_contraction_step
    ((Fintype.card (AcousticCoordinateWord m) : ℝ)*C) K
  refine ⟨δ,S,hδ,hPrincipal,hSLower,?_⟩
  intro b d hb hd hbd hdδ ρ
  obtain ⟨hρ,Q,hProj,⟨_,_,hJets⟩,hProduce⟩ := hFeedback b d hb hd hbd
  refine ⟨hρ,Q,hProj,?_⟩
  intro x hx raw hRaw
  let W := AcousticCoordinateWord m
  let M := ∑ α : W, ‖raw α.directions‖
  have hM : 0 ≤ M := Finset.sum_nonneg (f := fun α : W => ‖raw α.directions‖) fun _ _ => norm_nonneg _
  have hCap (w : List (Fin 3)) (hw : w.length ≤ m) : ‖raw (w.map axis)‖ ≤ M := by
    rw [← AcousticCoordinateWord.directions_ofList w hw]
    exact Finset.single_le_sum (f := fun α : W => ‖raw α.directions‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (AcousticCoordinateWord.ofList w hw))
  obtain ⟨F₀,hF₀,hFbase,_⟩ := hJets.exists_projectedSource_jets raw hRaw hM hCap
  obtain ⟨Y,F,hF,hInit,hWeak⟩ := exists_acousticFinite_feedback_fixedPoint hd (hResponse b d hb hd hbd)
    hProduce (hShort d hd hdδ) x hx F₀ hF₀
  exact ⟨Y,F₀,F,hF₀,hFbase,hF,hInit,hWeak⟩

set_option maxHeartbeats 17500000 in
/-- A uniform time step for the physical finite Cauchy problem. The same
mass projection is used for the given raw source and for the unknown
field's feedback on each translated short slab. -/
theorem exists_acousticFinite_shortSlabSolution_onSubintervals
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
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
    ∃ (δ : ℝ) (S : SymmetricSlabCoefficients T AcousticFibre), 0 < δ ∧
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (u : EnergySpace), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (u y)) ∧
      ∀ (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T), d < δ →
        let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
        ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
          (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
          IsTimeMassGradientProjection ρ hρ Q ∧
          ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
          ∀ (raw₀ : List Space → TimeL2 d EnergySpace), HasTimeL2SpatialWeakDerivativesTo m raw₀ →
          ∃ (Y : FiniteAcousticTraceSpace d m) (F₀ F : List Space → TimeL2 d EnergySpace),
            HasTimeL2SpatialWeakDerivativesTo m F₀ ∧ F₀ [] = acousticProjectedSource Q (raw₀ []) ∧
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F ∧
            (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
            (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ (x []) ((F₀+F) [])
              (traceToLp hd.le (Y.spatialJet [])) := by
  exact exists_acousticFinite_shortSlabSolution_onSubintervals_aux basis (a := a) hT hR hMin hMax (by omega) hContinuous
    hc hLower hUpper hv G hG hG₀ (Or.inl hm)

set_option maxHeartbeats 17500000 in
/-- A uniform time step for the physical finite Cauchy problem. The same
mass projection is used for the given raw source and for the unknown
field's feedback on each translated short slab. -/
theorem exists_acousticFinite_fixedShortSlabSolution_onSubintervals
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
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
    ∃ (δ : ℝ) (S : SymmetricSlabCoefficients T AcousticFibre), 0 < δ ∧
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (u : EnergySpace), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (u y)) ∧
      ∀ (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T), d < δ →
        let ρ (s : ℝ) (x : Space) := (c (b+(projIcc 0 d hd.le s : ℝ),x))⁻¹
        ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
          (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
          IsTimeMassGradientProjection ρ hρ Q ∧
          ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
          ∀ (raw₀ : List Space → TimeL2 d EnergySpace), HasTimeL2SpatialWeakDerivativesTo m raw₀ →
          ∃ (Y : FiniteAcousticTraceSpace d m) (F₀ F : List Space → TimeL2 d EnergySpace),
            HasTimeL2SpatialWeakDerivativesTo m F₀ ∧ F₀ [] = acousticProjectedSource Q (raw₀ []) ∧
            IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y.spatialJet F ∧
            (∀ α, Y.1 α (leftEndpoint hd.le) = x α.directions) ∧
            (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ (x []) ((F₀+F) [])
              (traceToLp hd.le (Y.spatialJet [])) := by
  exact exists_acousticFinite_shortSlabSolution_onSubintervals_aux basis (a := a) hT hR hMin hMax hm hContinuous
    hc hLower hUpper hv G (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) hG₀ (Or.inr hG)

end ChaplyginBlowup.Acoustic
