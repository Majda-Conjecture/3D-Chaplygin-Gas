import ChaplyginBlowup.AcousticFiniteShortSlabFromVelocity
import ChaplyginBlowup.AcousticFiniteSlabSolutionAppend

/-! The physical short-time solutions of the manuscript cover the whole
time interval in finitely many steps, with one original source and speed. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem finite_time_steps {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (P : ℝ → Prop)
    (hShort : ∀ d, 0 < d → d ≤ T → d < δ → P d)
    (hNext : ∀ b d, 0 < b → 0 < d → b+d ≤ T → d < δ → P b → P (b+d)) : P T := by
  let d := δ/2
  have hd : 0 < d := div_pos hδ (by norm_num)
  have hδ' : d < δ := by dsimp [d]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  have hN : T ≤ (n:ℝ)*d := ((div_lt_iff₀ hd).mp hn).le
  have hSteps (k : ℕ) : ∀ t, 0 < t → t ≤ T → t ≤ (k:ℝ)*d → P t := by
    induction k with
    | zero =>
        intro t ht _ htk
        simp only [Nat.cast_zero,zero_mul] at htk
        exact (not_lt_of_ge htk ht).elim
    | succ k ih =>
        intro t ht hTt htK
        by_cases hSmall : t ≤ d
        · exact hShort t ht hTt (hSmall.trans_lt hδ')
        have hb : 0 < t-d := sub_pos.mpr (lt_of_not_ge hSmall)
        have htb : t-d ≤ T := (sub_le_self t hd.le).trans hTt
        rw [Nat.cast_succ,add_mul,one_mul] at htK
        have hCount : t-d ≤ (k:ℝ)*d := sub_le_iff_le_add.mpr htK
        have hEnd : (t-d)+d ≤ T := by rwa [sub_add_cancel]
        have hStep := hNext (t-d) d hb hd hEnd hδ' (ih (t-d) hb htb hCount)
        rwa [sub_add_cancel] at hStep
  exact hSteps n T hT le_rfl hN

set_option maxHeartbeats 18500000 in
/-- Construct the actual finite-order four-component acoustic field on
the whole interval from the recovered velocity and original weighted force. -/
private theorem exists_acousticFinite_wholeSlabSolution_of_recoveredVelocity_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 0 < m) {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)))
    (hMode : 5 ≤ m ∨ ((∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t)))) :
    ∃ (S : SymmetricSlabCoefficients T AcousticFibre) (E : List Space → TimeL2 T EnergySpace),
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (z : EnergySpace), (S.lower t z : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun x => v (t,x)) y) (gradient (fun x => c (t,x)) y)
          (velocityJacobian v (t,y)) (z y)) ∧
      HasTimeL2SpatialWeakDerivativesTo m E ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      Nonempty (FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add])) := by
  obtain ⟨δ,S,E,hδ,hPrincipal,hLowerRep,hE,hE₀,hShort⟩ :=
    hMode.elim
      (fun h => exists_acousticFinite_shortSlabSolution_of_recoveredVelocity basis (a := a) (f := f)
        (u := u) (F := F) hT.le hR hMin hMax h hContinuous hc hLower hUpper hv hγ
        G Γ hG hΓ hG₀ hΓ₀ U hU hU₀ J hJ hJ₀)
      (fun h => exists_acousticFinite_fixedShortSlabSolution_of_recoveredVelocity basis (a := a) (f := f)
        (u := u) (F := F) hT hR hMin hMax hm hContinuous hc hLower hUpper hv hγ
        G Γ h.1 h.2 hG₀ hΓ₀ U hU hU₀ J hJ hJ₀)
  have hm₀ : 0 < m := hm
  obtain ⟨_,_,hProjection⟩ := exists_acousticFinite_soundProjectionOnSubintervals hMin hMax hm₀
    hContinuous hc hLower hUpper hv G hG hG₀
  have hStep (b d : ℝ) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T) (hdδ : d < δ)
      (x : List Space → EnergySpace) (hx : HasSpatialWeakDerivativesTo m x) :
      Nonempty (FiniteAcousticSlabSolution S m a R c v E (x []) hb hd hbd) := by
    obtain ⟨hρ,Q,Eₛ,hq,hEs,hEsRep,hSol⟩ := hShort b d hb hd hbd hdδ
    obtain ⟨Y,F₀,F₁,hF₀,hF₀Rep,hF₁,hInit,hW⟩ := hSol x hx
    have hInit₀ : Y.spatialJet [] (leftEndpoint hd.le) = x [] := by
      have he := Y.spatialJet_map_axis [] (Nat.zero_le m)
      change Y.spatialJet [] = _ at he
      rw [he]
      exact hInit (AcousticCoordinateWord.ofList [] (Nat.zero_le m))
    exact ⟨⟨hρ,Q,hq,Eₛ,hEs,hEsRep,Y.spatialJet,Y.hasSpatialWeakDerivatives_spatialJet,hInit₀,
      F₀,hF₀,hF₀Rep,F₁,hF₁,hW⟩⟩
  let P (d : ℝ) := ∀ (hd : 0 < d) (hdT : d ≤ T),
    Nonempty (FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hd (by simpa only [zero_add] using hdT))
  have hBase (d : ℝ) (_hd : 0 < d) (_hdT : d ≤ T) (hdδ : d < δ) : P d := by
    intro hd hdT
    have hx : HasSpatialWeakDerivativesTo m (fun _ => (0 : EnergySpace)) := by
      intro _ _ _ φ
      simp
    exact hStep 0 d le_rfl hd (by simpa only [zero_add] using hdT) hdδ (fun _ => 0) hx
  have hNext (b d : ℝ) (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ T) (hdδ : d < δ) (hB : P b) : P (b+d) := by
    intro hdJoin hJoin
    have hpb : 0+b ≤ T := by rw [zero_add]; exact (le_add_of_nonneg_right hd.le).trans hbd
    have hpbd : (0+b)+d ≤ T := by simpa only [zero_add] using hbd
    obtain ⟨X⟩ := hB hb (by simpa only [zero_add] using hpb)
    let xR (l : List Space) := X.spatialTrace l (rightEndpoint hb.le)
    obtain ⟨Y⟩ := hStep (0+b) d (add_nonneg le_rfl hb.le) hd hpbd hdδ xR
      (X.spatialDerivatives (rightEndpoint hb.le))
    obtain ⟨_,hρ,_,Q,_,hQ,_⟩ := hProjection 0 (b+d) le_rfl hdJoin (by simpa only [zero_add] using hJoin)
    exact FiniteAcousticSlabSolution.exists_append hm₀ le_rfl hb hd hpb hpbd hMin hMax hLower hUpper X Y hρ Q hQ
  exact ⟨S,E,hPrincipal,hLowerRep,hE,hE₀,finite_time_steps hT hδ P hBase hNext hT le_rfl⟩

set_option maxHeartbeats 18500000 in
/-- Construct the actual finite-order four-component acoustic field on
the whole interval from the recovered velocity and original weighted force. -/
theorem exists_acousticFinite_wholeSlabSolution_of_recoveredVelocity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 5 ≤ m) {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ (S : SymmetricSlabCoefficients T AcousticFibre) (E : List Space → TimeL2 T EnergySpace),
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (z : EnergySpace), (S.lower t z : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun x => v (t,x)) y) (gradient (fun x => c (t,x)) y)
          (velocityJacobian v (t,y)) (z y)) ∧
      HasTimeL2SpatialWeakDerivativesTo m E ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      Nonempty (FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add])) := by
  exact exists_acousticFinite_wholeSlabSolution_of_recoveredVelocity_aux basis hT hR hMin hMax (by omega) hContinuous
    hc hLower hUpper hv hγ G Γ hG hΓ hG₀ hΓ₀ U hU hU₀ J hJ hJ₀ (Or.inl hm)

set_option maxHeartbeats 18500000 in
/-- Construct the actual finite-order four-component acoustic field on
the whole interval from the recovered velocity and original weighted force. -/
theorem exists_acousticFinite_fixedWholeSlabSolution_of_recoveredVelocity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin cMax : ℝ} (hT : 0 < T) (hR : 0 < R) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {m : ℕ} (hm : 0 < m) {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ (S : SymmetricSlabCoefficients T AcousticFibre) (E : List Space → TimeL2 T EnergySpace),
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (z : EnergySpace), (S.lower t z : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun x => v (t,x)) y) (gradient (fun x => c (t,x)) y)
          (velocityJacobian v (t,y)) (z y)) ∧
      HasTimeL2SpatialWeakDerivativesTo m E ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      Nonempty (FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add])) := by
  exact exists_acousticFinite_wholeSlabSolution_of_recoveredVelocity_aux basis hT hR hMin hMax hm hContinuous
    hc hLower hUpper hv hγ G Γ (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) (fun t l e hl => hΓ t l e (hl.trans_le (Nat.le_succ _)))
    hG₀ hΓ₀ U hU hU₀ J hJ hJ₀ (Or.inr ⟨hG,hΓ⟩)

end ChaplyginBlowup.Acoustic
