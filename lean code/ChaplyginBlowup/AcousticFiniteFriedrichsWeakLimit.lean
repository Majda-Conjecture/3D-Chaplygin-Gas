import ChaplyginBlowup.AcousticFiniteRegularisedEnergy
import ChaplyginBlowup.HilbertFiniteWeakCluster
import ChaplyginBlowup.SlabOperatorCalculus
import ChaplyginBlowup.TimeHilbertContinuous
import ChaplyginBlowup.TimeSpatialJetMeasurability
import ChaplyginBlowup.TimeSpatialMollifierWeakLimit
import ChaplyginBlowup.TimeSpatialWeakDerivativeClosed

/-! Weak compactness for the finite derivatives of a Friedrichs family and
of its actual local acoustic lower term, taken along a common filter. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 4500000 in
/-- A uniform bound on the actual lower jets of the smoothed fields.
The finite mixed product estimate supplies their bound from the field
words, even at the top order. -/
theorem exists_acousticFriedrichs_lower_word_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ}
    (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y))
    (J : ℕ → List Space → ℝ → EnergySpace) (V : ℕ → Icc (0:ℝ) T → List Space → EnergySpace)
    (hJw : ∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t))
    (hVw : ∀ n t, HasSpatialWeakDerivativesTo m (V n t))
    (hV₀ : ∀ n (t : Icc (0:ℝ) T), V n t [] = S.lower t (spatialMollifier n (J n [] t)))
    {C : ℝ} (hC : 0 ≤ C) (hJB : ∀ n (t : Icc (0:ℝ) T) (a : AcousticCoordinateWord m), ‖J n a.directions t‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m →
      ‖V n t (w.map axis)‖ ≤ B := by
  obtain ⟨k,hk,hLowerBound⟩ := exists_physicalAcousticLower_slice_words_of_background basis
  let N := (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize G (m+1)‖)
  let B := (2:ℝ)^m*k*(N*C+N*C)
  refine ⟨B,by dsimp only [B,N]; positivity,?_⟩
  intro n t w hw
  let X (l : List Space) := spatialMollifier n (J n l t)
  have hX : HasSpatialWeakDerivativesTo m X := by
    intro l e hl
    apply (hJw n t l e hl).map_commuting_translation
    intro a u
    exact (spatialTranslationAverage_translate _ _ _ a u).symm
  obtain ⟨Y,hY,hY₀,hYb⟩ := hLowerBound hm le_rfl c v G hc hv hG hG₀ t X hX
  have hEq : V n t [] = Y [] := (hV₀ n t).trans (Lp.ext ((hLower t (X [])).trans hY₀.symm))
  have hWord (ka : ℕ) (hka : ka ≤ m) : spatialWordMaximum X ka ≤ C := by
    unfold spatialWordMaximum
    refine (Finset.sup'_le_iff _ _).mpr ?_
    intro a _
    exact (spatialMollifier_norm_apply_le _ _).trans (hJB n t ⟨⟨ka,Nat.lt_succ_of_le hka⟩,a⟩)
  have hw' : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
  rw [(hVw n t).eq_of_base hY hEq _ hw' hw']
  exact hYb m le_rfl le_rfl hC hC hWord hWord w hw

set_option maxHeartbeats 16000000 in
/-- Pass both the fields and their actual lower terms to a common weak
limit once their finite word bounds have been established. -/
theorem exists_weak_acousticFriedrichs_finiteJets_of_lower_bound
    {T : ℝ} (hT : 0 ≤ T) (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ}
    (J : ℕ → List Space → ℝ → EnergySpace) (V : ℕ → Icc (0:ℝ) T → List Space → EnergySpace)
    (hJc : ∀ n (a : AcousticCoordinateWord m), ContinuousOn (J n a.directions) (Icc 0 T))
    (hJw : ∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t))
    (hVw : ∀ n t, HasSpatialWeakDerivativesTo m (V n t))
    (hV₀ : ∀ n (t : Icc (0:ℝ) T), V n t [] = S.lower t (spatialMollifier n (J n [] t)))
    {C : ℝ} (hC : 0 ≤ C) (hJB : ∀ n (t : Icc (0:ℝ) T) (a : AcousticCoordinateWord m), ‖J n a.directions t‖ ≤ C)
    {B : ℝ} (hB : 0 ≤ B) (hVB : ∀ n (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m →
      ‖V n t (w.map axis)‖ ≤ B) :
    let W := AcousticCoordinateWord m
    let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
    ∃ (V₂ : ℕ → W → TimeL2 T EnergySpace) (l : Filter ℕ) (U D : W → TimeL2 T EnergySpace),
      (∀ n a, (V₂ n a : ℝ → EnergySpace) =ᵐ[timeMeasure T]
        fun t => V n (projIcc 0 T hT t) a.directions) ∧ l.NeBot ∧ l ≤ atTop ∧
      (∀ a φ, Tendsto (fun n => ⟪continuousTimeL2 (hJc n a),φ⟫) l (𝓝 ⟪U a,φ⟫)) ∧
      (∀ a φ, Tendsto (fun n => ⟪V₂ n a,φ⟫) l (𝓝 ⟪D a,φ⟫)) ∧
      (∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3),
        let a : W := AcousticCoordinateWord.ofList w hw.le
        let b : W := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
        ∀ᵐ t ∂timeMeasure T,
          IsSpatialWeakDerivative (axis i) (U a t) (U b t) ∧
          IsSpatialWeakDerivative (axis i) (D a t) (D b t)) ∧
      ∀ᵐ t ∂timeMeasure T, D z t = S.lower t (U z t) := by
  classical
  intro W z
  let I := Icc (0:ℝ) T
  let μ := timeMeasure T
  let p (t : ℝ) : I := projIcc 0 T hT t
  have hcTime : ∀ᵐ t ∂μ, t ∈ I :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hZ : z.directions = [] := AcousticCoordinateWord.directions_ofList [] (Nat.zero_le m)
  have hJ₀c (n : ℕ) : ContinuousOn (J n []) (Icc 0 T) := by simpa only [hZ] using hJc n z
  have hV₀c (n : ℕ) : ContinuousOn (fun t => V n (p t) []) (Icc 0 T) := by
    refine (S.lowerContinuous.clm_apply ((spatialMollifier n).continuous.comp_continuousOn (hJ₀c n))).congr ?_
    intro t ht
    change V n (p t) [] = S.lower t (spatialMollifier n (J n [] t))
    rw [show p t = (⟨t,ht⟩ : I) from projIcc_of_mem hT ht,hV₀]
  have hLift (n : ℕ) := exists_timeL2_finiteSpatialJets (m := m) (fun w t => V n (p t) w)
    (((hV₀c n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun t _ => hVw n (p t)) (fun w hw => ⟨B,fun t _ => hVB n (p t) w hw⟩)
  choose v₂ hv₂ using hLift
  let V₂ (n : ℕ) (a : W) := v₂ n (List.ofFn a.2)
    (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt)
  have hV₂ (n : ℕ) (a : W) : (V₂ n a : ℝ → EnergySpace) =ᵐ[μ] fun t => V n (p t) a.directions :=
    hv₂ n _ _
  let U₂ (n : ℕ) (a : W) := continuousTimeL2 (hJc n a)
  let L := (measureUnivNNReal μ : ℝ) ^ (1 / 2 : ℝ)
  have hUB (n : ℕ) (a : W) : ‖U₂ n a‖ ≤ L*C :=
    continuousTimeL2_norm_le (hJc n a) hC (fun t ht => hJB n ⟨t,ht⟩ a)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  have hVB₂ (n : ℕ) (a : W) : ‖V₂ n a‖ ≤ L*B := by
    have h := Lp.norm_le_of_ae_bound (p := 2) (f := V₂ n a) hB (by
      filter_upwards [hV₂ n a] with t ht
      rw [ht]
      exact hVB n (p t) (List.ofFn a.2) (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt))
    convert h using 1
    norm_num [L,μ]
  let Y (n : ℕ) : W ⊕ W → TimeL2 T EnergySpace := Sum.elim (U₂ n) (V₂ n)
  have hY (n : ℕ) (a : W ⊕ W) : ‖Y n a‖ ≤ max (L*C) (L*B) := by
    cases a with
    | inl a => exact (hUB n a).trans (le_max_left _ _)
    | inr a => exact (hVB₂ n a).trans (le_max_right _ _)
  obtain ⟨l,y,hl,hle,hy⟩ := exists_hilbertWeakCluster_finite Y hY
  let _ := hl
  let U (a : W) := y (.inl a)
  let D (a : W) := y (.inr a)
  have hU (a : W) (φ : TimeL2 T EnergySpace) : Tendsto (fun n => ⟪U₂ n a,φ⟫) l (𝓝 ⟪U a,φ⟫) :=
    hy (.inl a) φ
  have hD (a : W) (φ : TimeL2 T EnergySpace) : Tendsto (fun n => ⟪V₂ n a,φ⟫) l (𝓝 ⟪D a,φ⟫) :=
    hy (.inr a) φ
  refine ⟨V₂,l,U,D,hV₂,hl,hle,hU,hD,?_,?_⟩
  · intro w hw i a b
    have ha : a.directions = w.map axis := AcousticCoordinateWord.directions_ofList _ _
    have hb : b.directions = axis i::w.map axis := AcousticCoordinateWord.directions_ofList _ _
    have hWeakU (n : ℕ) : ∀ᵐ t ∂μ, IsSpatialWeakDerivative (axis i) (U₂ n a t) (U₂ n b t) := by
      filter_upwards [continuousTimeL2_ae (hJc n a),continuousTimeL2_ae (hJc n b),hcTime] with t h₁ h₂ ht
      change U₂ n a t = J n a.directions t at h₁
      change U₂ n b t = J n b.directions t at h₂
      rw [h₁,h₂,ha,hb]
      exact hJw n ⟨t,ht⟩ (w.map axis) (axis i) (by simpa only [List.length_map] using hw)
    have hWeakD (n : ℕ) : ∀ᵐ t ∂μ, IsSpatialWeakDerivative (axis i) (V₂ n a t) (V₂ n b t) := by
      filter_upwards [hV₂ n a,hV₂ n b] with t h₁ h₂
      rw [h₁,h₂,ha,hb]
      exact hVw n (p t) (w.map axis) (axis i) (by simpa only [List.length_map] using hw)
    exact (ae_spatialWeakDerivative_of_weakTimeL2 hWeakU (hU a) (hU b)).and
      (ae_spatialWeakDerivative_of_weakTimeL2 hWeakD (hD a) (hD b))
  · obtain ⟨Q,hQ⟩ := exists_timeOperator_action S.lower S.lowerContinuous
    have hBase (n : ℕ) : V₂ n z = Q (timeL2_spatialMollifier T n (U₂ n z)) := by
      apply Lp.ext
      filter_upwards [hV₂ n z,hQ (timeL2_spatialMollifier T n (U₂ n z)),
        (spatialMollifier n).coeFn_compLpL (μ := μ) (U₂ n z),continuousTimeL2_ae (hJc n z),hcTime]
        with t h₁ h₂ h₃ h₄ ht
      change timeL2_spatialMollifier T n (U₂ n z) t = spatialMollifier n (U₂ n z t) at h₃
      change U₂ n z t = J n z.directions t at h₄
      rw [h₁,h₂,h₃,h₄,hZ,show p t = (⟨t,ht⟩ : I) from projIcc_of_mem hT ht,hV₀]
    have hEq : D z = Q (U z) := by
      apply ext_inner_right ℝ
      intro φ
      have h := tendsto_inner_timeL2_spatialMollifier_of_weak hle (fun n => hUB n z) (hU z) (Q.adjoint φ)
      simp only [adjoint_inner_right,← hBase] at h
      exact tendsto_nhds_unique (hD z φ) h
    rw [hEq]
    exact hQ (U z)

set_option maxHeartbeats 16000000 in
/-- The finite derivatives of one approximating family and of its actual
lower action pass to weak time L² limits together. The base lower term is
the unchanged operator evaluated on the limiting base acoustic field. -/
theorem exists_weak_acousticFriedrichs_finiteJets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y))
    (J : ℕ → List Space → ℝ → EnergySpace) (V : ℕ → Icc (0:ℝ) T → List Space → EnergySpace)
    (hJc : ∀ n (a : AcousticCoordinateWord m), ContinuousOn (J n a.directions) (Icc 0 T))
    (hJw : ∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t))
    (hVw : ∀ n t, HasSpatialWeakDerivativesTo m (V n t))
    (hV₀ : ∀ n (t : Icc (0:ℝ) T), V n t [] = S.lower t (spatialMollifier n (J n [] t)))
    {C : ℝ} (hC : 0 ≤ C) (hJB : ∀ n (t : Icc (0:ℝ) T) (a : AcousticCoordinateWord m), ‖J n a.directions t‖ ≤ C) :
    let W := AcousticCoordinateWord m
    let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
    ∃ (V₂ : ℕ → W → TimeL2 T EnergySpace) (l : Filter ℕ) (U D : W → TimeL2 T EnergySpace),
      (∀ n a, (V₂ n a : ℝ → EnergySpace) =ᵐ[timeMeasure T]
        fun t => V n (projIcc 0 T hT t) a.directions) ∧ l.NeBot ∧ l ≤ atTop ∧
      (∀ a φ, Tendsto (fun n => ⟪continuousTimeL2 (hJc n a),φ⟫) l (𝓝 ⟪U a,φ⟫)) ∧
      (∀ a φ, Tendsto (fun n => ⟪V₂ n a,φ⟫) l (𝓝 ⟪D a,φ⟫)) ∧
      (∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3),
        let a : W := AcousticCoordinateWord.ofList w hw.le
        let b : W := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
        ∀ᵐ t ∂timeMeasure T,
          IsSpatialWeakDerivative (axis i) (U a t) (U b t) ∧
          IsSpatialWeakDerivative (axis i) (D a t) (D b t)) ∧
      ∀ᵐ t ∂timeMeasure T, D z t = S.lower t (U z t) := by
  obtain ⟨B,hB,hVB⟩ := exists_acousticFriedrichs_lower_word_bound basis S hm G hc hv hG hG₀ hLower
    J V hJw hVw hV₀ hC hJB
  exact exists_weak_acousticFriedrichs_finiteJets_of_lower_bound hT S J V hJc hJw hVw hV₀ hC hJB hB hVB

end ChaplyginBlowup.Acoustic
