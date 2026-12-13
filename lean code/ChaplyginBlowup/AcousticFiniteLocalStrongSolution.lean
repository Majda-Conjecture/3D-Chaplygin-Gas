import ChaplyginBlowup.AcousticFiniteFriedrichsApproximation
import ChaplyginBlowup.AcousticFiniteFriedrichsEnergyBound
import ChaplyginBlowup.AcousticFiniteFriedrichsRemainder
import ChaplyginBlowup.AcousticFiniteFriedrichsWeakLimit
import ChaplyginBlowup.AcousticFiniteTimeSourceNorm
import ChaplyginBlowup.SymmetricSlabContinuous
import ChaplyginBlowup.SymmetricSlabWeakForcedLimit
import ChaplyginBlowup.TimeSlabWeakTraceBound

/-! The finite, full-vector local acoustic Cauchy problem with the original
time L² forcing and genuinely continuous finite spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The precise finite local Cauchy problem, including the differentiated
remainders and the uniform bound on every continuous word. -/
abbrev AcousticFiniteLocalStrongResponse {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (m : ℕ) (K : ℝ) : Prop :=
    ∀ (x : List Space → EnergySpace), HasSpatialWeakDerivativesTo m x →
      ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m src →
    let W := AcousticCoordinateWord m
    let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
    ∃ (Y : W → Trace T EnergySpace) (D R : W → TimeL2 T EnergySpace)
      (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace),
      (∀ a, Y a (leftEndpoint hT.le) = x a.directions) ∧
      (∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3) (t : Icc (0:ℝ) T),
        let a : W := AcousticCoordinateWord.ofList w hw.le
        let b : W := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
        IsSpatialWeakDerivative (axis i) (Y a t) (Y b t)) ∧
      S.IsWeakEvolution ⊤ (x []) (src []) (traceToLp hT.le (Y z)) ∧
      (∀ a, S.IsWeakEvolution ⊤ (x a.directions) (R a) (traceToLp hT.le (Y a))) ∧
      (∀ (t : Icc (0:ℝ) T) i l hl (Z : EnergySpace),
        (A t i l hl Z : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun q => acousticPrincipal (axis i) (c (t,q)) (v (t,q))) y (Z y)) ∧
      (∀ᵐ t ∂timeMeasure T, D z t = S.lower t (traceToLp hT.le (Y z) t)) ∧
      (∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3),
        let a : W := AcousticCoordinateWord.ofList w hw.le
        let b : W := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
        ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative (axis i) (D a t) (D b t)) ∧
      (∀ (a : W) (t : Icc (0:ℝ) T), ‖Y a t‖ ≤
        ((∑ b : W, ‖x b.directions‖)+Real.sqrt T*(∑ b : W, ‖src b.directions‖))*Real.exp (K*T)) ∧
      ∀ a : W, let w := List.ofFn a.2
        let hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt
        (R a : ℝ → EnergySpace) =ᵐ[timeMeasure T] fun t =>
          (∑ i, acousticFinitePrincipalCommutator (A (projIcc 0 T hT.le t) i)
            (fun b => traceToLp hT.le (Y b) t) i w hw) +
          (D a t-S.lower t (traceToLp hT.le (Y a) t)) + src a.directions t

set_option maxHeartbeats 25000000 in
/-- Construct the finite closed time solution with a verified weak lower
action and its finite word bound. Both are on the original lower operator. -/
theorem exists_acousticFinite_localStrongSolution_of_lower_words
    {T : ℝ} (hT : 0 < T) (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (L : ℝ) (hL : 0 ≤ L)
    (hWords : ∀ (t : Icc (0:ℝ) T) (Y : List Space → EnergySpace),
      HasSpatialWeakDerivativesTo m Y →
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (Y []) ∧
        ∀ {M : ℝ}, 0 ≤ M → (∀ j ≤ m, spatialWordMaximum Y j ≤ M) →
          ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤ L*M)
    {K : ℝ} (hEnergy : AcousticFiniteRegularisedL2Estimate S c v m K) :
    AcousticFiniteLocalStrongResponse hT S c v m K := by
  classical
  intro x hx src hs W z
  let I := Icc (0:ℝ) T
  have hLen (a : W) : a.directions.length ≤ m := by
    simpa only [AcousticCoordinateWord.directions,List.length_map,List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt
  obtain ⟨F,hFc,hF,hFlim,hFM⟩ := exists_acousticFinite_timeSourceApproximation_norm_le m src hs
  let M := ∑ a : W, ‖src a.directions‖
  let X := ∑ a : W, ‖x a.directions‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C := (X+Real.sqrt T*M)*Real.exp (K*T)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLow (t : Icc (0:ℝ) T) (Y : List Space → EnergySpace) (hY : HasSpatialWeakDerivativesTo m Y) :
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (Y []) := by
    obtain ⟨V,hV,hV₀,_⟩ := hWords t Y hY
    exact ⟨V,hV,hV₀⟩
  obtain ⟨Aₙ,J,V,_B,hAₙc,hAₙr,hJ₀,hJw,hVw,hV₀,hJD,_hB,_hJb⟩ :=
    exists_acousticFinite_boundedFriedrichs_jets_of_lower_action_and_energy hT.le S G hc hv hG hG₀
      hPrincipal hLow hEnergy
      x hx F hFc (fun n t _ => hF n t) hM hFM
  have hInitBound (n : ℕ) : (∑ a : W, ‖J n a.directions 0‖) ≤ X := by
    apply Finset.sum_le_sum
    intro a _
    rw [hJ₀ n a.directions (hLen a)]
    exact spatialMollifier_norm_apply_le _ _
  have hJB (n : ℕ) (t : I) (a : W) : ‖J n a.directions t‖ ≤ C :=
    (Finset.single_le_sum (f := fun b : W => ‖J n b.directions t‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
      (hEnergy n (Aₙ n) (hAₙr n) (J n) (F n) (hFc n) (hJw n)
        (fun s => ⟨V n s,hVw n s,hV₀ n s,hJD n s⟩) (hInitBound n) (hFM n) t t.property)
  let A := Aₙ 0
  have hAeq (n : ℕ) (t : I) : Aₙ n t = A t := by
    funext i l hl
    ext1 Z
    exact Lp.ext ((hAₙr n t i l hl Z).trans (hAₙr 0 t i l hl Z).symm)
  have hA₀ (t : I) (i : Fin 3) : A t i [] (Nat.zero_le m) = S.principalOperator t i := by
    ext1 Z
    apply Lp.ext
    filter_upwards [hAₙr 0 t i [] (Nat.zero_le m) Z,spatialCoefficientL2_ae (S.principalMemLp t i) Z]
      with y hy hy'
    change Aₙ 0 t i [] (Nat.zero_le m) Z y = spatialCoefficientL2 (S.principalMemLp t i) Z y
    rw [hy,hy',hPrincipal t i y]
    rfl
  have hJc (n : ℕ) (a : W) : ContinuousOn (J n a.directions) (Icc 0 T) :=
    fun t ht => (hJD n ⟨t,ht⟩ a.directions (hLen a)).continuousAt.continuousWithinAt
  let B := L*C
  have hB : 0 ≤ B := mul_nonneg hL hC
  have hVB (n : ℕ) (t : I) (w : List (Fin 3)) (hw : w.length ≤ m) : ‖V n t (w.map axis)‖ ≤ B := by
    let X (l : List Space) := spatialMollifier n (J n l t)
    have hX : HasSpatialWeakDerivativesTo m X := by
      intro l e hl
      apply (hJw n t l e hl).map_commuting_translation
      intro a u
      exact (spatialTranslationAverage_translate _ _ _ a u).symm
    obtain ⟨Z,hZ,hZ₀,hZb⟩ := hWords t X hX
    have hEq : V n t [] = Z [] := (hV₀ n t).trans hZ₀.symm
    have hWord (j : ℕ) (hj : j ≤ m) : spatialWordMaximum X j ≤ C := by
      unfold spatialWordMaximum
      refine (Finset.sup'_le_iff _ _).mpr ?_
      intro a _
      exact (spatialMollifier_norm_apply_le _ _).trans (hJB n t ⟨⟨j,Nat.lt_succ_of_le hj⟩,a⟩)
    have hw' : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
    rw [(hVw n t).eq_of_base hZ hEq _ hw' hw']
    exact hZb hC hWord w hw
  obtain ⟨V₂,Lweak,U,D,hV₂,hLweak,hLe,hU,hD,hUD,hD₀⟩ :=
    exists_weak_acousticFriedrichs_finiteJets_of_lower_bound hT.le S J V hJc hJw hVw hV₀ hC hJB hB hVB
  let _ := hLweak
  let scale := (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1 / 2 : ℝ)
  let U₂ (n : ℕ) (a : W) := continuousTimeL2 (hJc n a)
  have hUB (n : ℕ) (a : W) : ‖U₂ n a‖ ≤ scale*C :=
    continuousTimeL2_norm_le (hJc n a) hC (fun t ht => hJB n ⟨t,ht⟩ a)
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure,Real.volume_Ioc]⟩
  have hVB₂ (n : ℕ) (a : W) : ‖V₂ n a‖ ≤ scale*B := by
    have h := Lp.norm_le_of_ae_bound (p := 2) (f := V₂ n a) hB (by
      filter_upwards [hV₂ n a] with t ht
      rw [ht]
      exact hVB n (projIcc 0 T hT.le t) (List.ofFn a.2)
        (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt))
    convert h using 1
    norm_num [scale]
  have hFB (n : ℕ) (a : W) : ‖continuousTimeL2 (hFc n a)‖ ≤ M :=
    (Finset.single_le_sum (f := fun b : W => ‖continuousTimeL2 (hFc n b)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans (hFM n)
  have hFW (a : W) (φ : TimeL2 T EnergySpace) :
      Tendsto (fun n => ⟪continuousTimeL2 (hFc n a),φ⟫) Lweak (𝓝 ⟪src a.directions,φ⟫) :=
    ((continuous_id.inner continuous_const).tendsto _).comp ((hFlim a).mono_left hLe)
  choose R₂ R hR₂ hRep hR using fun a : W =>
    exists_acousticFinite_friedrichsRemainder_weakLimit hT.le S A (hAₙc 0) a J hJw U₂
      (fun n b => continuousTimeL2_ae (hJc n b)) hLe U hUB hU
      (fun n t => V n (projIcc 0 T hT.le t) a.directions) (fun n t => F n a.directions t)
      (fun n => V₂ n a) (fun n => continuousTimeL2 (hFc n a)) (D a) (src a.directions)
      (fun n => hV₂ n a) (fun n => continuousTimeL2_ae (hFc n a))
      (fun n => hVB₂ n a) (fun n => hFB n a) (hD a) (hFW a)
  have hWeak (a : W) : S.IsWeakEvolution ⊤ (x a.directions) (R a) (U a) := by
    refine S.isWeakEvolution_of_weak_regularised_top hT.le (fun n => hJc n a) ?_ (R₂ a) (hR₂ a) hLe
      (fun n => hUB n a) (hU a) (hR a) ?_
    · intro n t ht
      let s : I := ⟨t,ht⟩
      have hApprox := hJD n s a.directions (hLen a)
      rw [hAeq n s] at hApprox
      have h := S.regularised_finiteJet_derivative n m s (A s) (hA₀ s) (J n) (F n)
        (V n s) a.directions (hLen a) hApprox
      simpa only [projIcc_of_mem hT.le ht] using h
    · exact (spatialMollifier_tendsto (x a.directions)).congr'
        (Eventually.of_forall fun n => (hJ₀ n a.directions (hLen a)).symm)
  choose Y hY hInit using fun a : W => S.exists_continuousTrace hT ⊤
    (fun _ _ => by simp only [Submodule.starProjection_top,id_apply]) Submodule.mem_top (R a) (U a) (hWeak a)
  have hZ : z.directions = [] := AcousticCoordinateWord.directions_ofList [] (Nat.zero_le m)
  have hZword : List.ofFn z.2 = [] := by simp [z,AcousticCoordinateWord.ofList]
  have hRz : R z = src [] := by
    apply Lp.ext
    filter_upwards [hRep z,hD₀] with t ht hd
    simp only [hZ,hZword,acousticFinitePrincipalCommutator_nil,Finset.sum_const_zero,zero_add] at ht
    change D z t = S.lower t (U z t) at hd
    rw [hd,sub_self,zero_add] at ht
    exact ht
  refine ⟨Y,D,R,A,hInit,?_,?_,?_,hAₙr 0,?_,fun w hw i => (hUD w hw i).mono (fun _ h => h.2),?_,?_⟩
  · intro w hw i t a b
    apply trace_spatialWeakDerivative_of_ae hT (Y a) (Y b) _ t
    rw [hY a,hY b]
    exact (hUD w hw i).mono (fun _ h => h.1)
  · simpa only [hZ,hRz,hY z] using hWeak z
  · intro a
    rw [hY a]
    exact hWeak a
  · rwa [hY z]
  · intro a t
    refine trace_norm_le_of_weakTimeL2_bound (l := Lweak) hT (Y a) (fun n => U₂ n a) hC ?_ ?_ t
    · intro n
      filter_upwards [continuousTimeL2_ae (hJc n a),ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := T))] with s hs ht
      change U₂ n a s = J n a.directions s at hs
      rw [hs]
      exact hJB n ⟨s,Ioc_subset_Icc_self ht⟩ a
    · rw [hY a]
      exact hU a
  · intro a w hw
    simp only [hY]
    exact hRep a

set_option maxHeartbeats 29000000 in
/-- Transfer a growth bound for all actual Friedrichs equations to the same
strong continuous solution, keeping all differentiated remainder identities. -/
theorem exists_acousticFinite_localStrongSolution_of_regularised_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y))
    {K : ℝ} (hEnergy : AcousticFiniteRegularisedL2Estimate S c v m K) :
    AcousticFiniteLocalStrongResponse hT S c v m K := by
  obtain ⟨k,hk,hWords⟩ := exists_physicalAcousticLower_slice_words_of_background basis
  let N := (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize G (m+1)‖)
  let L := (2:ℝ)^m*k*(N+N)
  have hL : 0 ≤ L := by dsimp only [L,N]; positivity
  apply exists_acousticFinite_localStrongSolution_of_lower_words hT S G hc hv hG hG₀ hPrincipal L hL ?_ hEnergy
  intro t X hX
  obtain ⟨V,hV,hV₀,hBound⟩ := hWords hm le_rfl c v G hc hv
    (fun s l e hl => hG s l e (hl.trans_le (Nat.le_succ _))) hG₀ t X hX
  refine ⟨V,hV,Lp.ext (hV₀.trans (hLower t (X [])).symm),?_⟩
  intro M hM hXM w hw
  exact (hBound m le_rfl le_rfl hM hM hXM hXM w hw).trans_eq (by dsimp only [L]; ring)

set_option maxHeartbeats 29000000 in
/-- Construct the closed time solution at every fixed order, keeping the
physical principal and lower operators and the original source. -/
theorem exists_acousticFinite_fixedLocalStrongSolution_of_regularised_bound
    {T : ℝ} (hT : 0 < T) (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y))
    {K : ℝ} (hEnergy : AcousticFiniteRegularisedL2Estimate S c v m K) :
    AcousticFiniteLocalStrongResponse hT S c v m K := by
  obtain ⟨N,hN,hWords⟩ := exists_physicalAcousticLower_fixed_slice_words m G hc hv hG hG₀
  let L := (2:ℝ)^m*N
  have hL : 0 ≤ L := mul_nonneg (by positivity) hN
  apply exists_acousticFinite_localStrongSolution_of_lower_words hT S G hc hv
    (fun s l e hl => hG s l e (hl.trans_le (Nat.le_succ _))) hG₀ hPrincipal L hL ?_ hEnergy
  intro t X hX
  obtain ⟨V,hV,hV₀,hBound⟩ := hWords t X hX
  refine ⟨V,hV,Lp.ext (hV₀.trans (hLower t (X [])).symm),?_⟩
  intro M hM hXM w hw
  exact (hBound hXM w hw).trans (by
    rw [show L*M = (2:ℝ)^m*(N*M) by simp only [L,mul_assoc]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hN hM))

set_option maxHeartbeats 8500000 in
/-- The local finite Sobolev solution with a growth bound fixed before the data. -/
theorem exists_acousticFinite_localStrongSolution_with_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y)) :
    ∃ K : ℝ, 0 ≤ K ∧ AcousticFiniteLocalStrongResponse hT S c v m K := by
  obtain ⟨K,hK,hEnergy⟩ := exists_acousticFinite_regularised_normSum_bound_of_timeL2
    basis hT.le S hm G hc hv hG hG₀ hPrincipal hLower
  exact ⟨K,hK,exists_acousticFinite_localStrongSolution_of_regularised_bound basis hT S hm G hc hv hG hG₀
    hPrincipal hLower hEnergy⟩

set_option maxHeartbeats 5500000 in
/-- The local Friedrichs construction yields one finite Sobolev solution.
Each differentiated weak equation has its exact principal commutator,
local lower remainder, original source and original initial value. -/
theorem exists_acousticFinite_localStrongSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y))
    (x : List Space → EnergySpace) (hx : HasSpatialWeakDerivativesTo m x)
    (src : List Space → TimeL2 T EnergySpace) (hs : HasTimeL2SpatialWeakDerivativesTo m src) :
    let W := AcousticCoordinateWord m
    let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
    ∃ (Y : W → Trace T EnergySpace) (D R : W → TimeL2 T EnergySpace)
      (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace),
      (∀ a, Y a (leftEndpoint hT.le) = x a.directions) ∧
      (∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3) (t : Icc (0:ℝ) T),
        let a : W := AcousticCoordinateWord.ofList w hw.le
        let b : W := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
        IsSpatialWeakDerivative (axis i) (Y a t) (Y b t)) ∧
      S.IsWeakEvolution ⊤ (x []) (src []) (traceToLp hT.le (Y z)) ∧
      (∀ a, S.IsWeakEvolution ⊤ (x a.directions) (R a) (traceToLp hT.le (Y a))) ∧
      (∀ (t : Icc (0:ℝ) T) i l hl (Z : EnergySpace),
        (A t i l hl Z : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun q => acousticPrincipal (axis i) (c (t,q)) (v (t,q))) y (Z y)) ∧
      (∀ᵐ t ∂timeMeasure T, D z t = S.lower t (traceToLp hT.le (Y z) t)) ∧
      (∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3),
        let a : W := AcousticCoordinateWord.ofList w hw.le
        let b : W := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
        ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative (axis i) (D a t) (D b t)) ∧
      ∀ a : W, let w := List.ofFn a.2
        let hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt
        (R a : ℝ → EnergySpace) =ᵐ[timeMeasure T] fun t =>
          (∑ i, acousticFinitePrincipalCommutator (A (projIcc 0 T hT.le t) i)
            (fun b => traceToLp hT.le (Y b) t) i w hw) +
          (D a t-S.lower t (traceToLp hT.le (Y a) t)) + src a.directions t := by
  obtain ⟨K,hK,h⟩ := exists_acousticFinite_localStrongSolution_with_bound basis hT S hm G hc hv hG hG₀
    hPrincipal hLower
  obtain ⟨Y,D,R,A,hInit,hY,hBase,hEq,hA,hD₀,hD,_hBound,hRep⟩ := h x hx src hs
  exact ⟨Y,D,R,A,hInit,hY,hBase,hEq,hA,hD₀,hD,hRep⟩

end ChaplyginBlowup.Acoustic
