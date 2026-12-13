import ChaplyginBlowup.AcousticFiniteRegularisedJets
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.SymmetricSlabFiniteWordEnergy

/-! The finite-order energy bound for the actual local Friedrichs equation.
The smoothing index does not enter the growth constant. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Ordered coordinate derivatives through order `m`. -/
abbrev AcousticCoordinateWord (m : ℕ) := Σ k : Fin (m+1), Fin (k : ℕ) → Fin 3

def AcousticCoordinateWord.directions {m : ℕ} (a : AcousticCoordinateWord m) : List Space :=
  (List.ofFn a.2).map axis

private theorem coordinateWord_length {m : ℕ} (a : AcousticCoordinateWord m) :
    a.directions.length ≤ m := by
  simpa only [AcousticCoordinateWord.directions,List.length_map,List.length_ofFn] using
    Nat.lt_succ_iff.mp a.1.isLt

def AcousticCoordinateWord.ofList {m : ℕ} (w : List (Fin 3)) (hw : w.length ≤ m) :
    AcousticCoordinateWord m := ⟨⟨w.length,Nat.lt_succ_of_le hw⟩,w.get⟩

theorem AcousticCoordinateWord.directions_ofList {m : ℕ} (w : List (Fin 3)) (hw : w.length ≤ m) :
    (AcousticCoordinateWord.ofList w hw).directions = w.map axis := by
  simp [AcousticCoordinateWord.ofList,AcousticCoordinateWord.directions]

private theorem norm_word_le_normSum {m : ℕ} (Y : List Space → EnergySpace)
    (w : List (Fin 3)) (hw : w.length ≤ m) :
    ‖Y (w.map axis)‖ ≤ ∑ a : AcousticCoordinateWord m, ‖Y a.directions‖ := by
  rw [← AcousticCoordinateWord.directions_ofList w hw]
  exact Finset.single_le_sum (f := fun a : AcousticCoordinateWord m => ‖Y a.directions‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (AcousticCoordinateWord.ofList w hw))

/-- The energy inequality for all actual regularised finite acoustic source equations. -/
abbrev AcousticFiniteRegularisedEnergyEstimate {T : ℝ} (S : SymmetricSlabCoefficients T AcousticFibre)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (m : ℕ) (K : ℝ) : Prop :=
    ∀ (n : ℕ)
      (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
      (_hA : ∀ (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y))
      (J F : List Space → ℝ → EnergySpace)
      (_hJw : ∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => J l t))
      (_hJd : ∀ (t : Icc (0:ℝ) T), ∃ V : List Space → EnergySpace,
        HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (spatialMollifier n (J [] t)) ∧
        ∀ (l : List Space) (hl : l.length ≤ m), HasDerivAt (J l)
          (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
            (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t)
      (g : ℝ → ℝ), Continuous g →
      (∀ t ∈ Icc 0 T, (∑ a : AcousticCoordinateWord m, ‖F a.directions t‖) ≤ g t) →
      ∀ t ∈ Icc 0 T, (∑ a : AcousticCoordinateWord m, ‖J a.directions t‖) ≤
        ((∑ a : AcousticCoordinateWord m, ‖J a.directions 0‖) + ∫ s in 0..t, g s) *
          Real.exp (K*t)

/-- Contribution of the finite differentiated remainder to the energy growth rate. -/
def acousticFiniteEnergyRemainderBound (m : ℕ) (C N L lowerBound : ℝ) : ℝ :=
  (Fintype.card (AcousticCoordinateWord m) : ℝ)*
    (3*((2:ℝ)^m*C)+(2:ℝ)^m*L*(N+N)+lowerBound)

set_option maxHeartbeats 14000000 in
/-- Bound the regularised physical evolution from the principal and lower word bounds. -/
theorem acousticFinite_regularised_energy_of_lower_word_bound
    {T : ℝ} (hT : 0 ≤ T) (S : SymmetricSlabCoefficients T AcousticFibre) (m : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hAcap : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) (a : AcousticCoordinateWord m)
        (A : EnergySpace →L[ℝ] EnergySpace),
      (∀ W : EnergySpace, (A W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        orderedDerivative a.directions (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) →
      ‖A‖ ≤ C)
    (hLowerWords : ∀ (t : Icc (0:ℝ) T) (Y : List Space → EnergySpace),
      HasSpatialWeakDerivativesTo m Y → ∀ {M : ℝ}, 0 ≤ M →
      (∀ j ≤ m, spatialWordMaximum Y j ≤ M) →
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧
        V [] = S.lower t (Y []) ∧ ∀ a : AcousticCoordinateWord m, ‖V a.directions‖ ≤ L*M) :
    AcousticFiniteRegularisedEnergyEstimate S c v m
      (S.energyGrowth+(Fintype.card (AcousticCoordinateWord m):ℝ)*(3*((2:ℝ)^m*C)+L+S.lowerBound)) := by
  classical
  let I := Icc (0:ℝ) T
  let W := AcousticCoordinateWord m
  let D := 3*((2:ℝ)^m*C) + L + S.lowerBound
  have hD₀ : 0 ≤ D := add_nonneg (add_nonneg (by positivity) hL) S.lowerBoundNonneg
  have hBD : 0 ≤ (Fintype.card W : ℝ)*D := by positivity
  intro n A hA J F hJw hJd g hg hgF
  choose V hV hV₀ hVd using hJd
  let X (t : ℝ) := ∑ a : W, ‖J a.directions t‖
  have hX (t : ℝ) : 0 ≤ X t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA₀ (t : I) (i : Fin 3) : A t i [] (Nat.zero_le m) = S.principalOperator t i := by
    ext1 Y
    apply Lp.ext
    filter_upwards [hA t i [] (Nat.zero_le m) Y,spatialCoefficientL2_ae (S.principalMemLp t i) Y]
      with y hy hy'
    change A t i [] (Nat.zero_le m) Y y = spatialCoefficientL2 (S.principalMemLp t i) Y y
    rw [hy,hy',hPrincipal t i y]
    rfl
  let P (t : I) (a : W) (i : Fin 3) := finiteOrderedJetCommutator (A t i)
    (fun k => spatialMollifierDerivative n (axis i) (J k t)) a.directions (coordinateWord_length a)
  have hP (t : I) (a : W) (i : Fin 3) : ‖P t a i‖ ≤ (2:ℝ)^m*(C*X t) := by
    have hLen : (commutatorPartitions a.directions).length ≤ 2^m := by
      have hf := List.length_filter_le (p := fun p : List Space × List Space => !p.1.isEmpty)
        (derivativePartitions a.directions)
      change (commutatorPartitions a.directions).length ≤ _ at hf
      exact hf.trans ((derivativePartitions_card a.directions).trans_le
        (Nat.pow_le_pow_right (by decide) (coordinateWord_length a)))
    have hPart (p : List Space × List Space) (hp : p ∈ commutatorPartitions a.directions) :
        ∃ q ∈ commutatorPartitions (List.ofFn a.2), q.1.map axis = p.1 ∧ q.2.map axis = p.2 := by
      rw [AcousticCoordinateWord.directions,commutatorPartitions_map] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨q,hq,rfl,rfl⟩
    refine (norm_finiteOrderedJetCommutator_le _ _ _ _ (M := X t) hC ?_ ?_).trans ?_
    · intro p hp hk
      obtain ⟨q,_,hq₁,_⟩ := hPart p hp
      have hq : q.1.length ≤ m := by simpa only [← hq₁,List.length_map] using hk
      let b : W := AcousticCoordinateWord.ofList q.1 hq
      have hb : b.directions = p.1 := (AcousticCoordinateWord.directions_ofList q.1 hq).trans hq₁
      apply hAcap t i b (A t i p.1 hk)
      intro Y
      rw [hb]
      exact hA t i p.1 hk Y
    · intro p hp
      obtain ⟨q,hq,_,hq₂⟩ := hPart p hp
      have hq' : (i::q.2).length ≤ m := by
        have hqLen := commutatorPartitions_right_length hq
        have ha := coordinateWord_length a
        simp only [AcousticCoordinateWord.directions,List.length_map,List.length_ofFn] at ha hqLen
        simp only [List.length_cons]
        omega
      have hp' : p.2.length < m := by
        have hq'' : q.2.length < m := Nat.lt_of_succ_le hq'
        simpa only [← hq₂,List.length_map] using hq''
      rw [spatialMollifierDerivative_eq_of_weakDerivative n (hJw t p.2 (axis i) hp')]
      exact (spatialMollifier_norm_apply_le _ _).trans (by
        simpa only [List.map_cons,hq₂] using norm_word_le_normSum (fun w => J w t) (i::q.2) hq')
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) (mul_nonneg hC (hX t))
  have hLow (t : I) (a : W) : ‖V t a.directions‖ ≤ L*X t := by
    let Y (l : List Space) := spatialMollifier n (J l t)
    have hY : HasSpatialWeakDerivativesTo m Y := by
      intro l e hl
      apply (hJw t l e hl).map_commuting_translation
      intro z y
      exact (spatialTranslationAverage_translate _ _ _ z y).symm
    have hYb (k : ℕ) (hk : k ≤ m) : spatialWordMaximum Y k ≤ X t := by
      unfold spatialWordMaximum
      refine (Finset.sup'_le_iff _ _).mpr ?_
      intro w _
      exact (spatialMollifier_norm_apply_le _ _).trans
        (norm_word_le_normSum (fun w => J w t) (List.ofFn w) (by simpa using hk))
    obtain ⟨Z,hZ,hZ₀,hZb⟩ := hLowerWords t Y hY (hX t) hYb
    have hZY : V t [] = Z [] := (hV₀ t).trans hZ₀.symm
    rw [(hV t).eq_of_base hZ hZY _ (coordinateWord_length a) (coordinateWord_length a)]
    exact hZb a
  let p (s : ℝ) : I := projIcc 0 T hT s
  let R (a : W) (s : ℝ) := (∑ i, P (p s) a i) +
    (V (p s) a.directions - S.lower (p s) (spatialMollifier n (J a.directions (p s)))) + F a.directions (p s)
  have hRJ (a : W) (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (J a.directions)
      (S.regularised ⊤ n s (J a.directions s) + spatialMollifier n (R a s)) s := by
    let t : I := ⟨s,hs⟩
    have he : p s = t := projIcc_of_mem hT hs
    simpa only [R,he,P] using S.regularised_finiteJet_derivative n m t (A t) (hA₀ t) J F (V t)
      a.directions (coordinateWord_length a) (hVd t _ (coordinateWord_length a))
  have hR (s : ℝ) (hs : s ∈ Icc 0 T) (a : W) : ‖R a s‖ ≤ D*X s+‖F a.directions s‖ := by
    let t : I := ⟨s,hs⟩
    have he : p s = t := projIcc_of_mem hT hs
    have hBnd : ‖S.lower t (spatialMollifier n (J a.directions t))‖ ≤ S.lowerBound*X t :=
      ((S.lower t).le_opNorm _).trans (mul_le_mul (S.lowerNorm t t.property)
        ((spatialMollifier_norm_apply_le _ _).trans (Finset.single_le_sum
          (f := fun a : W => ‖J a.directions t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)))
        (norm_nonneg _) S.lowerBoundNonneg)
    simp only [R,he]
    calc
      _ ≤ (∑ i, ‖P t a i‖) + (‖V t a.directions‖ + ‖S.lower t (spatialMollifier n (J a.directions t))‖) +
          ‖F a.directions t‖ := (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sub_le _ _))) le_rfl)
      _ ≤ (∑ _ : Fin 3, (2:ℝ)^m*(C*X t)) + (L*X t + S.lowerBound*X t) + ‖F a.directions t‖ :=
        add_le_add (add_le_add (Finset.sum_le_sum fun i _ => hP t a i) (add_le_add (hLow t a) hBnd)) le_rfl
      _ = _ := by change _ = D*X t+_; simp [D]; ring
  intro s hs
  refine S.regularised_finiteWord_normSum_le n hBD (fun a : W => J a.directions) R g hg
    (fun t ht => (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hgF t ht)) hRJ ?_ hs
  intro t ht
  calc
    _ ≤ ∑ a : W, (D*X t+‖F a.directions t‖) := Finset.sum_le_sum fun a _ => hR t ht a
    _ ≤ (Fintype.card W : ℝ)*D*X t+g t := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
      exact add_le_add le_rfl (hgF t ht)

set_option maxHeartbeats 14000000 in
/-- Once the principal words and the finite Sobolev size have uniform
bounds, the same lower-product constant works on every time interval. -/
theorem exists_acousticFinite_regularised_energy_of_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ L : ℝ, 0 < L ∧ ∀ {T : ℝ} (_hT : 0 ≤ T)
      (S : SymmetricSlabCoefficients T AcousticFibre) (m : ℕ) (_hm : 5 ≤ m)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
      (_hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
      (_hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
      (_hG : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t))
      (_hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
        fun y => energyPairMap (c (t,y)-1,v (t,y)))
      (_hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
      (_hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
        (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
            (velocityJacobian v (t,y)) (W y))
      (C N : ℝ) (_hC : 0 ≤ C)
      (_hN : (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize G (m+1)‖) ≤ N)
      (_hAcap : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) (a : AcousticCoordinateWord m)
          (A : EnergySpace →L[ℝ] EnergySpace),
        (∀ W : EnergySpace, (A W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative a.directions
            (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) →
        ‖A‖ ≤ C),
      AcousticFiniteRegularisedEnergyEstimate S c v m
        (S.energyGrowth+acousticFiniteEnergyRemainderBound m C N L S.lowerBound) := by
  classical
  obtain ⟨K,hK,hProduct⟩ := exists_physicalAcousticLower_slice_words_of_background basis
  refine ⟨K,hK,?_⟩
  intro T hT S m hm c v G hc hv hG hG₀ hPrincipal hLower C N hC hN hAcap
  let L := (2:ℝ)^m*K*(N+N)
  have hN₀ : 0 ≤ N := (by positivity : 0 ≤ (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize G (m+1)‖)).trans hN
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  apply acousticFinite_regularised_energy_of_lower_word_bound hT S m hPrincipal hC hL hAcap
  intro t Y hY M hM hYcap
  obtain ⟨V,hV,hV₀,hVb⟩ := hProduct hm le_rfl c v G hc hv hG hG₀ t Y hY
  refine ⟨V,hV,Lp.ext (hV₀.trans (hLower t (Y [])).symm),?_⟩
  intro a
  have h := hVb m le_rfl le_rfl hM hM hYcap hYcap (List.ofFn a.2)
    (by simpa [AcousticCoordinateWord.directions] using coordinateWord_length a)
  exact h.trans (by
    calc
      _ ≤ (2:ℝ)^m*K*(N*M+N*M) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hN hM) (mul_le_mul_of_nonneg_right hN hM)) (by positivity)
      _ = L*M := by dsimp only [L]; ring)

set_option maxHeartbeats 7000000 in
/-- The fixed-order regularised energy estimate uses the original local
lower coefficients with bounded words. This includes (m=1,2,3,4). -/
theorem exists_acousticFinite_regularised_fixed_energy_of_bounds
    {T : ℝ} (hT : 0 ≤ T) (S : SymmetricSlabCoefficients T AcousticFibre) (m : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLower : ∀ (t : Icc (0:ℝ) T) (W : EnergySpace),
      (S.lower t W : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (W y)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {C : ℝ}, 0 ≤ C →
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) (a : AcousticCoordinateWord m)
          (A : EnergySpace →L[ℝ] EnergySpace),
        (∀ W : EnergySpace, (A W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative a.directions (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) →
        ‖A‖ ≤ C) →
      AcousticFiniteRegularisedEnergyEstimate S c v m
        (S.energyGrowth+(Fintype.card (AcousticCoordinateWord m):ℝ)*(3*((2:ℝ)^m*C)+L+S.lowerBound)) := by
  obtain ⟨N,hN,hFixed⟩ := exists_physicalAcousticLower_fixed_slice_words m G hc hv hG hG₀
  let L := (2:ℝ)^m*N
  have hL : 0 ≤ L := mul_nonneg (by positivity) hN
  refine ⟨L,hL,fun {C} hC hAcap => ?_⟩
  apply acousticFinite_regularised_energy_of_lower_word_bound hT S m hPrincipal hC hL hAcap
  intro t Y hY M hM hYcap
  obtain ⟨V,hV,hV₀,hVb⟩ := hFixed t Y hY
  refine ⟨V,hV,Lp.ext (hV₀.trans (hLower t (Y [])).symm),?_⟩
  intro a
  let w := List.ofFn a.2
  have hw : w.length ≤ m := by
    simpa only [w,AcousticCoordinateWord.directions,List.length_map] using coordinateWord_length a
  exact (hVb hYcap w hw).trans (by
    rw [show L*M = (2:ℝ)^m*(N*M) by simp only [L,mul_assoc]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hN hM))

set_option maxHeartbeats 5000000 in
/-- A compact bound for the exact principal coordinate multipliers on the original slab. -/
theorem exists_acousticPrincipal_coordinateMultiplier_bound {T : ℝ} (m : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun y => energyPairMap (c (t,y)-1,v (t,y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Icc (0:ℝ) T) (i : Fin 3) (a : AcousticCoordinateWord m)
      (A : EnergySpace →L[ℝ] EnergySpace),
      (∀ Y : EnergySpace, (A Y : Space → AcousticFibre) =ᵐ[volume] fun y =>
        orderedDerivative a.directions
          (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (Y y)) →
      ‖A‖ ≤ C := by
  classical
  let I := Icc (0:ℝ) T
  let W := AcousticCoordinateWord m
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  choose M hMc hMr _hMd using fun i : Fin 3 =>
    exists_acousticPrincipal_finiteMultiplier_family m G hc hv hG hG₀ (axis i)
  have hBound (i : Fin 3) (a : W) : ∃ b : ℝ, ∀ t : I, ‖M i a.directions (coordinateWord_length a) t‖ ≤ b := by
    obtain ⟨b,hb⟩ := (isCompact_range (hMc i a.directions (coordinateWord_length a)).norm).bddAbove
    exact ⟨b,fun t => hb (mem_range_self t)⟩
  choose b hb using hBound
  let C := ∑ i : Fin 3, ∑ a : W, max (b i a) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro t i a A hA
  have hEq : A = M i a.directions (coordinateWord_length a) t := by
    ext1 Y
    exact Lp.ext ((hA Y).trans (hMr i a.directions (coordinateWord_length a) t Y).symm)
  rw [hEq]
  exact (hb i a t).trans ((le_max_left _ _).trans
    ((Finset.single_le_sum (f := fun a => max (b i a) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i))))

set_option maxHeartbeats 14000000 in
/-- Uniform energy of the actual finite Friedrichs jets. The principal
commutators use at most `m` field derivatives. The highest local lower
coefficient is estimated by the mixed Sobolev product on the same field. -/
theorem regularised_acoustic_finiteJet_normSum_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T AcousticFibre) (m : ℕ) (hm : 5 ≤ m)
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
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ)
      (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
      (hA : ∀ (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y))
      (J F : List Space → ℝ → EnergySpace)
      (hJw : ∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => J l t))
      (hJd : ∀ (t : Icc (0:ℝ) T), ∃ V : List Space → EnergySpace,
        HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (spatialMollifier n (J [] t)) ∧
        ∀ (l : List Space) (hl : l.length ≤ m), HasDerivAt (J l)
          (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
            (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t)
      (g : ℝ → ℝ), Continuous g →
      (∀ t ∈ Icc 0 T, (∑ a : AcousticCoordinateWord m, ‖F a.directions t‖) ≤ g t) →
      ∀ t ∈ Icc 0 T, (∑ a : AcousticCoordinateWord m, ‖J a.directions t‖) ≤
        ((∑ a : AcousticCoordinateWord m, ‖J a.directions 0‖) + ∫ s in 0..t, g s) *
          Real.exp ((S.energyGrowth+B)*t) := by
  obtain ⟨C,hC,hCap⟩ := exists_acousticPrincipal_coordinateMultiplier_bound m G hc hv hG hG₀
  obtain ⟨L,hL,hEnergy⟩ := exists_acousticFinite_regularised_energy_of_bounds basis
  let N := (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize G (m+1)‖)
  refine ⟨acousticFiniteEnergyRemainderBound m C N L S.lowerBound,?_,?_⟩
  · unfold acousticFiniteEnergyRemainderBound
    have hLowerBound := S.lowerBoundNonneg
    positivity
  · exact hEnergy hT S m hm G hc hv (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _)))
      hG₀ hPrincipal hLower C N hC le_rfl hCap

end ChaplyginBlowup.Acoustic
