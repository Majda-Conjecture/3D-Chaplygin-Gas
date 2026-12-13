import ChaplyginBlowup.AcousticFiniteFriedrichsEnergyBound
import ChaplyginBlowup.SymmetricSlabApproximation
import ChaplyginBlowup.SymmetricSlabJetEvolution

/-! Construct the uniformly bounded physical Friedrichs trajectories from
finite initial jets and a family of continuous approximations to the source. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14000000 in
/-- Use the actual regularised evolution and a verified finite energy
estimate to construct the bounded approximating family. -/
theorem exists_acousticFinite_boundedFriedrichs_jets_of_lower_action_and_energy
    {T : ℝ} (hT : 0 ≤ T) (S : SymmetricSlabCoefficients T AcousticFibre) {m : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun y => energyPairMap (c (t,y)-1,v (t,y)))
    (hPrincipal : ∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
      S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y)))
    (hLow : ∀ (t : Icc (0:ℝ) T) (Y : List Space → EnergySpace),
      HasSpatialWeakDerivativesTo m Y →
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (Y []))
    {K : ℝ} (hEnergy : AcousticFiniteRegularisedL2Estimate S c v m K)
    (x : List Space → EnergySpace) (hx : HasSpatialWeakDerivativesTo m x)
    (F : ℕ → List Space → ℝ → EnergySpace)
    (hFc : ∀ n (a : AcousticCoordinateWord m), ContinuousOn (F n a.directions) (Icc 0 T))
    (hF : ∀ n t, t ∈ Icc 0 T → HasSpatialWeakDerivativesTo m (fun l => F n l t))
    {M : ℝ} (hM : 0 ≤ M)
    (hFM : ∀ n, (∑ a : AcousticCoordinateWord m, ‖continuousTimeL2 (hFc n a)‖) ≤ M) :
    ∃ (A : ℕ → Icc (0:ℝ) T → Fin 3 → ∀ l : List Space,
        l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
      (J : ℕ → List Space → ℝ → EnergySpace) (V : ℕ → Icc (0:ℝ) T → List Space → EnergySpace)
      (C : ℝ),
      (∀ n i l hl, Continuous (fun t => A n t i l hl)) ∧
      (∀ n (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A n t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) ∧
      (∀ n l,l.length ≤ m → J n l 0 = spatialMollifier n (x l)) ∧
      (∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo m (V n t)) ∧
      (∀ n (t : Icc (0:ℝ) T), V n t [] = S.lower t (spatialMollifier n (J n [] t))) ∧
      (∀ n (t : Icc (0:ℝ) T) (l : List Space) (hl : l.length ≤ m), HasDerivAt (J n l)
        (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A n t i)
          (fun k => spatialMollifierDerivative n (axis i) (J n k t)) l hl) + V n t l + F n l t)) t) ∧
      0 ≤ C ∧ ∀ n (t : Icc (0:ℝ) T) (a : AcousticCoordinateWord m), ‖J n a.directions t‖ ≤ C := by
  classical
  let W := AcousticCoordinateWord m
  let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
  have hZ : z.directions = [] := AcousticCoordinateWord.directions_ofList [] (Nat.zero_le m)
  have hLen (a : W) : a.directions.length ≤ m := by
    simpa only [AcousticCoordinateWord.directions,List.length_map,List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt
  have hF₀c (n : ℕ) : ContinuousOn (F n []) (Icc 0 T) := by simpa only [hZ] using hFc n z
  have hF₀M (n : ℕ) : ‖continuousTimeL2 (hF₀c n)‖ ≤ M := by
    have h := (Finset.single_le_sum (f := fun a : W => ‖continuousTimeL2 (hFc n a)‖)
      (fun _ _ => norm_nonneg _) (mem_univ z)).trans (hFM n)
    simpa only [hZ] using h
  obtain ⟨_,u,_,h₀,_,hU,_⟩ := exists_symmetricSlabApproximation hT S ⊤
    (fun _ _ => by simp only [Submodule.starProjection_top,id_apply]) hF₀c hM hF₀M (x [])
  have hU₀ (n : ℕ) : u n 0 = spatialMollifier n (x []) := by
    simpa only [Submodule.starProjection_top,comp_id] using h₀ n
  have hUD (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (u n)
      (S.regularised ⊤ n t (u n t) + spatialMollifier n (F n [] t)) t := by
    simpa only [Submodule.starProjection_top,comp_id] using hU n t ht
  choose A J hAc hAr _hJ₀ hJi hJw hJD using fun n =>
    exists_acousticFinite_regularised_jets_of_lower_action hT S n m (x []) G hc hv hG hG₀ hPrincipal hLow
      (F n) (hF₀c n) (hF n) (hU₀ n) (hUD n)
  choose V hVw hV₀ hVD using hJD
  have hWeak (n : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun l => J n l t) :=
    fun l e _ => hJw n l e t
  have hInit (n : ℕ) (l : List Space) (hl : l.length ≤ m) : J n l 0 = spatialMollifier n (x l) := by
    rw [hJi n l,SymmetricSlabCoefficients.spatialMollifierJet_eq_of_weakDerivativesTo n m x hx l hl]
  let X₀ := ∑ a : W, ‖x a.directions‖
  let C := (X₀+Real.sqrt T*M)*Real.exp (K*T)
  have hX₀ : 0 ≤ X₀ := sum_nonneg fun _ _ => norm_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨A,J,V,C,hAc,hAr,hInit,hWeak,hVw,hV₀,hVD,hC,?_⟩
  intro n t a
  have hX (n : ℕ) : (∑ a : W, ‖J n a.directions 0‖) ≤ X₀ :=
    sum_le_sum fun a _ => by
      rw [hInit n a.directions (hLen a)]
      exact spatialMollifier_norm_apply_le _ _
  exact (Finset.single_le_sum (f := fun a : W => ‖J n a.directions t‖)
    (fun _ _ => norm_nonneg _) (mem_univ a)).trans
      (hEnergy n (A n) (hAr n) (J n) (F n) (hFc n) (hWeak n)
        (fun s => ⟨V n s,hVw n s,hV₀ n s,hVD n s⟩) (hX n) (hFM n) t t.property)

set_option maxHeartbeats 14000000 in
/-- Each smoothing index solves the actual local acoustic equation with its
own source approximation. The finite uniform bound uses the time L² norms of
the source words and the genuine finite initial derivatives. -/
theorem exists_acousticFinite_boundedFriedrichs_jets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 ≤ T)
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
    (F : ℕ → List Space → ℝ → EnergySpace)
    (hFc : ∀ n (a : AcousticCoordinateWord m), ContinuousOn (F n a.directions) (Icc 0 T))
    (hF : ∀ n t, t ∈ Icc 0 T → HasSpatialWeakDerivativesTo m (fun l => F n l t))
    {M : ℝ} (hM : 0 ≤ M)
    (hFM : ∀ n, (∑ a : AcousticCoordinateWord m, ‖continuousTimeL2 (hFc n a)‖) ≤ M) :
    ∃ (A : ℕ → Icc (0:ℝ) T → Fin 3 → ∀ l : List Space,
        l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
      (J : ℕ → List Space → ℝ → EnergySpace) (V : ℕ → Icc (0:ℝ) T → List Space → EnergySpace)
      (C : ℝ),
      (∀ n i l hl, Continuous (fun t => A n t i l hl)) ∧
      (∀ n (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A n t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) ∧
      (∀ n l,l.length ≤ m → J n l 0 = spatialMollifier n (x l)) ∧
      (∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo m (V n t)) ∧
      (∀ n (t : Icc (0:ℝ) T), V n t [] = S.lower t (spatialMollifier n (J n [] t))) ∧
      (∀ n (t : Icc (0:ℝ) T) (l : List Space) (hl : l.length ≤ m), HasDerivAt (J n l)
        (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A n t i)
          (fun k => spatialMollifierDerivative n (axis i) (J n k t)) l hl) + V n t l + F n l t)) t) ∧
      0 ≤ C ∧ ∀ n (t : Icc (0:ℝ) T) (a : AcousticCoordinateWord m), ‖J n a.directions t‖ ≤ C := by
  obtain ⟨_,_,hLowerJet⟩ := exists_physicalAcousticLower_slice_words_of_background basis
  have hLow (t : Icc (0:ℝ) T) (Y : List Space → EnergySpace) (hY : HasSpatialWeakDerivativesTo m Y) :
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (Y []) := by
    obtain ⟨V,hV,hV₀,_⟩ := hLowerJet hm le_rfl c v G hc hv
      (fun s l e hl => hG s l e (hl.trans_le (Nat.le_succ _))) hG₀ t Y hY
    exact ⟨V,hV,Lp.ext (hV₀.trans (hLower t (Y [])).symm)⟩
  obtain ⟨K,_,hEnergy⟩ := exists_acousticFinite_regularised_normSum_bound_of_timeL2
    basis hT S hm G hc hv hG hG₀ hPrincipal hLower
  exact exists_acousticFinite_boundedFriedrichs_jets_of_lower_action_and_energy hT S G hc hv hG hG₀
    hPrincipal hLow hEnergy x hx F hFc hF hM hFM

end ChaplyginBlowup.Acoustic
