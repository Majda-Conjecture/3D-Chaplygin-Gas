import ChaplyginBlowup.AcousticFinitePrincipal
import ChaplyginBlowup.AcousticFiniteLocalLower
import ChaplyginBlowup.SymmetricSlabFiniteJetEvolution

/-! Apply the finite differentiated Friedrichs equation to the physical
four-component local acoustic system. Its actual principal and lower
terms come from the same background trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
/-- Differentiate the physical Friedrichs trajectory using any verified
weak derivative construction of its actual lower action. -/
theorem exists_acousticFinite_regularised_jets_of_lower_action {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T AcousticFibre) (n m : ℕ) (x : EnergySpace)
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
    (F : List Space → ℝ → EnergySpace) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasSpatialWeakDerivativesTo m (fun l => F l t))
    {u : ℝ → EnergySpace} (h₀ : u 0 = spatialMollifier n x)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u
      (S.regularised ⊤ n t (u t) + spatialMollifier n (F [] t)) t) :
    ∃ (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
      (J : List Space → ℝ → EnergySpace),
      (∀ i l hl, Continuous (fun t => A t i l hl)) ∧
      (∀ (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) ∧
      EqOn (J []) u (Icc 0 T) ∧ (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t)) ∧
      ∀ (t : Icc (0:ℝ) T),
        ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧
          V [] = S.lower t (spatialMollifier n (J [] t)) ∧
          (∀ (l : List Space) (hl : l.length ≤ m), HasDerivAt (J l)
            (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
              (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t) := by
  choose M hMc hMr hMd using fun i : Fin 3 =>
    exists_acousticPrincipal_finiteMultiplier_family m G hc hv hG hG₀ (axis i)
  let A (t : Icc (0:ℝ) T) (i : Fin 3) (l : List Space) (hl : l.length ≤ m) := M i l hl t
  have hA₀ (t : Icc (0:ℝ) T) (i : Fin 3) : A t i [] (Nat.zero_le m) = S.principalOperator t i := by
    ext1 W
    apply Lp.ext
    filter_upwards [hMr i [] (Nat.zero_le m) t W,spatialCoefficientL2_ae (S.principalMemLp t i) W]
      with y hy hy'
    change M i [] (Nat.zero_le m) t W y = spatialCoefficientL2 (S.principalMemLp t i) W y
    rw [hy,hy',hPrincipal t i y]
    rfl
  obtain ⟨J,hJ₀,hJi,hJw,hJd⟩ :=
    S.exists_regularised_finiteJetEvolution hT n m x A hA₀
      (fun t i l hl d => hMd i l hl t d) hLow F hFc hF h₀ hu
  exact ⟨A,J,fun i l hl => hMc i l hl,fun t i l hl W => hMr i l hl t W,hJ₀,hJi,hJw,hJd⟩

set_option maxHeartbeats 6500000 in
/-- The finite spatial derivatives of one physical regularized trajectory,
with the original source and the actual local lower term. The operator
equalities identify the chosen slab coefficients with the physical ones. -/
theorem exists_acousticFinite_regularised_jets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T AcousticFibre) (n m : ℕ) (hm : 5 ≤ m) (x : EnergySpace)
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
    (F : List Space → ℝ → EnergySpace) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasSpatialWeakDerivativesTo m (fun l => F l t))
    {u : ℝ → EnergySpace} (h₀ : u 0 = spatialMollifier n x)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u
      (S.regularised ⊤ n t (u t) + spatialMollifier n (F [] t)) t) :
    ∃ (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
      (J : List Space → ℝ → EnergySpace),
      (∀ i l hl, Continuous (fun t => A t i l hl)) ∧
      (∀ (t : Icc (0:ℝ) T) i l hl (W : EnergySpace),
        (A t i l hl W : Space → AcousticFibre) =ᵐ[volume] fun y =>
          orderedDerivative l (fun z => acousticPrincipal (axis i) (c (t,z)) (v (t,z))) y (W y)) ∧
      EqOn (J []) u (Icc 0 T) ∧ (∀ l, J l 0 = spatialMollifierJet n l x) ∧
      (∀ l e t, IsSpatialWeakDerivative e (J l t) (J (e::l) t)) ∧
      ∀ (t : Icc (0:ℝ) T),
        ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧
          V [] = S.lower t (spatialMollifier n (J [] t)) ∧
          (∀ (l : List Space) (hl : l.length ≤ m), HasDerivAt (J l)
            (spatialMollifier n ((∑ i, finiteOrderedJetProduct (A t i)
              (fun k => spatialMollifierDerivative n (axis i) (J k t)) l hl) + V l + F l t)) t) := by
  have hLow (t : Icc (0:ℝ) T) (Y : List Space → EnergySpace) (hY : HasSpatialWeakDerivativesTo m Y) :
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧ V [] = S.lower t (Y []) := by
    obtain ⟨_,_,hProduct⟩ := exists_physicalAcousticLower_slice_words_of_background basis
    have hG' (s : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo (m+1) (fun l => G l s) :=
      fun l e hl => hG s l e (hl.trans_le (Nat.le_succ _))
    obtain ⟨V,hV,hV₀,_⟩ := hProduct hm le_rfl c v G hc hv hG' hG₀ t Y hY
    exact ⟨V,hV,Lp.ext (hV₀.trans (hLower t (Y [])).symm)⟩
  exact exists_acousticFinite_regularised_jets_of_lower_action hT S n m x
    G hc hv hG hG₀ hPrincipal hLow F hFc hF h₀ hu

end ChaplyginBlowup.Acoustic
