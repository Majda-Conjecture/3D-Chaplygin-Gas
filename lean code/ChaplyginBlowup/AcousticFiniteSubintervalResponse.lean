import ChaplyginBlowup.AcousticFiniteLocalStrongSolution
import ChaplyginBlowup.AcousticFinitePhysicalSlab
import ChaplyginBlowup.AcousticTimeSubinterval

/-! The same finite acoustic growth constant for every translated
subinterval of the original physical slab. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10500000 in
/-- The actual local Cauchy solutions on all closed subintervals have a
common growth constant depending on the original finite background.
The initial data, forcing, start time and length are chosen afterwards. -/
theorem exists_acousticFinite_physicalSubintervalResponse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun y => energyPairMap (c (t,y)-1,v (t,y))) :
    ∃ S : SymmetricSlabCoefficients T AcousticFibre,
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (u : EnergySpace), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (u y)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (had : a+d ≤ T),
        AcousticFiniteLocalStrongResponse hd (S.onTimeSubinterval ha had)
          (fun z => c (a+z.1,z.2)) (fun z => v (a+z.1,z.2)) m K := by
  have hG₃ (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 3 (fun l => G l t) := by
    intro l e hl
    exact hG t l e (hl.trans_le (by omega))
  obtain ⟨S,hP,hL⟩ := exists_physicalAcousticSlab_of_finite_background hT G hc hv hG₃ hG₀
  obtain ⟨C,hC,hCap⟩ := exists_acousticPrincipal_coordinateMultiplier_bound m G hc hv hG hG₀
  obtain ⟨L,hL₀,hEnergy⟩ := exists_acousticFinite_regularised_energy_of_bounds basis
  let N := (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize G (m+1)‖)
  let K := S.energyGrowth+acousticFiniteEnergyRemainderBound m C N L S.lowerBound
  have hK : 0 ≤ K := by
    dsimp only [K,acousticFiniteEnergyRemainderBound,N]
    have hg := S.energyGrowth_nonneg
    have hlower := S.lowerBoundNonneg
    positivity
  refine ⟨S,hP,hL,K,hK,?_⟩
  intro a d ha hd had
  let e := slabTimeEmbedding ha had
  let H (l : List Space) : Trace d EnergySpace := (G l).comp e
  let c' (z : SpaceTime) := c (a+z.1,z.2)
  let v' (z : SpaceTime) := v (a+z.1,z.2)
  let S' := S.onTimeSubinterval ha had
  have hc' (t : Icc (0:ℝ) d) : ContDiff ℝ ∞ (fun y => c' (t,y)) := hc (e t)
  have hv' (t : Icc (0:ℝ) d) : ContDiff ℝ ∞ (fun y => v' (t,y)) := hv (e t)
  have hH (t : Icc (0:ℝ) d) : HasSpatialWeakDerivativesTo (m+2) (fun l => H l t) := hG (e t)
  have hH₀ (t : Icc (0:ℝ) d) : (H [] t : Space → AcousticFibre) =ᵐ[volume]
      fun y => energyPairMap (c' (t,y)-1,v' (t,y)) := hG₀ (e t)
  have hP' (t : Icc (0:ℝ) d) (i : Fin 3) (y : Space) :
      S'.principal t i y = acousticPrincipal (axis i) (c' (t,y)) (v' (t,y)) := hP (e t) i y
  have hL' (t : Icc (0:ℝ) d) (u : EnergySpace) :
      (S'.lower t u : Space → AcousticFibre) =ᵐ[volume] fun y =>
        acousticLower (divergence (fun z => v' (t,z)) y) (gradient (fun z => c' (t,z)) y)
          (velocityJacobian v' (t,y)) (u y) := hL (e t) u
  have hN : (3:ℝ)^(m+1)*(1+‖spatialSobolevTraceSize H (m+1)‖) ≤ N :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (norm_spatialSobolevTraceSize_comp_le e G (m+1)))
      (by positivity)
  have hE : AcousticFiniteRegularisedEnergyEstimate S' c' v' m K :=
    hEnergy hd.le S' m hm H hc' hv' (fun t l f hf => hH t l f (hf.trans_le (Nat.le_succ _)))
      hH₀ hP' hL' C N hC hN (fun t i b A hA => hCap (e t) i b A hA)
  exact exists_acousticFinite_localStrongSolution_of_regularised_bound basis hd S' hm H hc' hv' hH hH₀
    hP' hL' (acousticFinite_regularised_timeL2_estimate hd.le hK hE)

set_option maxHeartbeats 13000000 in
/-- Closed time acoustic solutions of each fixed order with one local
response bound on every translated subinterval of the original slab. -/
theorem exists_acousticFinite_fixedSubintervalResponse {T : ℝ} (hT : 0 ≤ T) (m : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => c (t,y)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => v (t,y)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun y => energyPairMap (c (t,y)-1,v (t,y))) :
    ∃ S : SymmetricSlabCoefficients T AcousticFibre,
      (∀ (t : Icc (0:ℝ) T) (i : Fin 3) y,
        S.principal t i y = acousticPrincipal (axis i) (c (t,y)) (v (t,y))) ∧
      (∀ (t : Icc (0:ℝ) T) (u : EnergySpace), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
        fun y => acousticLower (divergence (fun z => v (t,z)) y) (gradient (fun z => c (t,z)) y)
          (velocityJacobian v (t,y)) (u y)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (had : a+d ≤ T),
        AcousticFiniteLocalStrongResponse hd (S.onTimeSubinterval ha had)
          (fun z => c (a+z.1,z.2)) (fun z => v (a+z.1,z.2)) m K := by
  have hG₃ (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 3 (fun l => G l t) :=
    fun l e hl => hG t l e (hl.trans_le (by omega))
  have hG₂ (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo (m+2) (fun l => G l t) :=
    fun l e hl => hG t l e (hl.trans_le (Nat.le_succ _))
  obtain ⟨S,hP,hS⟩ := exists_physicalAcousticSlab_of_finite_background hT G hc hv hG₃ hG₀
  obtain ⟨C,hC,hCap⟩ := exists_acousticPrincipal_coordinateMultiplier_bound m G hc hv hG₂ hG₀
  obtain ⟨N,hN,hWords⟩ := exists_physicalAcousticLower_fixed_slice_words m G hc hv hG hG₀
  let L := (2:ℝ)^m*N
  let K := S.energyGrowth+(Fintype.card (AcousticCoordinateWord m):ℝ)*(3*((2:ℝ)^m*C)+L+S.lowerBound)
  have hL : 0 ≤ L := mul_nonneg (by positivity) hN
  have hK : 0 ≤ K := by
    dsimp only [K]
    have hG := S.energyGrowth_nonneg
    have hS := S.lowerBoundNonneg
    positivity
  refine ⟨S,hP,hS,K,hK,?_⟩
  intro a d ha hd had
  let I := Icc (0:ℝ) d
  let e := slabTimeEmbedding ha had
  let H (l : List Space) : Trace d EnergySpace := (G l).comp e
  let c' (z : SpaceTime) := c (a+z.1,z.2)
  let v' (z : SpaceTime) := v (a+z.1,z.2)
  let S' := S.onTimeSubinterval ha had
  have hc' (t : I) : ContDiff ℝ ∞ (fun y => c' (t,y)) := hc (e t)
  have hv' (t : I) : ContDiff ℝ ∞ (fun y => v' (t,y)) := hv (e t)
  have hH (t : I) : HasSpatialWeakDerivativesTo (m+2) (fun l => H l t) := hG₂ (e t)
  have hH₀ (t : I) : (H [] t : Space → AcousticFibre) =ᵐ[volume]
      fun y => energyPairMap (c' (t,y)-1,v' (t,y)) := hG₀ (e t)
  have hP' (t : I) (i : Fin 3) (y : Space) :
      S'.principal t i y = acousticPrincipal (axis i) (c' (t,y)) (v' (t,y)) := hP (e t) i y
  have hW (t : I) (X : List Space → EnergySpace) (hX : HasSpatialWeakDerivativesTo m X) :
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧ V [] = S'.lower t (X []) ∧
        ∀ {M : ℝ}, 0 ≤ M → (∀ j ≤ m, spatialWordMaximum X j ≤ M) →
          ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤ L*M := by
    obtain ⟨V,hV,hV₀,hVb⟩ := hWords (e t) X hX
    refine ⟨V,hV,Lp.ext (hV₀.trans (hS (e t) (X [])).symm),?_⟩
    intro M hM hXb w hw
    exact (hVb hXb w hw).trans (by
      rw [show L*M = (2:ℝ)^m*(N*M) by simp only [L,mul_assoc]]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hN hM))
  have hEnergy : AcousticFiniteRegularisedEnergyEstimate S' c' v' m K := by
    apply acousticFinite_regularised_energy_of_lower_word_bound hd.le S' m hP' hC hL
      (fun t i w A hA => hCap (e t) i w A hA)
    intro t X hX M hM hXb
    obtain ⟨V,hV,hV₀,hVb⟩ := hW t X hX
    refine ⟨V,hV,hV₀,?_⟩
    intro w
    exact hVb hM hXb (List.ofFn w.2) (by
      simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp w.1.isLt)
  exact exists_acousticFinite_localStrongSolution_of_lower_words hd S' H hc' hv' hH hH₀ hP'
    L hL hW (acousticFinite_regularised_timeL2_estimate hd.le hK hEnergy)

end ChaplyginBlowup.Acoustic
