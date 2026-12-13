import ChaplyginBlowup.SeedPreparedPositiveTime
import ChaplyginBlowup.SoundMeanPreparedSlab
import ChaplyginBlowup.SoundPhysicalRHSUniformTrace

/-! On the actual prepared base the spatial coefficients of the mean
equation carry one Mach factor. Their actual time derivatives carry
two. The Hilbert bounds and all coefficients use the same closed traces. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open Seed TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 13000000 in
theorem exists_meanSoundSlab_of_preparedGevrey (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ L E C R : ℝ, 0 < L ∧ 0 < E ∧ 0 < C ∧ 0 < R ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ →
        let I := Icc (0:ℝ) T
        ∀ (Z : List (Fin 3) → Trace T Cᵇ) (V D : List (Fin 3) → Trace T H),
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ F : I → Cᵇ,
            (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
          (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
            gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
          let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
          ∃ (F : List (Fin 3) → Trace T Cᵇ) (S : SymmetricSlabCoefficients T AcousticFibre),
            (∀ l t x, F l t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (Z l)) (F l t) I t) ∧
            (∀ t : I, SpatialGevreySup (Z [] t : Space → AcousticFibre) (L*μ) R ∧
              SpatialGevreySup (F [] t : Space → AcousticFibre) (E*μ^2) R) ∧
            (∀ t i x, S.principal t i x = soundPrincipal (axis i) (W t x)) ∧
            (∀ t (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume] fun x =>
              linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (u x)) ∧
            S.energyGrowth ≤ C*μ := by
  obtain ⟨G,hG,hSup⟩ := exists_SpatialGevreySup_of_L2 (F := AcousticFibre)
  let R := 4*r⁻¹
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have hR : 0 < R := mul_pos (by norm_num) hr'
  let K := G*(1+8*r⁻¹+(4*r⁻¹)^2*4)
  have hK : 0 < K := by dsimp only [K]; positivity
  let L := K*M
  let E := K*A
  have hL : 0 < L := mul_pos hK hM
  have hE : 0 < E := mul_pos hK hA
  let G₀ := (∑ i : Fin 3, ‖soundPrincipal (axis i)‖*‖axis i‖/2)+
    ‖linearSoundLowerFromSpatialDerivative‖
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
  let C := 1+G₀*(3*L*R)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hG₀ (by positivity))
  refine ⟨L,E,C,R,hL,hE,hC,hR,?_⟩
  intro T μ hT hμ I Z V D hSpace hV hD hTime hGevrey W
  choose U hU using fun l => exists_soundPhysicalRHS_uniformTrace Z l
  choose F hF hFt using hTime
  have hUt (l : List (Fin 3)) (t : I) :
      HasDerivWithinAt (traceExtension hT.le (Z l)) (U l t) I t := by
    have he : F l t = U l t := BoundedContinuousFunction.ext fun x =>
      (hF l t x).trans (hU l t x).symm
    rw [← he]
    exact hFt l t
  have hUS (l : List (Fin 3)) (t : I) (x : Space) :
      HasFDerivAt (U l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => U (i::l) t x)) x :=
    hasFDerivAt_soundTimeJet_spatial hT Z (fun l t => U l t) hSpace hUt l t x
  have hState (t : I) : ContDiff ℝ ∞ (Z [] t : Space → AcousticFibre) :=
    soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hTimeState (t : I) : ContDiff ℝ ∞ (U [] t : Space → AcousticFibre) :=
    soundSpatialJets_contDiff _ (fun l x => hUS l t x) []
  have hPrimal (t : I) : SpatialGevreyL2 (Z [] t : Space → AcousticFibre) (M*μ) r⁻¹ := by
    refine spatialGevreyL2_of_physicalWords b hr _ (fun l => V l t) ?_ (fun N => (hGevrey t N).1)
    intro l
    exact (hV l t).trans (Eventually.of_forall fun x => congrFun
      (soundSpatialJets_eq_orderedDerivative _ (fun j y => hSpace j t y) l) x)
  have hTangent (t : I) : SpatialGevreyL2 (U [] t : Space → AcousticFibre) (A*μ^2) r⁻¹ := by
    refine spatialGevreyL2_of_physicalWords b hr _ (fun l => D l t) ?_ (fun N => (hGevrey t N).2)
    intro l
    exact (hD l t).trans (Eventually.of_forall fun x => (hU l t x).symm.trans (congrFun
      (soundSpatialJets_eq_orderedDerivative _ (fun j y => hUS j t y) l) x))
  have hPS (t : I) : SpatialGevreySup (Z [] t : Space → AcousticFibre) (L*μ) R := by
    simpa only [L,K,R,mul_assoc] using hSup (mul_nonneg hM.le hμ.le) hr'.le (hState t) (hPrimal t)
  have hTS (t : I) : SpatialGevreySup (U [] t : Space → AcousticFibre) (E*μ^2) R := by
    simpa only [E,K,R,mul_assoc] using hSup (mul_nonneg hA.le (sq_nonneg μ)) hr'.le (hTimeState t) (hTangent t)
  have h0 (t : I) (x : Space) : ‖Z [] t x‖ ≤ L*μ ∧ ‖U [] t x‖ ≤ E*μ^2 := by
    constructor
    · simpa only [List.map_nil,orderedDerivative,List.length_nil,Nat.factorial_zero,
        Nat.cast_one,pow_zero,one_pow,mul_one] using hPS t [] x
    · simpa only [List.map_nil,orderedDerivative,List.length_nil,Nat.factorial_zero,
        Nat.cast_one,pow_zero,one_pow,mul_one] using hTS t [] x
  have h1 (i : Fin 3) (t : I) (x : Space) : ‖Z [i] t x‖ ≤ (L*R)*μ ∧ ‖U [i] t x‖ ≤ (E*R)*μ^2 := by
    have hs := congrFun (soundSpatialJets_eq_orderedDerivative _ (fun l y => hSpace l t y) [i]) x
    have hu := congrFun (soundSpatialJets_eq_orderedDerivative _ (fun l y => hUS l t y) [i]) x
    rw [hs,hu]
    constructor
    · exact (hPS t [i] x).trans_eq (by simp only [List.length_cons,List.length_nil,Nat.zero_add,pow_one,
        Nat.factorial_one,Nat.cast_one,one_pow,mul_one]; ring)
    · exact (hTS t [i] x).trans_eq (by simp only [List.length_cons,List.length_nil,Nat.zero_add,pow_one,
        Nat.factorial_one,Nat.cast_one,one_pow,mul_one]; ring)
  obtain ⟨S,hARep,hBRep,hEnergy⟩ := exists_meanSoundSlab_of_closedSoundJets hT
    (mul_nonneg hL.le hμ.le) (mul_nonneg (mul_nonneg hL.le hR.le) hμ.le)
    (mul_nonneg hE.le (sq_nonneg μ)) (mul_nonneg (mul_nonneg hE.le hR.le) (sq_nonneg μ))
    (fun l t => Z l t) (fun l t => U l t) hSpace hUt h0 h1
  refine ⟨U,S,hU,hUt,fun t => ⟨hPS t,hTS t⟩,hARep,hBRep,?_⟩
  rw [hEnergy]
  change G₀*(3*(L*R*μ)) ≤ C*μ
  calc
    _ = (G₀*(3*L*R))*μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hμ.le

end ChaplyginBlowup.Acoustic
