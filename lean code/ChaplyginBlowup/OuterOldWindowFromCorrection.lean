import ChaplyginBlowup.ConjugatingWeightReciprocalTrace
import ChaplyginBlowup.SpatialSobolevTraceBounds
import ChaplyginBlowup.AcousticTimeSubinterval
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.ManuscriptFourierNorm

/-! Pass from the exact Newton correction of a prepared profile to the
ordinary velocity and sound increments on the old physical time interval. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The cost of removing the fixed spatial weight and projecting both
components at order q. None of these factors depends on the layer fields,
the weight radius, the time interval, or the frequency. -/
def outerOldWindowCorrectionCost (q : ℕ) (approximation correction : ℝ) : ℝ :=
  (2:ℝ)^q*(‖acousticVectorL2‖+‖acousticScalarL2‖)*
    ((2:ℝ)^q*(approximation+
      (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)*(correction/Sobolev.angularFourierFactor)))

set_option maxRecDepth 5500 in
set_option maxHeartbeats 3800000 in
theorem exists_oldWindowIncrements_of_weighted_correction
    {S T a R err : ℝ} (hT : 0 ≤ T) (hST : S ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (q : ℕ)
    (parent : Flow) (u base : Icc (0:ℝ) T → Space → AcousticFibre)
    (U : List Space → Trace T EnergySpace) (A : List Space → Trace S EnergySpace)
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hA : ∀ t, HasSpatialWeakDerivativesTo q (fun l => A l t))
    (hCorrection : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (u t x-base t x))
    (hSize : Sobolev.angularFourierFactor*‖spatialSobolevTraceSize U q‖ ≤ err) :
    let e : C(Icc (0:ℝ) S,Icc (0:ℝ) T) := ⟨Set.inclusion (Icc_subset_Icc_right hST),continuous_inclusion _⟩
    let child : Flow := ⟨fun t x => (u (projIcc 0 T hT t) x).snd,
      fun t x => ((u (projIcc 0 T hT t) x).fst+1)⁻¹⟩
    (∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      base (e t) x - energyPairMap ((parent.ρ t x)⁻¹-1,parent.v t x)) →
    ∃ (V : List Space → Trace S (HilbertSpatialL2 Space)) (C : List Space → Trace S (HilbertSpatialL2 ℝ)),
      (∀ t, HasSpatialWeakDerivativesTo q (fun l => V l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo q (fun l => C l t)) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => child.v t x-parent.v t x) ∧
      (∀ t, (C [] t : Space → ℝ) =ᵐ[volume] fun x => (child.ρ t x)⁻¹-(parent.ρ t x)⁻¹) ∧
      ‖spatialSobolevTraceSize V q+spatialSobolevTraceSize C q‖ ≤
        outerOldWindowCorrectionCost q ‖spatialSobolevTraceSize A q‖ err := by
  intro e child hApprox
  obtain ⟨W,hW,hWrep,hWsize⟩ := exists_conjugatingWeight_reciprocal_sobolevTrace hT ha ha' hR U hU
  let D (l : List Space) := A l+(W l).comp e
  let V (l : List Space) := acousticVectorL2.compLeftContinuous ℝ (Icc 0 S) (D l)
  let C (l : List Space) := acousticScalarL2.compLeftContinuous ℝ (Icc 0 S) (D l)
  have hD (t : Icc (0:ℝ) S) : HasSpatialWeakDerivativesTo q (fun l => D l t) :=
    fun l d hl => (hA t l d hl).add (hW q (e t) l d hl)
  have hRep (t : Icc (0:ℝ) S) : (D [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => u (e t) x-energyPairMap ((parent.ρ t x)⁻¹-1,parent.v t x) := by
    filter_upwards [Lp.coeFn_add (A [] t) (W [] (e t)),hApprox t,hWrep (e t),hCorrection (e t)]
      with x hSum h₁ h₂ h₃
    change (A [] t + W [] (e t)) x = _
    rw [hSum,Pi.add_apply,h₁,h₂,h₃,inv_smul_smul₀ (conjugatingWeight_pos a R x).ne']
    abel
  refine ⟨V,C,(fun t l d hl => (hD t l d hl).compLpL (WithLp.sndL 2 ℝ ℝ Space)),
    (fun t l d hl => (hD t l d hl).compLpL (WithLp.fstL 2 ℝ ℝ Space)),?_,?_,?_⟩
  · intro t
    have ht := projIcc_of_mem hT (e t).property
    filter_upwards [acousticVectorL2_ae (D [] t),hRep t] with x hx he
    change acousticVectorL2 (D [] t) x = (u (projIcc 0 T hT (e t:ℝ)) x).snd - parent.v t x
    rw [ht,hx,he] <;> rfl
  · intro t
    have ht := projIcc_of_mem hT (e t).property
    filter_upwards [acousticScalarL2_ae (D [] t),hRep t] with x hx he
    change acousticScalarL2 (D [] t) x = (((u (projIcc 0 T hT (e t:ℝ)) x).fst + 1)⁻¹)⁻¹ - (parent.ρ t x)⁻¹
    rw [ht,hx,he,inv_inv]
    change (u (e t) x).fst-((parent.ρ t x)⁻¹-1) = _
    ring
  · let K := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    let L := (2:ℝ)^q
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have hUSize : ‖spatialSobolevTraceSize U q‖ ≤ err/Sobolev.angularFourierFactor :=
      (le_div_iff₀ Sobolev.angularFourierFactor_pos).2 (by rwa [mul_comm])
    have hWords : ‖spatialSobolevTraceSize D q‖ ≤
        L*(‖spatialSobolevTraceSize A q‖+‖spatialSobolevTraceSize W q‖) := by
      apply spatialSobolevTraceSize_le_of_wordBounds q D (add_nonneg (norm_nonneg _) (norm_nonneg _))
      intro k hk I
      let l := (List.ofFn I).map axis
      have hRestrict : ‖(W l).comp e‖ ≤ ‖W l‖ := by
        apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        exact fun t => (W l).norm_coe_le_norm (e t)
      exact (norm_add_le (A l) ((W l).comp e)).trans (add_le_add
        (norm_coordinate_traceWord_le_sobolevTraceSize A hk I)
        (hRestrict.trans (norm_coordinate_traceWord_le_sobolevTraceSize W hk I)))
    have hData := hWords.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((hWsize q).trans (mul_le_mul_of_nonneg_left hUSize hK))) hL)
    have hv := norm_spatialSobolevTraceSize_map_le q acousticVectorL2 D
    have hc := norm_spatialSobolevTraceSize_map_le q acousticScalarL2 D
    calc
      _ ≤ ‖spatialSobolevTraceSize V q‖+‖spatialSobolevTraceSize C q‖ := norm_add_le _ _
      _ ≤ L*(‖acousticVectorL2‖*‖spatialSobolevTraceSize D q‖)+
            L*(‖acousticScalarL2‖*‖spatialSobolevTraceSize D q‖) := add_le_add hv hc
      _ = (L*(‖acousticVectorL2‖+‖acousticScalarL2‖))*‖spatialSobolevTraceSize D q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hData (mul_nonneg hL (add_nonneg (norm_nonneg _) (norm_nonneg _)))

end ChaplyginBlowup.Acoustic
