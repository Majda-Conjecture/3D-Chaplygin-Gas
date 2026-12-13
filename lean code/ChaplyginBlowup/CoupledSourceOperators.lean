import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.L2MeasureComparison
import ChaplyginBlowup.L2OperatorFieldLimits

/-! The general coupled operator uses the actual unweighted and mass
L² representatives for its forcing and velocity. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 9400000 in
theorem exists_coupledSourceOperators {T L C M K : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (ρ : SpaceTime → ℝ)
    (A Ω : SpaceTime → Space →L[ℝ] Space) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let ν := slabMassMeasure T ρ
    let V := MassSlabL2 T ρ
    ν ≤ ENNReal.ofReal C • μ → μ ≤ ENNReal.ofReal L • ν →
    ∀ (hA : MemLp A ⊤ μ) (hΩ : MemLp Ω ⊤ μ),
      (∀ᵐ z ∂μ, ‖A z‖ ≤ M) → (∀ᵐ z ∂μ, ‖Ω z‖ ≤ K) →
      ∃ (F : SlabEnergy T →L[ℝ] V) (B : V →L[ℝ] SlabEnergy T) (P : SlabEnergy T →L[ℝ] V),
        ‖F‖ ≤ Real.sqrt C ∧ ‖B‖ ≤ M*Real.sqrt L ∧ ‖P‖ ≤ Real.sqrt C*K ∧
        (∀ f : SlabEnergy T, (F f : SpaceTime → Space) =ᵐ[ν] fun z => (f z).snd) ∧
        (∀ u : V, (B u : SpaceTime → AcousticFibre) =ᵐ[μ]
          fun z => energyPairMap (0,-A z (u z))) ∧
        ∀ Z : SlabEnergy T, (P Z : SpaceTime → Space) =ᵐ[ν] fun z => -Ω z ((Z z).snd) := by
  intro μ ν V hMass hVol hA hΩ hAb hΩb
  let U := Lp Space 2 μ
  obtain ⟨S,hS,hSrep⟩ := exists_L2_measureComparison (E := Space) hC hMass
  obtain ⟨R,hR,hRrep⟩ := exists_L2_measureComparison (E := Space) hL hVol
  have hAc : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hMass
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let E := energyPairMap.comp (inr ℝ ℝ Space)
  let Q' : SlabEnergy T →L[ℝ] U := Q.compLpL 2 μ
  let E' : U →L[ℝ] SlabEnergy T := E.compLpL 2 μ
  have hQ : ‖Q‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y
  have hE : ‖E‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro y
    change ‖energyPairMap (0,y)‖ ≤ 1*‖y‖
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:ℝ)‖^2+‖y‖^2) ≤ 1*‖y‖
    simp
  have hQ' : ‖Q'‖ ≤ 1 := (Q.norm_compLpL_le (p := 2) (μ := μ)).trans hQ
  have hE' : ‖E'‖ ≤ 1 := (E.norm_compLpL_le (p := 2) (μ := μ)).trans hE
  let A' := boundedL2Multiplier hA
  let Ω' := boundedL2Multiplier hΩ
  have hA' : ‖A'‖ ≤ M := boundedL2Multiplier_norm_le hA hM hAb
  have hΩ' : ‖Ω'‖ ≤ K := boundedL2Multiplier_norm_le hΩ hK hΩb
  let F := S.comp Q'
  let B := -(E'.comp (A'.comp R))
  let P := -(S.comp (Ω'.comp Q'))
  refine ⟨F,B,P,?_,?_,?_,?_,?_,?_⟩
  · exact ((opNorm_comp_le S Q').trans (mul_le_mul hS hQ' (norm_nonneg _) (Real.sqrt_nonneg _))).trans_eq (mul_one _)
  · rw [show ‖B‖ = ‖E'.comp (A'.comp R)‖ from norm_neg _]
    exact ((opNorm_comp_le E' _).trans (mul_le_mul hE'
      ((opNorm_comp_le A' R).trans (mul_le_mul hA' hR (norm_nonneg _) hM))
      (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)
  · rw [show ‖P‖ = ‖S.comp (Ω'.comp Q')‖ from norm_neg _]
    exact (opNorm_comp_le S _).trans (mul_le_mul hS
      (((opNorm_comp_le Ω' Q').trans (mul_le_mul hΩ' hQ' (norm_nonneg _) hK)).trans_eq (mul_one _))
      (norm_nonneg _) (Real.sqrt_nonneg _))
  · intro f
    filter_upwards [hSrep (Q' f),hAc.ae_le (Q.coeFn_compLpL (p := 2) (μ := μ) f)] with z hz hf
    exact hz.trans hf
  · intro u
    have h := Lp.coeFn_neg (E' (A' (R u)))
    filter_upwards [h,E.coeFn_compLpL (p := 2) (μ := μ) (A' (R u)),boundedL2Multiplier_ae hA (R u),hRrep u]
      with z hB hE₁ hA₁ hR₁
    change (B u) z = energyPairMap (0,-A z (u z))
    change (B u) z = -(E' (A' (R u)) z) at hB
    rw [hB,hE₁,hA₁,hR₁]
    change -energyPairMap (0,A z (u z)) = _
    simpa only [Prod.neg_mk,neg_zero] using (map_neg energyPairMap ((0:ℝ),A z (u z))).symm
  · intro Z
    have h := Lp.coeFn_neg (S (Ω' (Q' Z)))
    filter_upwards [h,hSrep (Ω' (Q' Z)),hAc.ae_le (boundedL2Multiplier_ae hΩ (Q' Z)),
      hAc.ae_le (Q.coeFn_compLpL (p := 2) (μ := μ) Z)] with z hp hs hΩ₁ hq₁
    change (P Z) z = -Ω z ((Z z).snd)
    change (P Z) z = -(S (Ω' (Q' Z)) z) at hp
    change (Ω' (Q' Z)) z = Ω z ((Q' Z) z) at hΩ₁
    change (Q' Z) z = (Z z).snd at hq₁
    rw [hp,hs,hΩ₁,hq₁]

end ChaplyginBlowup.Acoustic
