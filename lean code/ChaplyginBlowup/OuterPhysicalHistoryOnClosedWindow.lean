import ChaplyginBlowup.ManuscriptHistorySingleLayerBound
import ChaplyginBlowup.ManuscriptFourierNorm
import ChaplyginBlowup.SoundEulerRepresentation

/-! The manuscript history bound on the physical velocity and reciprocal
density of one specified pair, including the old terminal time. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

theorem exists_physical_oldWindow_of_split_profile {T a R freq err : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (q : ℕ)
    (u₀ u : Icc (0:ℝ) T → Space → AcousticFibre) (Y : List Space → Trace T EnergySpace)
    (hY : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => Y l t))
    (hw : ∀ t, (Y [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (u t x-u₀ t x))
    (hSize : angularFourierFactor*‖spatialSobolevTraceSize Y q‖ ≤ err) :
    let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
      fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
    ∀ {S leading mean : ℝ} (hS : 0 ≤ S) (hST : S ≤ T), 4 ≤ freq →
          let j (t : Icc (0:ℝ) S) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
          let L := (2:ℝ)^(q+1)*(2:ℝ)^q
          let Wgt := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
          ∀ (parent : Flow) (Aold : List Space → Trace S EnergySpace),
          (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Aold l t)) →
          (∀ t, (Aold [] t : Space → AcousticFibre) =ᵐ[volume]
            fun x => u₀ (j t) x-flowSoundField parent (t,x)) →
          ‖spatialSobolevTraceSize Aold q‖ ≤ leading+mean →
          L*leading ≤ freq^(-2:ℝ) → L*mean ≤ freq^(-7/4:ℝ) →
          L*(Wgt*(err/angularFourierFactor)) ≤ freq^(-3:ℝ) →
          ∃ (Csrc : List Space → Trace S (HilbertSpatialL2 ℝ)) (V : List Space → Trace S (HilbertSpatialL2 Space)),
            (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Csrc l t)) ∧
            (∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t)) ∧
            (∀ t, (Csrc [] t : Space → ℝ) =ᵐ[volume] fun x => (flow.ρ t x)⁻¹-(parent.ρ t x)⁻¹) ∧
            (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => flow.v t x-parent.v t x) ∧
            ‖spatialSobolevTraceSize Csrc q‖+‖spatialSobolevTraceSize V q‖ ≤ freq⁻¹ := by
  intro flow S leading mean hS hST hf₄ j L Wgt parent Aold hA hRepA hMass hLead hMean hPay
  have hTrace : ‖spatialSobolevTraceSize Y q‖ ≤
      err/angularFourierFactor :=
    (le_div_iff₀ angularFourierFactor_pos).mpr ((mul_comm _ _).trans_le hSize)
  obtain ⟨B,V,hB,hV,hBr,hVr,cost⟩ := exists_manuscriptHistorySingleLayerBound hS hST ha ha' hR hf₄ q
    (fun t x => flowSoundField parent (t,x)) u₀ u Aold Y hA hY hRepA hw hMass hLead hMean
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTrace (show 0 ≤ Wgt by dsimp only [Wgt]; positivity))
      (show 0 ≤ L by dsimp only [L]; positivity)).trans hPay)
  refine ⟨B,V,hB,hV,?_,?_,cost⟩
  · intro t
    filter_upwards [hBr t] with x hx
    change B [] t x = (((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹)⁻¹-(parent.ρ t x)⁻¹
    rw [projIcc_of_mem hT.le (j t).property,inv_inv]
    change B [] t x = (u (j t) x).fst-((parent.ρ t x)⁻¹-1) at hx
    linarith only [hx]
  · intro t
    filter_upwards [hVr t] with x hx
    change V [] t x = (u (projIcc 0 T hT.le (t:ℝ)) x).snd-parent.v t x
    rw [projIcc_of_mem hT.le (j t).property]
    exact hx

end ChaplyginBlowup.Acoustic
