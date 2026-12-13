import ChaplyginBlowup.AcousticSoundEnergyTraceReadout
import ChaplyginBlowup.AcousticFiniteSoundPowerTraceBudget
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! The pressure estimate may use the kinetic trace, while the norm
in the recurrence measures the physical acoustic pair. This
conversion uses a high coefficient norm only on the fixed field norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 18500000 in
/-- Compare the actual symmetric and kinetic pairs using only finite
coefficient control, with high background on the fixed low field. -/
theorem exists_soundPowerPair_finiteSobolev_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T P p : ℝ}, 2 ≤ P → |p| ≤ 3 → ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (c : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let c₀ (t : I) (x : Space) := c (t,x)
    (∀ t, ContDiff ℝ ∞ (c₀ t)) → (∀ t x, c₀ t x ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T SpatialL2) (W V : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) →
    let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let A (t : I) (x : Space) := ContinuousLinearMap.id ℝ AcousticFibre+((c₀ t x)^p-1) • P₀
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), V [] t x = A t x (W [] t x)) →
    HasContinuousBoundedSpatialDerivativesTo m A →
    ∀ {N₀ N₁ S : ℝ}, 0 < N₀ → 0 < N₁ → 0 ≤ S →
    (∀ I : List (Fin 3), I.length ≤ b → ∀ t x,
      ‖orderedDerivative (I.map axis) (A t) x‖ ≤ S) →
    (∀ t (I : List (Fin 3)), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) (fun x => c₀ t x-1)) 2 (volume : Measure Space)) →
    (∀ t (I : List (Fin 3)), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) (fun x => c₀ t x-1)) 2 volume ≤ N₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ m →
      lpNorm (orderedDerivative (I.map axis) (fun x => c₀ t x-1)) 2 volume ≤ N₁) →
    let L (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let H (n : ℕ) := P^(4*(n+1))*Real.exp (8*((n:ℝ)+1)^3)*(3:ℝ)^n
    let M := (1+(2:ℝ)^b)*S
    ‖coupledSobolevTraceSize b U V‖ ≤ (1+(2:ℝ)^b*M)*L b ∧
    ‖coupledSobolevTraceSize m U V‖ ≤ L m+(2:ℝ)^m*(M*L b+S*L m+
      (2:ℝ)^m*C*((H m*N₁)*L b+(H b*N₀)*L m)) := by
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  obtain ⟨C,hC,hPow⟩ := exists_tame_soundPower_finiteSobolev_traceBound B
    (ContinuousLinearMap.id ℝ AcousticFibre) P₀
  refine ⟨C,hC,?_⟩
  intro T P p hP hp b m hb hbm c I c₀ hc hRange U W V hW hV P₁ A hRep hJets
    N₀ N₁ S hN₀ hN₁ hS hLow hMem hBound₀ hBound₁ L H M
  have hMax (j : ℕ) (t : I) {k : ℕ} (hk : k ≤ j) :
      spatialWordMaximum (fun l => W l t) k ≤ L j := by
    apply Finset.sup'_le
    intro α _
    let l := (List.ofFn α).map axis
    exact ((W l).norm_coe_le_norm t).trans
      ((norm_coordinate_traceWord_le_sobolevTraceSize W hk α).trans
        (norms_le_coupledSobolevTraceSize j U W).2)
  obtain ⟨hFixed,hHigh⟩ := hPow hP hp hb hbm c₀ hc hRange W V hW hV
    hRep hJets hN₀ hN₁ (norm_nonneg (coupledSobolevTraceSize b U W))
    (norm_nonneg (coupledSobolevTraceSize m U W)) hS hLow hMem hBound₀ hBound₁
    (fun t k hk => hMax b t hk) (fun t k hk => hMax m t hk)
  have hFixed' : ‖spatialSobolevTraceSize V b‖ ≤ (2:ℝ)^b*(M*L b) := by
    apply spatialSobolevTraceSize_le_of_wordBounds b V (by dsimp only [M]; positivity)
    intro k hk α
    exact hFixed (List.ofFn α) (by simpa only [List.length_ofFn] using hk)
  have hHigh' : ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*(M*L b+S*L m+
      (2:ℝ)^m*C*((H m*N₁)*L b+(H b*N₀)*L m)) := by
    apply spatialSobolevTraceSize_le_of_wordBounds m V (by dsimp only [M,H]; positivity)
    intro k hk α
    exact hHigh (List.ofFn α) (by simpa only [List.length_ofFn] using hk)
  refine ⟨(norm_coupledSobolevTraceSize_le b U V).trans ?_,
    (norm_coupledSobolevTraceSize_le m U V).trans ?_⟩
  · exact (add_le_add (norms_le_coupledSobolevTraceSize b U W).1 hFixed').trans_eq (by ring)
  · exact add_le_add (norms_le_coupledSobolevTraceSize m U W).1 hHigh'

end ChaplyginBlowup.Acoustic
