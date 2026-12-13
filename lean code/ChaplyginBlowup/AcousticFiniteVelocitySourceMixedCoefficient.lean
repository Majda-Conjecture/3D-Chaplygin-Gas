import ChaplyginBlowup.AcousticFiniteWeightFeedback
import ChaplyginBlowup.AcousticFiniteJacobianProduct
import ChaplyginBlowup.AcousticPhysicalFeedbackDecomposition
import ChaplyginBlowup.SmoothBackgroundSobolevTrace

/-! Spatial coefficient data of the remaining prescribed velocity source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 19500000 in
/-- Control the exact derivative-bearing coefficient of the recovered
velocity source by the finite background traces. -/
theorem exists_finiteVelocitySourceMixedCoefficient
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T : ℝ} {m : ℕ} (hm : 5 ≤ m) {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) :
    let I := Icc (0:ℝ) T
    let A (t : I) (x : Space) := vectorDriftMap (γ (t,x)) +
      pressureSkewMap ((2:ℝ) • velocityJacobian v (t,x))
    (∀ t, ContDiff ℝ ∞ (A t)) ∧ HasContinuousBoundedSpatialDerivativesTo 0 A ∧
      ∃ B : ℝ, 0 < B ∧ ∀ (t : I) (w : List (Fin 3)), w.length ≤ m →
        let d := orderedDerivative (w.map axis) (hilbertOperatorEntries basis ∘ A t)
        MemLp d 2 (volume : Measure Space) ∧ lpNorm d 2 volume ≤ B := by
  intro I A
  let L := pressureSkewMap.comp ((2:ℝ) • ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
  let X (t : I) (x : Space) := fderiv ℝ (fun y => v (t,y)) x
  let P := (hilbertOperatorEntries basis).comp vectorDriftMap
  let Q := (hilbertOperatorEntries basis).comp L
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let proj := WithLp.sndL 2 ℝ ℝ Space
  have hF (t : I) : ContDiff ℝ ∞ (F t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hX (t : I) : ContDiff ℝ ∞ (X t) := (hv t).fderiv_right (by simp)
  have hA₁ (t : I) : ContDiff ℝ ∞ (fun x => vectorDriftMap (γ (t,x))) :=
    vectorDriftMap.contDiff.comp (hγ t)
  have hA₂ (t : I) : ContDiff ℝ ∞ (fun x => L (X t x)) := L.contDiff.comp (hX t)
  have hG₃ (t : I) : HasSpatialWeakDerivativesTo (1+2) (fun l => G l t) :=
    fun l e hl => hG t l e (hl.trans_le (by omega))
  have hΓ₂ (t : I) : HasSpatialWeakDerivativesTo (0+2) (fun l => Γ l t) :=
    fun l e hl => hΓ t l e (hl.trans_le (by omega))
  have hFJ : HasContinuousBoundedSpatialDerivativesTo 1 F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G F hF hG₃ hG₀
  have hVJ : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => v (t,x)) := hFJ.map proj hF
  have hΓJ : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : I) x => γ (t,x)) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ _ hγ hΓ₂ hΓ₀
  refine ⟨fun t => (hA₁ t).add (hA₂ t),
    (hΓJ.map vectorDriftMap hγ).add ((hVJ.fderiv hv).map L hX) hA₁ hA₂,?_⟩
  let B₀ := ‖spatialSobolevTraceSize Γ m‖
  let B₁ := (3:ℝ)^(m+1)*(‖proj‖*‖spatialSobolevTraceSize G (m+1)‖)
  let B := 1+‖P‖*B₀+‖Q‖*B₁
  refine ⟨B,by dsimp only [B,B₀,B₁]; positivity,?_⟩
  intro t w hw d
  have hGamma (l : List Space) (hl : l.length ≤ m) :
      (Γ l t : Space → ℝ) =ᵐ[volume] orderedDerivative l (fun x => γ (t,x)) := by
    induction l with
    | nil => exact hΓ₀ t
    | cons e l ih =>
      have hlen : l.length < m := Nat.lt_of_succ_le hl
      have hD : ContDiff ℝ ∞ (orderedDerivative l (fun x => γ (t,x))) := by
        exact contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hγ t).contDiffOn)
      exact (hΓ t l e (hlen.trans (Nat.lt_succ_self m))).ae_eq_fderiv_of_contDiff hD (ih hlen.le)
  let l := w.map axis
  have hlen : l.length ≤ m := by simpa only [l,List.length_map] using hw
  have hγRep := hGamma l hlen
  have hγMem := (Lp.memLp (Γ l t)).ae_eq hγRep
  have hγNorm : lpNorm (orderedDerivative l (fun x => γ (t,x))) 2 volume ≤ B₀ := by
    have hWord := norm_coordinate_traceWord_le_sobolevTraceSize Γ hw w.get
    rw [List.ofFn_get] at hWord
    have hB := ((Γ l).norm_coe_le_norm t).trans hWord
    rwa [Lp.norm_def,eLpNorm_congr_ae hγRep,toReal_eLpNorm hγMem.1] at hB
  have hG₁ (t : I) : HasSpatialWeakDerivativesTo (m+1) (fun l => G l t) :=
    fun l e hl => hG t l e (hl.trans_le (Nat.le_succ _))
  have hV := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace (Nat.succ_le_succ hw) proj G F hF hG₁ hG₀ t
  have hVJ := lpNorm_fderiv_coordinate_le (hv t) w hV.1
  have hXNorm : lpNorm (orderedDerivative l (X t)) 2 volume ≤ B₁ :=
    hVJ.2.trans (hV.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hw)) (by positivity)))
  have hD₁ := orderedDerivative_linearLp P (hγ t) l hγMem
  have hD₂ := orderedDerivative_linearLp Q (hX t) l hVJ.1
  have hD_eq : d = orderedDerivative l (P ∘ fun x => γ (t,x)) + orderedDerivative l (Q ∘ X t) := by
    have hsplit : (hilbertOperatorEntries basis ∘ A t) = (P ∘ fun x => γ (t,x))+(Q ∘ X t) := by
      funext x
      change hilbertOperatorEntries basis (vectorDriftMap (γ (t,x))+L (X t x)) = _
      rw [map_add]
      rfl
    change orderedDerivative l (hilbertOperatorEntries basis ∘ A t) = _
    rw [hsplit]
    funext x
    exact orderedDerivative_add isOpen_univ _ (P.contDiff.comp (hγ t)).contDiffOn
      (Q.contDiff.comp (hX t)).contDiffOn (mem_univ x)
  rw [hD_eq]
  refine ⟨hD₁.1.add hD₂.1,(lpNorm_add_le hD₁.1 (by norm_num)).trans ?_⟩
  exact (add_le_add (hD₁.2.trans (mul_le_mul_of_nonneg_left hγNorm (norm_nonneg _)))
    (hD₂.2.trans (mul_le_mul_of_nonneg_left hXNorm (norm_nonneg _)))).trans (by
      dsimp only [B]; linarith)

end ChaplyginBlowup.Acoustic
