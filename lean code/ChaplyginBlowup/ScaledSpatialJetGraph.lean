import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.ManuscriptFourierNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A complete real spatial Sobolev space in the norm of the manuscript.
The finite coordinates are actual weak jets after their Fourier weights
have been attached. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace
namespace ChaplyginBlowup.Sobolev

abbrev SpatialJetIndex (m : ℕ) := Σ k : Fin (m+1), Fin k.val → Fin 3

def spatialJetIndexCons {m : ℕ} (i : Fin 3) (w : SpatialJetIndex m) (hw : w.1.val < m) :
    SpatialJetIndex m := ⟨⟨w.1.val+1,Nat.succ_lt_succ hw⟩,Fin.cons i w.2⟩

def spatialJetNormFactor (freq : ℝ) (m : ℕ) (w : SpatialJetIndex m) : ℝ :=
  angularFourierFactor * Real.sqrt (m.choose w.1.val) * freq⁻¹^w.1.val

theorem spatialJetNormFactor_pos {freq : ℝ} (hf : 0 < freq) (m : ℕ) (w : SpatialJetIndex m) :
    0 < spatialJetNormFactor freq m w := by
  have hc : 0 < (m.choose w.1.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ w.1.isLt)
  exact mul_pos (mul_pos angularFourierFactor_pos (Real.sqrt_pos.2 hc)) (pow_pos (inv_pos.mpr hf) _)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

abbrev SpatialJetCoordinates (K : Type*) [NormedAddCommGroup K] (m : ℕ) :=
  PiLp 2 (fun _ : SpatialJetIndex m => HilbertSpatialL2 K)

def spatialJetRead (freq : ℝ) (m : ℕ) (w : SpatialJetIndex m) :
    SpatialJetCoordinates K m →L[ℝ] HilbertSpatialL2 K :=
  (spatialJetNormFactor freq m w)⁻¹ • PiLp.proj 2 (fun _ : SpatialJetIndex m => HilbertSpatialL2 K) w

/-- Each coordinate of the Hilbert product holds the indicated spatial
derivative, with its positive frequency and binomial normalization. -/
def scaledSpatialJetGraph (freq : ℝ) (m : ℕ) : Submodule ℝ (SpatialJetCoordinates K m) where
  carrier := {U | ∀ (w : SpatialJetIndex m) (hw : w.1.val < m) (i : Fin 3),
    IsSpatialWeakDerivative (axis i) (spatialJetRead freq m w U)
      (spatialJetRead freq m (spatialJetIndexCons i w hw) U)}
  zero_mem' := by
    intro w hw i φ
    simp
  add_mem' := by
    intro U V hU hV w hw i
    simpa only [map_add] using (hU w hw i).add (hV w hw i)
  smul_mem' := by
    intro a U hU w hw i φ
    simp only [map_smul,real_inner_smul_left]
    rw [hU w hw i φ,mul_neg]

omit [CompleteSpace K] in
theorem isClosed_scaledSpatialJetGraph (freq : ℝ) (m : ℕ) :
    IsClosed (scaledSpatialJetGraph (K := K) freq m : Set (SpatialJetCoordinates K m)) := by
  have he : (scaledSpatialJetGraph (K := K) freq m : Set (SpatialJetCoordinates K m)) =
      ⋂ (w : SpatialJetIndex m) (hw : w.1.val < m) (i : Fin 3) (φ : SpatialTest K),
        {U | ⟪spatialJetRead freq m (spatialJetIndexCons i w hw) U,spatialTestL2 φ⟫_ℝ =
          -⟪spatialJetRead freq m w U,spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ)⟫_ℝ} := by
    ext U
    simp only [mem_iInter]
    rfl
  rw [he]
  refine isClosed_iInter fun w => isClosed_iInter fun hw => isClosed_iInter fun i =>
    isClosed_iInter fun φ => ?_
  exact isClosed_eq ((spatialJetRead freq m (spatialJetIndexCons i w hw)).continuous.inner continuous_const)
    (((spatialJetRead freq m w).continuous.inner continuous_const).neg)

instance scaledSpatialJetGraph_completeSpace (freq : ℝ) (m : ℕ) :
    CompleteSpace (scaledSpatialJetGraph (K := K) freq m) :=
  (isClosed_scaledSpatialJetGraph (K := K) freq m).completeSpace_coe

/-- Package actual weak jets in the spatial space without changing their
physical representative. -/
def scaledSpatialJetGraph_of_weakWords {freq : ℝ} (hf : 0 < freq) {m : ℕ}
    (U : List Space → HilbertSpatialL2 K) (hU : HasSpatialWeakDerivativesTo m U) :
    scaledSpatialJetGraph (K := K) freq m := by
  let X : SpatialJetCoordinates K m := WithLp.toLp 2 (fun w =>
    spatialJetNormFactor freq m w • U ((List.ofFn w.2).map axis))
  have hRead (w : SpatialJetIndex m) : spatialJetRead freq m w X = U ((List.ofFn w.2).map axis) := by
    change (spatialJetNormFactor freq m w)⁻¹ •
      (spatialJetNormFactor freq m w • U ((List.ofFn w.2).map axis)) = _
    rw [smul_smul,inv_mul_cancel₀ (spatialJetNormFactor_pos hf m w).ne',one_smul]
  refine ⟨X,?_⟩
  intro w hw i
  rw [hRead,hRead]
  have hWord : (List.ofFn (spatialJetIndexCons i w hw).2).map axis =
      axis i :: (List.ofFn w.2).map axis := by
    simp [spatialJetIndexCons,List.ofFn_succ]
  rw [hWord]
  exact hU _ _ (by simpa only [List.length_map,List.length_ofFn] using hw)

omit [CompleteSpace K] in
theorem spatialJetRead_scaledSpatialJetGraph_of_weakWords {freq : ℝ} (hf : 0 < freq) {m : ℕ}
    (U : List Space → HilbertSpatialL2 K) (hU : HasSpatialWeakDerivativesTo m U) (w : SpatialJetIndex m) :
    spatialJetRead freq m w (scaledSpatialJetGraph_of_weakWords hf U hU).1 =
      U ((List.ofFn w.2).map axis) := by
  change (spatialJetNormFactor freq m w)⁻¹ •
    (spatialJetNormFactor freq m w • U ((List.ofFn w.2).map axis)) = _
  rw [smul_smul,inv_mul_cancel₀ (spatialJetNormFactor_pos hf m w).ne',one_smul]

omit [CompleteSpace K] in
theorem norm_sq_scaledSpatialJetGraph_of_weakWords {freq : ℝ} (hf : 0 < freq) {m : ℕ}
    (U : List Space → HilbertSpatialL2 K) (hU : HasSpatialWeakDerivativesTo m U) :
    ‖scaledSpatialJetGraph_of_weakWords hf U hU‖^2 =
      ∑ w : SpatialJetIndex m, angularFourierFactor^2*(m.choose w.1.val:ℝ)*
        (freq⁻¹^w.1.val)^2*‖U ((List.ofFn w.2).map axis)‖^2 := by
  change ‖(scaledSpatialJetGraph_of_weakWords hf U hU).1‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro w _
  change ‖spatialJetNormFactor freq m w • U ((List.ofFn w.2).map axis)‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (spatialJetNormFactor_pos hf m w).le,
    spatialJetNormFactor,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

end ChaplyginBlowup.Sobolev
