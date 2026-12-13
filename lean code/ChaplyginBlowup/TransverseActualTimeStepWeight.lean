import ChaplyginBlowup.TransverseLabelTimeStepWeight
import ChaplyginBlowup.TransverseTimeLeibniz
import ChaplyginBlowup.ProfileClosedSlabTimeSlices

/-! Apply the time-derivative budget to the same normalized transverse
trace. The right side uses derivatives of its actual generator and
force, and only earlier time grades of the same solution. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev DerivativeWeight

variable {D E X ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]

set_option maxHeartbeats 17500000 in
theorem normalizedTransverse_timeStepWeight_of_trace {ν : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    (label : X → D) (hLabel : Continuous label) (hIn : ∀ x, label x ∈ O) (d : ι → D)
    (B : D → Trace T (E →L[ℝ] E)) (g W : D → Trace T E)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le (W x))
      (B x t (W x t)+g x t) (Icc 0 T) (t:ℝ))
    (n : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a R F : ℝ} (C H : ℕ → ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hC : ∀ j ≤ n, 0 ≤ C j) (hH : ∀ j ≤ n, 0 ≤ H j) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ O
    let b (z : ℝ × D) := traceExtension hT.le (B z.2) z.1
    let f (z : ℝ × D) := traceExtension hT.le (g z.2) z.1
    let w (z : ℝ × D) := traceExtension hT.le (W z.2) z.1
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ w S →
    let bJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => b (r,x)) I t
    let fJ (x : D) := iteratedDerivWithin n (fun r => f (r,x)) I t
    let wJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => w (r,x)) I t
    let J (u : D → E) (m : ℕ) (x : X) := q • orderedWordJet d u (label x) m
    (∀ j ≤ n, ∀ m x, ‖orderedWordJet d (bJ j) (label x) m‖ ≤ C j*weight m a R) →
    (∀ j ≤ n, ∀ m, MemLp (J (wJ j) m) p ν ∧ lpNorm (J (wJ j) m) p ν ≤ H j*weight m a R) →
    (∀ m, MemLp (J fJ m) p ν ∧ lpNorm (J fJ m) p ν ≤ F*weight m a R) →
    ∀ m, MemLp (J (wJ (n+1)) m) p ν ∧ lpNorm (J (wJ (n+1)) m) p ν ≤
      (F + ∑ j ∈ range (n+1), (n.choose j:ℝ)*(3*C j*H (n-j)))*weight m a R := by
  intro I S b f w hb hf hw bJ fJ wJ J hCoeff hBudget hForce
  have hTimeMap : MapsTo (fun x : D => ((t:ℝ),x)) O S := fun x hx => ⟨t.property,hx⟩
  have hForLabel (x : D) (hx : x ∈ O) : MapsTo (fun s : ℝ => (s,x)) I S :=
    fun _ hs => ⟨hs,hx⟩
  have hBd (j : ℕ) : ContDiffOn ℝ ∞ (bJ j) O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hb j).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hTimeMap
  have hFd : ContDiffOn ℝ ∞ fJ O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hf n).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hTimeMap
  have hWd (j : ℕ) : ContDiffOn ℝ ∞ (wJ j) O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hw j).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hTimeMap
  have hEq : EqOn (wJ (n+1)) (fun x => fJ x + ∑ j ∈ range (n+1),
      (n.choose j:ℝ) • bJ j x (wJ (n-j) x)) O := by
    intro x hx
    have hbs : ContDiffOn ℝ ∞ (traceExtension hT.le (B x)) I :=
      hb.comp (contDiff_id.prodMk contDiff_const).contDiffOn (hForLabel x hx)
    have hfs : ContDiffOn ℝ ∞ (traceExtension hT.le (g x)) I :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (hForLabel x hx)
    have h := normalizedTransverse_timeDerivative_eq_binomial hT (B x) (g x) (W x) hbs hfs (hRate x hx) n t.property
    change wJ (n+1) x = fJ x + ∑ j ∈ range (n+1), n.choose j • bJ j x (wJ (n-j) x) at h
    simpa only [Nat.cast_smul_eq_nsmul] using h
  exact memLp_and_lpNorm_transverseTimeStep_le_weight hp hO label hLabel hIn d n q bJ wJ fJ (wJ (n+1))
    (fun j _ => hBd j) (fun j _ => hWd j) hFd hEq C H ha hR hC hH hCoeff hBudget hForce

end ChaplyginBlowup.Ray
