import ChaplyginBlowup.TransverseLabelTimeStepWeight
import ChaplyginBlowup.TransverseTimeLeibniz
import ChaplyginBlowup.ProfileClosedSlabTimeSlices

/-! Recover the time jets of the physical amplitude by multiplying the
actual frame and normalized solution before applying the comparison weight. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev DerivativeWeight

variable {D E V X ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]

set_option maxHeartbeats 17000000 in
theorem profile_timeProduct_le_weight {ν : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    (label : X → D) (hLabel : Continuous label) (hIn : ∀ x, label x ∈ O) (d : ι → D)
    (B : ℝ × D → E →L[ℝ] V) (W : ℝ × D → E)
    (n : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a R : ℝ} (C H : ℕ → ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hC : ∀ j ≤ n, 0 ≤ C j) (hH : ∀ j ≤ n, 0 ≤ H j) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ O
    ContDiffOn ℝ ∞ B S → ContDiffOn ℝ ∞ W S →
    let bJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => B (r,x)) I t
    let wJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => W (r,x)) I t
    let uJ (x : D) := iteratedDerivWithin n (fun r => B (r,x) (W (r,x))) I t
    let jW (m j : ℕ) (x : X) := q • orderedWordJet d (wJ j) (label x) m
    let jU (m : ℕ) (x : X) := q • orderedWordJet d uJ (label x) m
    (∀ j ≤ n, ∀ m x, ‖orderedWordJet d (bJ j) (label x) m‖ ≤ C j*weight m a R) →
    (∀ j ≤ n, ∀ m, MemLp (jW m j) p ν ∧ lpNorm (jW m j) p ν ≤ H j*weight m a R) →
    ∀ m, MemLp (jU m) p ν ∧ lpNorm (jU m) p ν ≤
      (∑ j ∈ range (n+1), (n.choose j:ℝ)*(3*C j*H (n-j)))*weight m a R := by
  intro I S hB hW bJ wJ uJ jW jU hCoeff hBudget
  have hSlice : MapsTo (fun x : D => ((t:ℝ),x)) O S := fun x hx => ⟨t.property,hx⟩
  have hTime (x : D) (hx : x ∈ O) : MapsTo (fun r : ℝ => (r,x)) I S := fun _ hr => ⟨hr,hx⟩
  have hBj (j : ℕ) : ContDiffOn ℝ ∞ (bJ j) O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hB j).comp (contDiff_const.prodMk contDiff_id).contDiffOn hSlice
  have hWj (j : ℕ) : ContDiffOn ℝ ∞ (wJ j) O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hW j).comp (contDiff_const.prodMk contDiff_id).contDiffOn hSlice
  have hEq : EqOn uJ (fun x => (0:V)+∑ j ∈ range (n+1), (n.choose j:ℝ) • bJ j x (wJ (n-j) x)) O := by
    intro x hx
    have hb : ContDiffOn ℝ ∞ (fun r => B (r,x)) I :=
      hB.comp (contDiff_id.prodMk contDiff_const).contDiffOn (hTime x hx)
    have hw : ContDiffOn ℝ ∞ (fun r => W (r,x)) I :=
      hW.comp (contDiff_id.prodMk contDiff_const).contDiffOn (hTime x hx)
    simpa only [uJ,bJ,wJ,zero_add,Nat.cast_smul_eq_nsmul] using
      iteratedDerivWithin_clm_apply_eq_sum (uniqueDiffOn_Icc hT) hb hw n t.property
  have hZero (m : ℕ) : (fun x : X => q • orderedWordJet d (fun _ : D => (0:V)) (label x) m) = 0 := by
    funext x
    apply PiLp.ext
    intro w
    change q • orderedDerivative (List.ofFn (d ∘ w)) (fun _ : D => (0:V)) (label x) = 0
    simp
  have hZ (m : ℕ) :
      MemLp (fun x : X => q • orderedWordJet d (fun _ : D => (0:V)) (label x) m) p ν ∧
      lpNorm (fun x : X => q • orderedWordJet d (fun _ : D => (0:V)) (label x) m) p ν ≤ 0*weight m a R := by
    rw [hZero m]
    simp
  intro m
  simpa only [zero_add] using memLp_and_lpNorm_transverseTimeStep_le_weight hp hO label hLabel hIn d n q
    bJ wJ (fun _ => 0) uJ (fun j _ => hBj j) (fun j _ => hWj j) contDiffOn_const hEq
    (F := 0) C H ha hR hC hH hCoeff hBudget hZ m

end ChaplyginBlowup.Ray
