import ChaplyginBlowup.ProfileClosedSlabTimeSlices
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual spatial slice derivatives commute with the one-sided time
derivatives on the same closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem timeDerivative_eq_fderivWithin {T : ℝ} (hT : 0 < T) {O : Set D}
    {u : ℝ × D → E} (hu : DifferentiableOn ℝ u (Icc 0 T ×ˢ O))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : D} (hx : x ∈ O) :
    derivWithin (fun s => u (s,x)) (Icc 0 T) t = fderivWithin ℝ u (Icc 0 T ×ˢ O) (t,x) (1,0) := by
  have hPath : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) (Icc 0 T) t :=
    (hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t (Icc 0 T) x)
  have h := (hu (t,x) ⟨ht,hx⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hPath
    (show MapsTo (fun s => (s,x)) (Icc 0 T) (Icc 0 T ×ˢ O) from fun s hs => ⟨hs,hx⟩)
  exact h.derivWithin (uniqueDiffOn_Icc hT t ht)

private theorem spaceDerivative_eq_fderivWithin {I : Set ℝ} {O : Set D} (hO : IsOpen O)
    {u : ℝ × D → E} (hu : DifferentiableOn ℝ u (I ×ˢ O))
    {t : ℝ} (ht : t ∈ I) {x : D} (hx : x ∈ O) :
    fderiv ℝ (fun y => u (t,y)) x = (fderivWithin ℝ u (I ×ˢ O) (t,x)).comp (inr ℝ ℝ D) := by
  have hAff : HasFDerivWithinAt (fun y : D => (t,y)) (inr ℝ ℝ D) O x :=
    (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  have h := (hu (t,x) ⟨ht,hx⟩).hasFDerivWithinAt.comp x hAff
    (show MapsTo (fun y => (t,y)) O (I ×ˢ O) from fun y hy => ⟨ht,hy⟩)
  exact (h.hasFDerivAt (hO.mem_nhds hx)).fderiv

/-- Read the norm of the closed-slab derivative from its time and space
parts at the same point. -/
theorem norm_fderivWithin_closedSlab_le_time_add_space {T : ℝ} (hT : 0 < T)
    {O : Set D} (hO : IsOpen O) {u : ℝ × D → E} (hu : DifferentiableOn ℝ u (Icc 0 T ×ˢ O))
    (t : Icc (0:ℝ) T) (x : D) (hx : x ∈ O) :
    ‖fderivWithin ℝ u (Icc 0 T ×ˢ O) (t,x)‖ ≤
      ‖derivWithin (fun s => u (s,x)) (Icc 0 T) t‖+‖fderiv ℝ (fun y => u (t,y)) x‖ := by
  let F := fderivWithin ℝ u (Icc 0 T ×ˢ O) (t,x)
  let Ft := derivWithin (fun s => u (s,x)) (Icc 0 T) t
  let Fx := fderiv ℝ (fun y => u (t,y)) x
  have hTread : Ft = F (1,0) := timeDerivative_eq_fderivWithin hT hu t.property hx
  have hXread : Fx = F.comp (inr ℝ ℝ D) := spaceDerivative_eq_fderivWithin hO hu t.property hx
  change ‖F‖ ≤ ‖Ft‖+‖Fx‖
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  have hId : z = z.1 • ((1:ℝ),0) + (0,z.2) := by ext <;> simp
  have hF : F z = z.1 • Ft+Fx z.2 := by
    calc
      F z = F (z.1 • ((1:ℝ),0)+(0,z.2)) := congrArg F hId
      _ = _ := by rw [map_add,map_smul,hTread,hXread] <;> rfl
  have hz₁ : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have hz₂ : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  rw [hF]
  calc
    _ ≤ ‖z.1‖*‖Ft‖+‖Fx‖*‖z.2‖ := by rw [← norm_smul]; exact (norm_add_le _ _).trans (add_le_add le_rfl (Fx.le_opNorm _))
    _ ≤ ‖z‖*‖Ft‖+‖Fx‖*‖z‖ := add_le_add (mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hz₂ (norm_nonneg _))
    _ = _ := by ring

private theorem profile_spatialSliceDerivative_contDiffOn {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    {u : ℝ × D → E} (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ O)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × D => fderiv ℝ (fun y => u (z.1,y)) z.2) (Icc 0 T ×ˢ O) := by
  have hS := (uniqueDiffOn_Icc hT).prod hO.uniqueDiffOn
  exact ((hu.fderivWithin hS (m := ∞) (by simp)).clm_comp contDiffOn_const).congr
    (fun z hz => spaceDerivative_eq_fderivWithin hO (hu.differentiableOn (by simp)) hz.1 hz.2)

set_option maxHeartbeats 17000000 in
theorem profile_timeJet_spatialSliceDerivative {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    {u : ℝ × D → E} (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ O)) (n : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ O
    let Ju (z : ℝ × D) := fderiv ℝ (fun y => u (z.1,y)) z.2
    ContDiffOn ℝ ∞ Ju S ∧
      EqOn (fun z => iteratedDerivWithin n (fun s => Ju (s,z.2)) I z.1)
        (fun z => fderiv ℝ (fun y => iteratedDerivWithin n (fun r => u (r,y)) I z.1) z.2) S := by
  intro I S Ju
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod hO.uniqueDiffOn
  have hCl : S ⊆ closure (interior S) := by
    rw [show interior S = Ioo (0:ℝ) T ×ˢ O by rw [interior_prod_eq,hO.interior_eq]; simp [I],
      closure_prod_eq,closure_Ioo hT.ne]
    exact prod_mono Subset.rfl subset_closure
  have hOne (v : ℝ × D → E) (hv : ContDiffOn ℝ ∞ v S) :
      EqOn (fun z => derivWithin (fun s => fderiv ℝ (fun y => v (s,y)) z.2) I z.1)
        (fun z => fderiv ℝ (fun y => derivWithin (fun r => v (r,y)) I z.1) z.2) S := by
    rintro ⟨t,x⟩ hz
    let F := fderivWithin ℝ v S
    let J (z : ℝ × D) := fderiv ℝ (fun y => v (z.1,y)) z.2
    let A (z : ℝ × D) := derivWithin (fun s => v (s,z.2)) I z.1
    let R := (compL ℝ D (ℝ × D) E).flip (inr ℝ ℝ D)
    let L := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × D)
    have hF : ContDiffOn ℝ ∞ F S := hv.fderivWithin hS (m := ∞) (by simp)
    have hJ : ContDiffOn ℝ ∞ J S := profile_spatialSliceDerivative_contDiffOn hT hO hv
    have hA : ContDiffOn ℝ ∞ A S := by
      have h := profile_timeJet_contDiffOn_closedSlab hT hO hv 1
      simpa only [A,iteratedDerivWithin_succ',iteratedDerivWithin_zero] using h
    have hJR : EqOn J (R ∘ F) S := fun z hz =>
      spaceDerivative_eq_fderivWithin hO (hv.differentiableOn (by simp)) hz.1 hz.2
    have hAL : EqOn A (L ∘ F) S := fun z hz =>
      timeDerivative_eq_fderivWithin hT (hv.differentiableOn (by simp)) hz.1 hz.2
    have hD : HasFDerivWithinAt F (fderivWithin ℝ F S (t,x)) S (t,x) :=
      (hF.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
    have hDR := (R.hasFDerivAt.comp_hasFDerivWithinAt (t,x) hD).fderivWithin (hS (t,x) hz)
    have hDL := (L.hasFDerivAt.comp_hasFDerivWithinAt (t,x) hD).fderivWithin (hS (t,x) hz)
    change derivWithin (fun s => J (s,x)) I t = fderiv ℝ (fun y => A (t,y)) x
    rw [timeDerivative_eq_fderivWithin hT (hJ.differentiableOn (by simp)) hz.1 hz.2,
      spaceDerivative_eq_fderivWithin hO (hA.differentiableOn (by simp)) hz.1 hz.2,
      fderivWithin_congr' hJR hz,fderivWithin_congr' hAL hz,hDR,hDL]
    apply ContinuousLinearMap.ext
    intro e
    have h₂ : (2:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
    have hSym := (hv (t,x) hz).isSymmSndFDerivWithinAt (by simpa using h₂) hS (hCl hz) hz
    exact hSym (1,0) (0,e)
  refine ⟨profile_spatialSliceDerivative_contDiffOn hT hO hu,?_⟩
  change EqOn (fun z => iteratedDerivWithin n (fun s => fderiv ℝ (fun y => u (s,y)) z.2) I z.1)
    (fun z => fderiv ℝ (fun y => iteratedDerivWithin n (fun r => u (r,y)) I z.1) z.2) S
  induction n generalizing u with
  | zero => intro z hz; simp only [iteratedDerivWithin_zero]
  | succ n ih =>
    rintro ⟨t,x⟩ hz
    let A (z : ℝ × D) := derivWithin (fun s => u (s,z.2)) I z.1
    have hA : ContDiffOn ℝ ∞ A S := by
      simpa only [A,iteratedDerivWithin_succ',iteratedDerivWithin_zero] using
        profile_timeJet_contDiffOn_closedSlab hT hO hu 1
    change iteratedDerivWithin (n+1) (fun s => fderiv ℝ (fun y => u (s,y)) x) I t =
      fderiv ℝ (fun y => iteratedDerivWithin (n+1) (fun r => u (r,y)) I t) x
    have hEq : EqOn (derivWithin (fun s => fderiv ℝ (fun y => u (s,y)) x) I)
        (fun s => fderiv ℝ (fun y => A (s,y)) x) I := fun s hs => hOne u hu (x := (s,x)) ⟨hs,hz.2⟩
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hEq hz.1]
    have h := ih hA (x := (t,x)) hz
    simpa only [A,iteratedDerivWithin_succ'] using h

end ChaplyginBlowup.Ray
