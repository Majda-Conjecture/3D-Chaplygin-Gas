import ChaplyginBlowup.SeedProfileAngularLeibniz
import ChaplyginBlowup.SeedBilinearHigherTimeGrades
import ChaplyginBlowup.SeedClosedTimeFiniteSum

/-! The two Leibniz sums in the mixed time and angular derivatives of
an actual profile product. Spatial and angular radii can be assigned
separately because the spatial product estimate is used just once. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closed_mixed_time_angular_bilinear {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (b n : ℕ)
    (t : Icc (0:ℝ) T) (θ : ℝ) (u : SpaceTime × ℝ → E) (v : SpaceTime × ℝ → F)
    (A B : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let α (i : ℕ) := List.replicate i ((0,1):SpaceTime × ℝ)
    let U (i : ℕ) (z : SpaceTime) := orderedDerivativeWithin Ω (α i) u (z,θ)
    let V (i : ℕ) (z : SpaceTime) := orderedDerivativeWithin Ω (α i) v (z,θ)
    ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
    (∀ i ≤ n, ∀ j ≤ b, 0 ≤ A i j ∧ SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) (U i) (t,x)) (A i j) R) →
    (∀ i ≤ n, ∀ j ≤ b, 0 ≤ B i j ∧ SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j) (V i) (t,x)) (B i j) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d b)
      (fun z => orderedDerivativeWithin Ω (α n) (fun e => P (u e) (v e)) (z,θ)) (t,x))
      (∑ i ∈ range (n+1), (n.choose i:ℝ)*
        ∑ j ∈ range (b+1), (b.choose j:ℝ)*(‖P‖*A i j*B (n-i) (b-j))) (2*R) := by
  intro S Ω d α U V hu hv gu gv
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have slice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : SpaceTime × ℝ → Y}
      (sm : ContDiffOn ℝ ∞ f Ω) (i : ℕ) :
      ContDiffOn ℝ ∞ (fun z : SpaceTime => orderedDerivativeWithin Ω (α i) f (z,θ)) S :=
    (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sm (α i)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,mem_univ θ⟩)
  let Y (i : ℕ) (z : SpaceTime) := P (U i z) (V (n-i) z)
  let w (i : ℕ) := (n.choose i:ℝ) • ContinuousLinearMap.id ℝ G
  let K (i : ℕ) := ∑ j ∈ range (b+1), (b.choose j:ℝ)*(‖P‖*A i j*B (n-i) (b-j))
  have scalar (i) (g : G) : w i g = n.choose i • g := by simp only [w,smul_apply,id_apply,Nat.cast_smul_eq_nsmul]
  have smooth (i) : ContDiffOn ℝ ∞ (Y i) S := (P.contDiff.comp_contDiffOn (slice hu i)).clm_apply (slice hv (n-i))
  have expansion : EqOn (fun z => orderedDerivativeWithin Ω (α n) (fun e => P (u e) (v e)) (z,θ))
      (fun z => ∑ i ∈ range (n+1), w i (Y i z)) S := by
    intro z hz
    simpa only [scalar,Y] using closedProfile_angular_bilinear P hs u v hu hv n hz θ
  have value (x : Space) := orderedDerivativeWithin_congr_eqOn expansion (d b) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  simp_rw [value]
  apply closedWord_sum_spatial_grade hT t (d b) (range (n+1)) (fun i z => w i (Y i z))
    (fun i => (n.choose i:ℝ)*K i) (fun i _ => (w i).contDiff.comp_contDiffOn (smooth i))
  intro i hi
  have h := bilinear_higher_closed_time_gevrey P hT b t (U i) (V (n-i)) (A i) (B (n-i)) hR
    (slice hu i) (slice hv (n-i)) (gu i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (gv _ (Nat.sub_le ..))
  have st : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d b) (Y i) (t,x)) := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hs (smooth i) (d b)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have read (x : Space) : orderedDerivativeWithin S (d b) (fun z => w i (Y i z)) (t,x) =
      n.choose i • orderedDerivativeWithin S (d b) (Y i) (t,x) :=
    (orderedDerivativeWithin_map hs (smooth i) (w i) (d b)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)).trans (scalar i _)
  change SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d b) (fun z => w i (Y i z)) (t,x))
    ((n.choose i:ℝ)*K i) (2*R)
  simp_rw [read]
  exact h.nsmul st (n.choose i)

end ChaplyginBlowup.Seed
