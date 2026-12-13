import ChaplyginBlowup.SeedPositiveTimeTrace
import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.CylindricalJets

/-! A uniform interior estimate for a compactly supported smooth source
passes to its two physical endpoint traces, without any factor from the
size of the spatial support. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem spatialGevreyL2_closed_of_interior {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A R : ℝ} (hT : 0 < T) {K : Set Space} (hK : IsCompact K) {F : SpaceTime → E}
    (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (off : ∀ s ∈ Icc (0:ℝ) T, ∀ x ∉ K, F (s,x) = 0)
    (g : ∀ s ∈ Ioo (0:ℝ) T, SpatialGevreyL2 (fun x => F (s,x)) A R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : SpatialGevreyL2 (fun x => F (t,x)) A R := by
  intro l
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let J := orderedDerivativeWithin S ((l.map axis).map fun e => ((0:ℝ),e)) F
  let B := A*R^l.length*(l.length.factorial:ℝ)^2
  have slice (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      J (s,x) = orderedDerivative (l.map axis) (fun y => F (s,y)) x :=
    orderedDerivativeWithin_spaceSlice (uniqueDiffOn_Icc hT) hF hs _ _
  obtain ⟨V,read⟩ := exists_continuousL2Trace_of_compact_support hK
    (f := J) (orderedDerivativeWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hF _).continuousOn (by
      intro s hs x hx
      rw [slice s hs,orderedDerivative_congr hK.isClosed.isOpen_compl _
        (show EqOn (fun y => F (s,y)) (fun _ : Space => (0:E)) Kᶜ from fun y hy => off s hs y hy) hx]
      cases l with
      | nil => rfl
      | cons i l => exact congrFun (orderedDerivative_const_nonempty _ _ (List.cons_ne_nil _ _)) x)
  have rep (s : Icc (0:ℝ) T) := (read s).trans (Eventually.of_forall (slice s s.property))
  have mem (s : Icc (0:ℝ) T) := (Lp.memLp (V s)).ae_eq (rep s)
  have eq (s : Icc (0:ℝ) T) : ‖V s‖ = lpNorm (orderedDerivative (l.map axis) (fun y => F (s,y))) 2 volume := by
    rw [Lp.norm_def,eLpNorm_congr_ae (rep s),toReal_eLpNorm (mem s).1]
  let good := {s : ℝ | ‖V (projIcc 0 T hT.le s)‖ ≤ B}
  have closed : IsClosed good := isClosed_le (V.continuous.comp continuous_projIcc).norm continuous_const
  have dense : Ioo (0:ℝ) T ⊆ good := by
    intro s hs
    change ‖V (projIcc 0 T hT.le s)‖ ≤ B
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hs),eq]
    exact (g s hs l).2
  have ht' := closure_minimal dense closed (show t ∈ closure (Ioo (0:ℝ) T) by rwa [closure_Ioo hT.ne])
  change ‖V (projIcc 0 T hT.le t)‖ ≤ B at ht'
  rw [projIcc_of_mem hT.le ht,eq] at ht'
  exact ⟨mem ⟨t,ht⟩,ht'⟩

end ChaplyginBlowup.Seed
