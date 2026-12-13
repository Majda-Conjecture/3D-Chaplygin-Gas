import ChaplyginBlowup.AcousticTail
import ChaplyginBlowup.MollifierLpBounds

/-! Truncate the source to finitely many spatial annuli. The tails vanish in `LE*` without a global spacetime L² assumption. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Dyadic
open Acoustic

def shellMeasure (i : ℤ) : Measure SpaceTime := volume.restrict (cylinder i)

theorem measurable_cylinder (i : ℤ) : MeasurableSet (cylinder (ι := ℝ) i) :=
  (shell_measurable i).preimage measurable_snd

theorem shellMeasure_prod (i : ℤ) : shellMeasure i = (volume : Measure ℝ).prod (volume.restrict (shell i)) := by
  have h : cylinder (ι := ℝ) i = (univ : Set ℝ) ×ˢ shell i := by ext p; simp [cylinder]
  change ((volume : Measure ℝ).prod (volume : Measure Space)).restrict _ = _
  rw [h,← Measure.prod_restrict,Measure.restrict_univ]

variable {E : Type*} [NormedAddCommGroup E]

def shellPiece (i : ℤ) (u : SpaceTime → E) := (cylinder i).indicator u
def shellUnion (s : Finset ℤ) : Set SpaceTime := ⋃ i ∈ s, cylinder i
def shellTrunc (s : Finset ℤ) (u : SpaceTime → E) := (shellUnion s).indicator u
def shellRange (n : ℕ) : Finset ℤ := Finset.Icc (-(n:ℤ)) (n:ℤ)

theorem measurable_shellUnion (s : Finset ℤ) : MeasurableSet (shellUnion s) :=
  s.measurableSet_biUnion (fun i _ => measurable_cylinder i)

theorem shellPiece_l2 (u : SpaceTime → E) (i : ℤ) :
    eLpNorm (shellPiece i u) 2 volume = shellL2 volume u i :=
  eLpNorm_indicator_eq_eLpNorm_restrict (measurable_cylinder i)

theorem shellL2_ne_top {u : SpaceTime → E} (hu : sourceNorm volume u ≠ ⊤) (i : ℤ) :
    shellL2 volume u i ≠ ⊤ := by
  have h : weight i * shellL2 volume u i < ⊤ :=
    (ENNReal.le_tsum (f := fun j => weight j * shellL2 volume u j) i).trans_lt hu.lt_top
  intro hh
  simp [hh,weight_ne_zero] at h

theorem shellPiece_memLp {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume)
    (hu : sourceNorm volume u ≠ ⊤) (i : ℤ) : MemLp (shellPiece i u) 2 volume :=
  ⟨hm.indicator (measurable_cylinder i), (shellPiece_l2 u i).trans_lt (shellL2_ne_top hu i).lt_top⟩

theorem belongs_shellUnion {z : SpaceTime} {j : ℤ} (hz : z ∈ cylinder j) (s : Finset ℤ) :
    z ∈ shellUnion s ↔ j ∈ s := by
  constructor
  · intro h
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp h
    by_cases e : i = j
    · simpa [e] using hi
    · exact (Set.disjoint_left.mp (shell_disjoint e) hz' hz).elim
  · exact fun h => mem_iUnion₂.mpr ⟨j,h,hz⟩

theorem shellTrunc_sum (u : SpaceTime → E) (s : Finset ℤ) :
    shellTrunc s u = ∑ i ∈ s, shellPiece i u := by
  classical
  funext z
  rw [Finset.sum_apply]
  by_cases h : z ∈ shellUnion s
  · obtain ⟨i,hi,zi⟩ := mem_iUnion₂.mp h
    rw [shellTrunc,indicator_of_mem h,Finset.sum_eq_single_of_mem i hi]
    · exact (indicator_of_mem zi u).symm
    · intro j _ hji
      have hnot : z ∉ cylinder j := fun zj => Set.disjoint_left.mp (shell_disjoint hji) zj zi
      exact indicator_of_notMem hnot u
  · rw [shellTrunc,indicator_of_notMem h,Finset.sum_eq_zero]
    intro i hi
    exact indicator_of_notMem (fun hz => h (mem_iUnion₂.mpr ⟨i,hi,hz⟩)) u

theorem shellRange_eventually (i : ℤ) : ∀ᶠ n : ℕ in atTop, i ∈ shellRange n := by
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem shellTrunc_ae_eventually (u : SpaceTime → E) :
    ∀ᵐ z ∂volume, ∀ᶠ n : ℕ in atTop, shellTrunc (shellRange n) u z = u z := by
  have hz : ∀ᵐ z : SpaceTime ∂volume, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))
  filter_upwards [hz] with z h
  obtain ⟨i,hi⟩ := exists_shell h
  exact (shellRange_eventually i).mono (fun n hn => indicator_of_mem ((belongs_shellUnion hi _).2 hn) u)

theorem sourceNorm_add_le {u v : SpaceTime → E} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) : sourceNorm volume (u+v) ≤ sourceNorm volume u + sourceNorm volume v := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hu.restrict hv.restrict (by norm_num)) _

theorem shellTrunc_error_zero {u : SpaceTime → E} (hu : sourceNorm volume u ≠ ⊤) :
    Tendsto (fun n => sourceNorm volume (u-shellTrunc (shellRange n) u)) atTop (𝓝 0) := by
  let b := fun i => weight i * shellL2 volume u i
  let a := fun n i => weight i * shellL2 volume (u-shellTrunc (shellRange n) u) i
  have hb : (∫⁻ i, b i ∂Measure.count) ≠ ⊤ := by simpa only [lintegral_count,b,sourceNorm] using hu
  have ha (n : ℕ) (i : ℤ) : a n i ≤ b i := by
    apply mul_le_mul_right
    apply eLpNorm_mono
    intro z
    by_cases h : z ∈ shellUnion (shellRange n)
    · simp [shellTrunc,h]
    · simp [shellTrunc,h]
  have hlim (i : ℤ) : Tendsto (fun n => a n i) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [shellRange_eventually i] with n hn
    have he : (u-shellTrunc (shellRange n) u) =ᵐ[shellMeasure i] 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) (measurable_cylinder i)] with z hz
      simp [shellTrunc,(belongs_shellUnion hz _).2 hn]
    change 0 = weight i * eLpNorm _ 2 (shellMeasure i)
    rw [eLpNorm_congr_ae he,eLpNorm_zero,mul_zero]
  have hh := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ℤ))
    (f := fun _ => 0) b (fun n => measurable_of_countable (a n)) (fun n => Eventually.of_forall (ha n)) hb (Eventually.of_forall hlim)
  simpa only [lintegral_count,sourceNorm,a,tsum_zero] using hh

end ChaplyginBlowup.Dyadic
