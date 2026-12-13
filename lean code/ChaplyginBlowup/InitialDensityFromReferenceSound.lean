import ChaplyginBlowup.SmoothScalarTaylorComposition
import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.Statement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Use the real-order composition estimate of Section 2 on the actual initial
density in Section 7. Its ordinary Sobolev initial regularity and the bounds
on the reference state suffice for applying that estimate to the sound speed. -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped ContDiff Topology
namespace ChaplyginBlowup.Sobolev

private def densityBump : ContDiffBump (1/4 : ℝ) := ⟨3/4,1,by norm_num,by norm_num⟩

private def densityFunction (x : ℝ) : ℝ := densityBump x*((1+x)⁻¹-1)

private theorem densityFunction_eq {x : ℝ} (lo : -(1/2:ℝ) ≤ x) (hi : x ≤ 1) :
    densityFunction x = (1+x)⁻¹-1 := by
  have ball : x ∈ Metric.closedBall (1/4:ℝ) densityBump.rIn := by
    change dist x (1/4:ℝ) ≤ 3/4
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [lo,hi]
  rw [densityFunction,densityBump.one_of_mem_closedBall ball,one_mul]

private theorem densityFunction_smooth : ContDiff ℝ ∞ densityFunction := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = -1
  · subst x
    have outside : {y : ℝ | (1:ℝ) < dist y (1/4:ℝ)} ∈ 𝓝 (-1:ℝ) :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (by norm_num [Real.dist_eq])
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [outside] with y hy
    change densityBump y*((1+y)⁻¹-1) = 0
    rw [densityBump.zero_of_le_dist (show densityBump.rOut ≤ dist y _ from hy.le),zero_mul]
  · have hn : 1+x ≠ 0 := fun hz => h (by linarith only [hz])
    exact densityBump.contDiff.contDiffAt.mul (((contDiffAt_const.add contDiffAt_id).inv hn).sub contDiffAt_const)

private theorem finite_bound_on_compact_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (smooth : ContDiff ℝ ∞ F) (compact : HasCompactSupport F) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ B := by
  have bounded (j : ℕ) : ∃ b : ℝ, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ b := by
    have cont := smooth.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    obtain ⟨b,upper⟩ := cont.norm.bddAbove_range_of_hasCompactSupport (compact.iteratedFDeriv j).norm
    exact ⟨b,fun x => upper (mem_range_self x)⟩
  choose b bound using bounded
  refine ⟨∑ j ∈ range (m+1), |b j|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro j hj x
  exact (bound j x).trans ((le_abs_self _).trans (single_le_sum (f := fun j => |b j|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))))

/-- Qualitative full-space regularity of the reciprocal perturbation, obtained
from the ordinary density jets. No new norm is imposed on the PDE solution. -/
private theorem initial_sound_jets_from_density {ρ : Space → ℝ} (smooth : ContDiff ℝ ∞ ρ)
    (rangeρ : ∀ x, ρ x ∈ Icc (2:ℝ)⁻¹ 2)
    (density : ∀ n, MemLp (iteratedFDeriv ℝ n (fun x => ρ x-1)) 2 (volume : Measure Space)) :
    ∀ n, MemLp (iteratedFDeriv ℝ n (fun x => (ρ x)⁻¹-1)) 2 (volume : Measure Space) := by
  have hpos (x : Space) : 0 < ρ x := (inv_pos.mpr zero_lt_two).trans_le (rangeρ x).1
  have hs : ContDiff ℝ ∞ (fun x => (ρ x)⁻¹-1) :=
    (smooth.inv fun x => (hpos x).ne').sub contDiff_const
  intro n
  let m := n+1
  let size (j : ℕ) := lpNorm (iteratedFDeriv ℝ j (fun x => ρ x-1)) 2 (volume : Measure Space)
  let N := 1+∑ j ∈ Finset.range (m+1), |size j|
  have posN : 0 < N := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  have cap (j : ℕ) (hj : j ≤ m) : size j ≤ N := (le_abs_self _).trans
    ((single_le_sum (f := fun j => |size j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (le_add_of_nonneg_left zero_le_one))
  refine (iteratedFDeriv_memLp_of_coordinateWord n hs ?_).1
  intro word
  have jet := lpNorm_positiveSound_power_coordinates (p := -1) (by norm_num) (le_refl (2:ℝ))
    smooth rangeρ (m := m) (Nat.zero_lt_succ _) posN (fun j _ => density j) cap (List.ofFn word)
    (by simp [m])
  simpa only [Real.rpow_neg_one] using jet.1

/-- A uniform real-order bound for the physical initial density from the
Fourier representative of its sound perturbation. The initial range and
ordinary jets are precisely the data available on the reference flow. -/
theorem exists_initial_density_bound_on_reference_state {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T : ℝ} (w : Flow), SolvesOn w T → EndpointState w T →
      (∀ j, MemLp (iteratedFDeriv ℝ j (fun x => w.trace.ρ x-1)) 2 (volume : Measure Space)) →
      ∀ {u g : SpatialL2},
        ((u : Space → ℂ) =ᵐ[volume] fun x => (((w.trace.ρ x)⁻¹-1 : ℝ) : ℂ)) →
        IsWeightedTransform s u g →
        ∃ p h : SpatialL2, ((p : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.ρ x-1 : ℝ) : ℂ)) ∧
          IsWeightedTransform s p h ∧ ‖h‖ ≤ C*‖g‖ := by
  obtain ⟨m,hm⟩ := exists_nat_gt s
  have compact : HasCompactSupport densityFunction := densityBump.hasCompactSupport.mul_right
  obtain ⟨A,hA,a⟩ := finite_bound_on_compact_jets densityFunction_smooth compact m
  obtain ⟨B,_,b⟩ := finite_bound_on_compact_jets
    (contDiff_infty_iff_fderiv.mp densityFunction_smooth).2 (compact.fderiv (𝕜 := ℝ)) m
  obtain ⟨C,_,compose⟩ := exists_smoothScalarTaylorComposition_fourier_bound m hs hm
    (B := 1) zero_le_one (hA.trans (le_max_left A B))
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro T w sol endpoint density u g read weight
  have t₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,sol.positiveTime⟩
  have smooth : ContDiff ℝ ∞ w.trace.ρ := sol.smoothRho.comp_contDiff
    (f := fun x : Space => ((0:ℝ),x)) (contDiff_const.prodMk contDiff_id) (fun _ => ⟨t₀,trivial⟩)
  have pos (x : Space) := sol.positiveRho 0 t₀ x
  obtain ⟨v,r,trace,range⟩ := endpoint
  have rangeρ (x : Space) : 1/2 ≤ w.trace.ρ x ∧ w.trace.ρ x ≤ 3/2 := by
    have h := (range ⟨0,t₀.1,sol.positiveTime.le⟩ x).2
    rw [(trace _ sol.positiveTime x).2,sub_add_cancel] at h
    exact h
  let f (x : Space) := (w.trace.ρ x)⁻¹-1
  have sound (x : Space) : -(1/2:ℝ) ≤ f x ∧ f x ≤ 1 := by
    have lower := inv_anti₀ (pos x) ((rangeρ x).2.trans (by norm_num : (3/2:ℝ) ≤ 2))
    have upper := inv_anti₀ (by norm_num : (0:ℝ)<1/2) (rangeρ x).1
    norm_num at lower upper
    change (w.ρ 0 x)⁻¹ ≤ 2 at upper
    dsimp only [f,Flow.trace]
    constructor <;> linarith only [lower,upper]
  have smoothF : ContDiff ℝ ∞ f := (smooth.inv fun x => (pos x).ne').sub contDiff_const
  have jets := initial_sound_jets_from_density smooth (fun x => ⟨by
    simpa only [one_div] using (rangeρ x).1,(rangeρ x).2.trans (by norm_num)⟩) density
  have zero : densityFunction 0 = 0 := by rw [densityFunction_eq (by norm_num) (by norm_num)]; norm_num
  obtain ⟨p,h,hp,hh,size⟩ := compose densityFunction densityFunction_smooth zero
    (fun j hj x => (a j hj x).trans (le_max_left _ _)) (fun j hj x => (b j hj x).trans (le_max_right _ _))
    f smoothF jets (fun x => by rw [Real.norm_eq_abs,abs_le]; exact ⟨(by linarith only [(sound x).1]),(sound x).2⟩)
    read weight
  have agrees (x : Space) : densityFunction (f x) = w.trace.ρ x-1 := by
    rw [densityFunction_eq (sound x).1 (sound x).2,show 1+f x = (w.trace.ρ x)⁻¹ by dsimp [f]; ring,inv_inv]
  exact ⟨p,h,hp.trans (.of_forall fun x => congrArg Complex.ofReal (agrees x)),hh,
    size.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end ChaplyginBlowup.Sobolev
