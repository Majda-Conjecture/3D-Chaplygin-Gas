import ChaplyginBlowup.SeedAngularMaterialJets
import Mathlib.Data.Nat.Choose.Sum

/-! Angular differentiation in a finite seed step. All factors are
evaluated at the same angle and the same physical point on the slab. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem iteratedDeriv_clm_angle {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → E →L[ℝ] F) (u : ℝ → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ∀ θ, iteratedDeriv n (fun β => A β (u β)) θ =
      ∑ j ∈ antidiagonal n, n.choose j.1 • iteratedDeriv j.1 A θ (iteratedDeriv j.2 u θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro θ
    let f (i j : ℕ) (β : ℝ) := iteratedDeriv i A β (iteratedDeriv j u β)
    have jet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : ℝ → Y} (hv : ContDiff ℝ ∞ v) (i : ℕ) :
        HasDerivAt (iteratedDeriv i v) (iteratedDeriv (i+1) v θ) θ := by
      rw [iteratedDeriv_succ]
      exact (hv.differentiable_iteratedDeriv i (mod_cast ENat.natCast_lt_top i) θ).hasDerivAt
    have part (j : ℕ × ℕ) : HasDerivAt (fun β => n.choose j.1 • f j.1 j.2 β)
        (n.choose j.1 • (f (j.1+1) j.2 θ+f j.1 (j.2+1) θ)) θ := by
      have scaled : HasDerivAt (fun β => (n.choose j.1 : ℝ) • f j.1 j.2 β)
          ((n.choose j.1 : ℝ) • (f (j.1+1) j.2 θ+f j.1 (j.2+1) θ)) θ :=
        ((jet hA j.1).clm_apply (jet hu j.2)).const_smul (n.choose j.1 : ℝ)
      simpa only [Nat.cast_smul_eq_nsmul] using scaled
    rw [iteratedDeriv_succ,show iteratedDeriv n (fun β => A β (u β)) =
      (fun β => ∑ j ∈ antidiagonal n, n.choose j.1 • f j.1 j.2 β) from funext ih,
      (HasDerivAt.fun_sum (u := antidiagonal n) (fun j _ => part j)).deriv]
    change _ = ∑ j ∈ antidiagonal (n+1), (n+1).choose j.1 • f j.1 j.2 θ
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => f i j θ),add_comm]
    simp only [nsmul_add,Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro p hp
    rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm]

theorem closedProfile_angular_bilinear {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    (u : SpaceTime × ℝ → E) (w : SpaceTime × ℝ → F)
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ (univ : Set ℝ))) (hw : ContDiffOn ℝ ∞ w (S ×ˢ (univ : Set ℝ)))
    (n : ℕ) {z : SpaceTime} (hz : z ∈ S) (θ : ℝ) :
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (j : ℕ) := List.replicate j ((0,1):SpaceTime × ℝ)
    orderedDerivativeWithin Ω (d n) (fun e => P (u e) (w e)) (z,θ) =
      ∑ j ∈ range (n+1), n.choose j • P (orderedDerivativeWithin Ω (d j) u (z,θ))
        (orderedDerivativeWithin Ω (d (n-j)) w (z,θ)) := by
  intro Ω d
  have a := P.contDiff.comp_contDiffOn hu
  have sl {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : SpaceTime × ℝ → Y} (hg : ContDiffOn ℝ ∞ g Ω) :
      ContDiff ℝ ∞ (fun β : ℝ => g (z,β)) := contDiffOn_univ.mp
    (hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun β _ => ⟨hz,mem_univ β⟩))
  have whole := closedProfile_angleJet_eq_iteratedDeriv hS (a.clm_apply hw) n hz θ
  have ident := iteratedDeriv_clm_angle (fun β => P (u (z,β))) (fun β => w (z,β)) (sl a) (sl hw) n θ
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => n.choose j • iteratedDeriv j (fun β => P (u (z,β))) θ (iteratedDeriv k (fun β => w (z,β)) θ))] at ident
  refine whole.trans (ident.trans (sum_congr rfl fun j _ => ?_))
  have left : iteratedDeriv j (fun β => P (u (z,β))) θ = P (orderedDerivativeWithin Ω (d j) u (z,θ)) :=
    (closedProfile_angleJet_eq_iteratedDeriv hS a j hz θ).symm.trans
      (orderedDerivativeWithin_map (hS.prod uniqueDiffOn_univ) hu P (d j) (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩))
  rw [left,← closedProfile_angleJet_eq_iteratedDeriv hS hw (n-j) hz θ]

end ChaplyginBlowup.Seed
