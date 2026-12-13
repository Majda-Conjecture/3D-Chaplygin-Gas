import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.SoundProfileExpansion

/-! The manuscript's scaled time operator on the periodic cylinder
intertwines all physical time derivatives on the same closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "dₜ" => ((1,0) : SpaceTime)
local notation "dₚ" => (((1,0),0) : SpaceTime × ℝ)
local notation "dθ" => ((0,1) : SpaceTime × ℝ)

def phaseScaledTimeOperatorWithin (S : Set SpaceTime) (r : ℝ) (φ : SpaceTime → ℝ)
    (F : SpaceTime × ℝ → E) (w : SpaceTime × ℝ) : E :=
  r • fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) w dₚ +
    fderivWithin ℝ φ S w.1 dₜ • fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) w dθ

theorem phaseScaledTimeOperatorWithin_smooth {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    (r : ℝ) {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E}
    (hφ : ContDiffOn ℝ ∞ φ S) (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (phaseScaledTimeOperatorWithin S r φ F) (S ×ˢ (univ : Set ℝ)) := by
  have hSF := hS.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ))
  have hDF := hF.fderivWithin hSF (m := ∞) (by simp)
  let Ω := S ×ˢ (univ : Set ℝ)
  have hMap : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ hw => hw.1
  have hDφ : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => fderivWithin ℝ φ S w.1 dₜ) Ω :=
    ((hφ.fderivWithin hS (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := dₜ))).comp contDiff_fst.contDiffOn hMap
  exact ((hDF.clm_apply (contDiffOn_const (c := dₚ))).const_smul r).add
    (hDφ.smul (hDF.clm_apply (contDiffOn_const (c := dθ))))

set_option maxHeartbeats 4200000 in
theorem phaseScaledTimeOperatorWithin_eval {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {freq : ℝ} (hf : freq ≠ 0)
    {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E}
    (hφ : DifferentiableOn ℝ φ S) (hF : DifferentiableOn ℝ F (S ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ S) :
    freq⁻¹ • fderivWithin ℝ (F ∘ phaseGraph freq φ) S z dₜ =
      phaseScaledTimeOperatorWithin S freq⁻¹ φ F (phaseGraph freq φ z) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  let G := phaseGraph freq φ
  have hMaps : MapsTo G S Ω := fun _ hw => ⟨hw,mem_univ _⟩
  have hG := (hasFDerivAt_id z).hasFDerivWithinAt.prodMk ((hφ z hz).hasFDerivWithinAt.const_smul freq)
  have h := ((hF (G z) (hMaps hz)).hasFDerivWithinAt.comp z hG hMaps).fderivWithin (hS z hz)
  let a := fderivWithin ℝ φ S z dₜ
  let B := fderivWithin ℝ F Ω (G z)
  have hgraph : (dₜ,freq*a) = dₚ+(freq*a) • dθ := by simp
  change freq⁻¹ • fderivWithin ℝ (F ∘ G) S z dₜ =
    freq⁻¹ • B dₚ + a • B dθ
  rw [h]
  change freq⁻¹ • B (dₜ,freq*a) = _
  rw [hgraph,map_add,map_smul,smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ hf,one_mul]

set_option maxHeartbeats 7300000 in
theorem phaseScaledTimeOperatorWithin_iterate_eval {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {freq : ℝ} (hf : freq ≠ 0)
    {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E}
    (hφ : ContDiffOn ℝ ∞ φ S) (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)))
    (q : ℕ) :
    EqOn (fun z => (freq⁻¹)^q • orderedDerivativeWithin S (List.replicate q dₜ)
      (F ∘ phaseGraph freq φ) z)
      (fun z => ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[q]) F (phaseGraph freq φ z)) S := by
  let Ω := S ×ˢ (univ : Set ℝ)
  let G := phaseGraph freq φ
  let P := phaseScaledTimeOperatorWithin (E := E) S freq⁻¹ φ
  have hG : ContDiffOn ℝ ∞ G S := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hMaps : MapsTo G S Ω := fun _ hw => ⟨hw,mem_univ _⟩
  have hC : ∀ n : ℕ, ContDiffOn ℝ ∞ ((P^[n]) F) Ω := by
    intro n
    induction n with
    | zero => exact hF
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact phaseScaledTimeOperatorWithin_smooth hS freq⁻¹ hφ ih
  induction q with
  | zero =>
    intro z _
    simp only [List.replicate_zero,orderedDerivativeWithin,pow_zero,one_smul,
      Function.comp_apply,Function.iterate_zero, id_eq]
  | succ q ih =>
    intro z hz
    let V := orderedDerivativeWithin S (List.replicate q dₜ) (F ∘ G)
    have hV : ContDiffOn ℝ ∞ V S :=
      orderedDerivativeWithin_contDiffOn hS (hF.comp hG hMaps) _
    have hEq : EqOn (fun y => (freq⁻¹)^q • V y) (((P^[q]) F) ∘ G) S := ih
    have hD := phaseScaledTimeOperatorWithin_eval hS hf
      (hφ.differentiableOn (by simp)) ((hC q).differentiableOn (by simp)) hz
    change freq⁻¹ • fderivWithin ℝ (((P^[q]) F) ∘ G) S z dₜ = P ((P^[q]) F) (G z) at hD
    rw [← fderivWithin_congr' hEq hz,fderivWithin_fun_const_smul (hS z hz)
      (hV.differentiableOn (by simp) z hz) ((freq⁻¹)^q),smul_apply,smul_smul] at hD
    change (freq⁻¹)^(q+1) • orderedDerivativeWithin S (List.replicate (q+1) dₜ) (F ∘ G) z =
      ((P^[q+1]) F) (G z)
    rw [Function.iterate_succ_apply',List.replicate_succ,orderedDerivativeWithin,pow_succ']
    exact hD

end ChaplyginBlowup.Acoustic
