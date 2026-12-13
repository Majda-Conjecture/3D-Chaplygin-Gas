import ChaplyginBlowup.SoundProfileExpansion

/-! Apply the two time derivatives used in the manuscript before
estimating the spatial derivatives on the physical phase graph. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "dₜ" => ((1,0) : SpaceTime)
local notation "dₚ" => (((1,0),0) : SpaceTime × ℝ)
local notation "dθ" => ((0,1) : SpaceTime × ℝ)

theorem directional_phaseGraph_time {freq : ℝ} {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E}
    {z : SpaceTime} (hφ : DifferentiableAt ℝ φ z)
    (hF : DifferentiableAt ℝ F (phaseGraph freq φ z)) :
    directional dₜ (F ∘ phaseGraph freq φ) z =
      directional dₚ F (phaseGraph freq φ z) +
        (freq*directional dₜ φ z) • directional dθ F (phaseGraph freq φ z) := by
  have hG := (hasFDerivAt_id z).prodMk (hφ.hasFDerivAt.const_smul freq)
  have h := (hF.hasFDerivAt.comp z hG).fderiv
  unfold directional
  rw [h]
  let a := freq * fderiv ℝ φ z dₜ
  change fderiv ℝ F (phaseGraph freq φ z) (dₜ,a) =
    fderiv ℝ F (phaseGraph freq φ z) dₚ + a • fderiv ℝ F (phaseGraph freq φ z) dθ
  rw [show (dₜ,a) = dₚ + a • dθ from by simp,map_add,map_smul]

set_option maxHeartbeats 5700000 in
theorem directional_phaseGraph_time_two {freq : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E}
    (hφ : ContDiffOn ℝ ∞ φ O) (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) :
    let w := phaseGraph freq φ z
    let a := freq*directional dₜ φ z
    directional dₜ (directional dₜ (F ∘ phaseGraph freq φ)) z =
      directional dₚ (directional dₚ F) w +
      (2*a) • directional dₚ (directional dθ F) w +
      (freq*directional dₜ (directional dₜ φ) z) • directional dθ F w +
      a^2 • directional dθ (directional dθ F) w := by
  intro w a
  let G := phaseGraph freq φ
  let Ω := O ×ˢ (univ : Set ℝ)
  let A := directional dₚ F
  let B := directional dθ F
  let k (y : SpaceTime) := freq*directional dₜ φ y
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hmaps : MapsTo G O Ω := fun _ hy => ⟨hy,mem_univ _⟩
  have hG : ContDiffOn ℝ ∞ G O := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hA : ContDiffOn ℝ ∞ A Ω := directional_contDiffOn hΩ dₚ hF
  have hB : ContDiffOn ℝ ∞ B Ω := directional_contDiffOn hΩ dθ hF
  have hDφ : ContDiffOn ℝ ∞ (directional dₜ φ) O := directional_contDiffOn hO dₜ hφ
  have hφD (y : SpaceTime) (hy : y ∈ O) : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hFirst : EqOn (directional dₜ (F ∘ G)) (fun y => A (G y)+k y • B (G y)) O :=
    fun y hy => directional_phaseGraph_time (hφD y hy)
      ((hF.contDiffAt (hΩ.mem_nhds (hmaps hy))).differentiableAt (by simp))
  have hT := directional_congr hO dₜ hFirst hz
  have hAg := ((hA.comp hG hmaps).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hBg := ((hB.comp hG hmaps).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hk := ((hDφ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_mul freq
  have hprod := hAg.hasFDerivAt.add (hk.smul hBg.hasFDerivAt)
  have hSecond :
      directional dₜ (fun y => A (G y)+k y • B (G y)) z =
        directional dₜ (A ∘ G) z + a • directional dₜ (B ∘ G) z +
          (freq*directional dₜ (directional dₜ φ) z) • B w := by
    unfold directional
    rw [show fderiv ℝ (fun y => A (G y)+k y • B (G y)) z = _ from hprod.fderiv]
    simp only [add_apply,smul_apply,smulRight_apply,smul_eq_mul,a,w,G,add_assoc,
      Function.comp_apply,directional] <;> rfl
  have hMixed : directional dθ A w = directional dₚ B w :=
    directional_comm hΩ dθ dₚ hF (hmaps hz)
  rw [hT,hSecond,directional_phaseGraph_time (hφD z hz)
      ((hA.contDiffAt (hΩ.mem_nhds (hmaps hz))).differentiableAt (by simp)),
    directional_phaseGraph_time (hφD z hz)
      ((hB.contDiffAt (hΩ.mem_nhds (hmaps hz))).differentiableAt (by simp)),hMixed]
  change directional dₚ A w+a • directional dₚ B w+
      a • (directional dₚ B w+a • directional dθ B w)+
        (freq*directional dₜ (directional dₜ φ) z) • B w = _
  module

theorem fderiv_spacetimeAngle_periodic {p : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {V : SpaceTime × ℝ → E}
    (hV : ∀ z ∈ O, Function.Periodic (fun θ => V (z,θ)) p)
    {z : SpaceTime} (hz : z ∈ O) (θ : ℝ) :
    fderiv ℝ V (z,θ+p) = fderiv ℝ V (z,θ) := by
  let d : SpaceTime × ℝ := (0,p)
  have hNear : (fun w : SpaceTime × ℝ => V (w+d)) =ᶠ[𝓝 (z,θ)] V := by
    filter_upwards [continuous_fst.continuousAt.eventually (hO.mem_nhds hz)] with w hw
    rcases w with ⟨y,s⟩
    simpa only [d,Prod.mk_add_mk,add_zero] using hV y hw s
  have h := hNear.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h
  simpa only [d,Prod.mk_add_mk,add_zero] using h

/-- The time derivative divided by the fast frequency, before
restriction from the cylinder to the physical phase graph. -/
def phaseScaledTimeOperator (r : ℝ) (φ : SpaceTime → ℝ)
    (F : SpaceTime × ℝ → E) (w : SpaceTime × ℝ) : E :=
  r • directional dₚ F w + directional dₜ φ w.1 • directional dθ F w

theorem phaseScaledTimeOperator_contDiffOn
    {O : Set SpaceTime} (hO : IsOpen O) (r : ℝ)
    {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ ∞ φ O)
    {F : SpaceTime × ℝ → E} (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (phaseScaledTimeOperator r φ F) (O ×ˢ (univ : Set ℝ)) := by
  have hΩ : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
  exact ((directional_contDiffOn hΩ dₚ hF).const_smul r).add
    (((directional_contDiffOn hO dₜ hφ).comp contDiff_fst.contDiffOn
      (fun _ hw => hw.1)).smul (directional_contDiffOn hΩ dθ hF))

theorem phaseScaledTimeOperator_periodic
    {p : ℝ} {O : Set SpaceTime} (hO : IsOpen O) (r : ℝ) (φ : SpaceTime → ℝ)
    {F : SpaceTime × ℝ → E}
    (hF : ∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p)
    {z : SpaceTime} (hz : z ∈ O) :
    Function.Periodic (fun θ => phaseScaledTimeOperator r φ F (z,θ)) p := by
  intro θ
  change phaseScaledTimeOperator r φ F (z,θ+p) = phaseScaledTimeOperator r φ F (z,θ)
  simp only [phaseScaledTimeOperator,directional,fderiv_spacetimeAngle_periodic hO hF hz θ]

theorem phaseScaledTimeOperator_eval {freq : ℝ} (hf : freq ≠ 0)
    {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E} {z : SpaceTime}
    (hφ : DifferentiableAt ℝ φ z) (hF : DifferentiableAt ℝ F (phaseGraph freq φ z)) :
    freq⁻¹ • directional dₜ (F ∘ phaseGraph freq φ) z =
      phaseScaledTimeOperator freq⁻¹ φ F (phaseGraph freq φ z) := by
  rw [directional_phaseGraph_time hφ hF,smul_add,smul_smul]
  change _ = freq⁻¹ • directional dₚ F _ + directional dₜ φ z • directional dθ F _
  rw [← mul_assoc,inv_mul_cancel₀ hf,one_mul]

set_option maxHeartbeats 7500000 in
theorem phaseScaledTimeIterate_eval
    {O : Set SpaceTime} (hO : IsOpen O) {freq : ℝ} (hf : freq ≠ 0)
    {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ ∞ φ O)
    {F : SpaceTime × ℝ → E} (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ))) (n : ℕ) :
    EqOn
      (fun z => (freq⁻¹)^n • orderedDerivative (List.replicate n dₜ) (F ∘ phaseGraph freq φ) z)
      (((phaseScaledTimeOperator freq⁻¹ φ)^[n]) F ∘ phaseGraph freq φ) O := by
  let G := phaseGraph freq φ
  let A := phaseScaledTimeOperator (E := E) freq⁻¹ φ
  let Ω := O ×ˢ (univ : Set ℝ)
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hMaps : MapsTo G O Ω := fun _ hz => ⟨hz,mem_univ _⟩
  have hG : ContDiffOn ℝ ∞ G O := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hSmooth (j : ℕ) : ContDiffOn ℝ ∞ ((A^[j]) F) Ω := by
    induction j with
    | zero => exact hF
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact phaseScaledTimeOperator_contDiffOn hO _ hφ ih
  change EqOn (fun z => (freq⁻¹)^n • orderedDerivative (List.replicate n dₜ) (F ∘ G) z)
    (((A^[n]) F) ∘ G) O
  induction n with
  | zero => intro z _; simp [orderedDerivative]
  | succ n ih =>
    intro z hz
    let H := orderedDerivative (List.replicate n dₜ) (F ∘ G)
    have hH : DifferentiableAt ℝ H z :=
      ((orderedDerivative_contDiffOn hO (List.replicate n dₜ) (hF.comp hG hMaps)).contDiffAt
        (hO.mem_nhds hz)).differentiableAt (by simp)
    have hd : fderiv ℝ (fun y => (freq⁻¹)^n • H y) z =
        (freq⁻¹)^n • fderiv ℝ H z := (hH.hasFDerivAt.const_smul ((freq⁻¹)^n)).fderiv
    have hR := directional_congr hO dₜ ih hz
    have hφz := (hφ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hFz := ((hSmooth n).contDiffAt (hΩ.mem_nhds (hMaps hz))).differentiableAt (by simp)
    change (freq⁻¹)^(n+1) • directional dₜ H z = ((A^[n+1]) F) (G z)
    rw [Function.iterate_succ_apply']
    calc
      _ = freq⁻¹ • directional dₜ (fun y => (freq⁻¹)^n • H y) z := by
        simp only [directional,hd,smul_apply,smul_smul,pow_succ,mul_comm freq⁻¹]
      _ = freq⁻¹ • directional dₜ (((A^[n]) F) ∘ G) z := congrArg (freq⁻¹ • ·) hR
      _ = _ := phaseScaledTimeOperator_eval hf hφz hFz

end ChaplyginBlowup.Acoustic
