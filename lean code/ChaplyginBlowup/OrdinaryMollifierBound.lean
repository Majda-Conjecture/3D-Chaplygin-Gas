import ChaplyginBlowup.MollifierLpBounds
import ChaplyginBlowup.LocalSourceNorm
import ChaplyginBlowup.MassWeightedEstimate

/-! Spacetime convolution is a contraction in L¹ₜL²ₓ. Apply Tonelli's theorem twice and then the Cauchy–Schwarz inequality in space. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]

theorem slice_l2_measurable {F : X × Y → E} (hm : StronglyMeasurable F) (μ : Measure Y) [SFinite μ] :
    Measurable (fun x => eLpNorm (fun y => F (x,y)) 2 μ) := by
  have eqn (x) : eLpNorm (fun y => F (x,y)) 2 μ = (∫⁻ y, ‖F (x,y)‖ₑ^2 ∂μ)^((2:ℝ)⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  simp_rw [eqn]
  exact ((hm.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := μ)).pow_const _

variable [NormedSpace ℝ E]

theorem average_l2_le {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (F : X × Y → E) (hm : StronglyMeasurable F) :
    eLpNorm (fun x => ∫ y, F (x,y) ∂ν) 2 μ ≤ ∫⁻ y, eLpNorm (fun x => F (x,y)) 2 μ ∂ν := by
  let H (p : X × Y) := ‖F p‖ₑ
  let N (y : Y) := eLpNorm (fun x => F (x,y)) 2 μ
  have mN : Measurable N := slice_l2_measurable (hm.comp_measurable measurable_swap) μ
  let K (p : X × (Y × Y)) := H (p.1,p.2.1)*H (p.1,p.2.2)
  have mK : Measurable K := (hm.enorm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hm.enorm.comp (measurable_fst.prodMk measurable_snd.snd))
  have mx (x : X) : (∫⁻ y, H (x,y) ∂ν)^2 = ∫⁻ p, K (x,p) ∂ν.prod ν := by
    rw [pow_two]
    exact (lintegral_prod_mul (hm.enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hm.enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  have pair (p : Y × Y) : (∫⁻ x, K (x,p) ∂μ) ≤ N p.1*N p.2 := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun x => H (x,p.1)) (g := fun x => H (x,p.2))
      (hm.enorm.comp (measurable_id.prodMk measurable_const)).aemeasurable
      (hm.enorm.comp (measurable_id.prodMk measurable_const)).aemeasurable
    simpa only [N,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat,H,Pi.mul_apply,K] using h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  simp only [ENNReal.rpow_two,l2_square_integral]
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, H (x,y) ∂ν)^2 ∂μ :=
      lintegral_mono (fun _ => pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2)
    _ = ∫⁻ p, ∫⁻ x, K (x,p) ∂μ ∂ν.prod ν := by simp_rw [mx]; exact lintegral_lintegral_swap mK.aemeasurable
    _ ≤ ∫⁻ p, N p.1*N p.2 ∂ν.prod ν := lintegral_mono pair
    _ = _ := by rw [lintegral_prod_mul mN.aemeasurable mN.aemeasurable,pow_two]

omit [NormedSpace ℝ E] in
theorem ordinaryNorm_congr {u v : SpaceTime → E} {τ : Measure ℝ} (h : u =ᵐ[τ.prod volume] v) :
    ordinaryNorm τ u = ordinaryNorm τ v :=
  lintegral_congr_ae ((Measure.ae_ae_of_ae_prod h).mono fun _ ht => eLpNorm_congr_ae ht)

theorem mollify_ordinaryNorm_le (n : ℕ) {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume) :
    ordinaryNorm volume (mollify (smoothingKernel n) u) ≤ ordinaryNorm volume u := by
  let v := hm.mk u
  have hv : StronglyMeasurable v := hm.stronglyMeasurable_mk
  have he : u =ᵐ[volume] v := hm.ae_eq_mk
  rw [mollify_congr_ae _ he,ordinaryNorm_congr he]
  let ν := bumpMeasure (smoothingBump n)
  let N (t : ℝ) := eLpNorm (fun x => v (t,x)) 2 volume
  have hN : Measurable N := slice_l2_measurable hv volume
  have pt (t : ℝ) : eLpNorm (fun x => mollify (smoothingKernel n) v (t,x)) 2 volume ≤ ∫⁻ y, N (t-y.1) ∂ν := by
    let F (z : Space × SpaceTime) := v (t-z.2.1,z.1-z.2.2)
    have mF : StronglyMeasurable F := hv.comp_measurable
      ((measurable_const.sub measurable_snd.fst).prodMk (measurable_fst.sub measurable_snd.snd))
    have eqn (y : SpaceTime) : eLpNorm (fun x => F (x,y)) 2 volume = N (t-y.1) := by
      let fy (x : Space) := v (t-y.1,x)
      have my : StronglyMeasurable fy := hv.comp_measurable (measurable_const.prodMk measurable_id)
      change eLpNorm (fy ∘ (fun x : Space => x-y.2)) 2 volume = eLpNorm fy 2 volume
      exact eLpNorm_comp_measurePreserving my.aestronglyMeasurable (measurePreserving_sub_right volume y.2)
    have havg (x : Space) : mollify (smoothingKernel n) v (t,x) = ∫ y, F (x,y) ∂ν :=
      mollify_as_average (smoothingBump n) v (t,x)
    simp_rw [havg]
    exact (average_l2_le F mF).trans_eq (lintegral_congr fun y => eqn y)
  have m : Measurable (fun p : ℝ × SpaceTime => N (p.1-p.2.1)) := hN.comp (measurable_fst.sub measurable_snd.fst)
  have tr (y : SpaceTime) : (∫⁻ t, N (t-y.1)) = ∫⁻ t, N t :=
    (measurePreserving_sub_right (volume : Measure ℝ) y.1).lintegral_comp hN
  calc
    _ ≤ ∫⁻ t, ∫⁻ y, N (t-y.1) ∂ν := lintegral_mono pt
    _ = ∫⁻ y, ∫⁻ t, N (t-y.1) ∂volume ∂ν := lintegral_lintegral_swap m.aemeasurable
    _ = _ := by simp_rw [tr]; simp [ν,N,ordinaryNorm]

end ChaplyginBlowup.Acoustic
