import ChaplyginBlowup.AcousticMassSourceNorms
import ChaplyginBlowup.AcousticWindowEstimate
import ChaplyginBlowup.ConjugatingWeight

/-! The spatial weight produces acoustic source terms of the same differential order. The pressure term uses the mass potential.
The ordinary source bound holds on every subinterval for the potential chosen on the full interval. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Helmholtz

/-- The part of the scalar source with the log gradient of the weight,
where `p = c⁻²σ` and `q = ∇ψ`. -/
def conjugatingScalarSource (c p : ℝ) (v q g : Space) : ℝ :=
  ⟪v,g⟫ * p - c⁻¹ * ⟪g,q⟫

/-- The corresponding vector source before applying the mass potential. -/
def conjugatingPressureSource (c p : ℝ) (v q g : Space) : Space :=
  ⟪v,g⟫ • q - (c^3*p) • g

theorem conjugatingSource_pair_bound {cMin cMax c : ℝ}
    (hm : 0 < cMin) (hc : cMin ≤ c) (hC : c ≤ cMax)
    (p : ℝ) (v q g : Space) (hv : ‖v‖ ≤ cMax) :
    let E := Real.sqrt (p^2 + ‖q‖^2)
    ‖conjugatingScalarSource c p v q g‖ ≤ (cMax+cMin⁻¹) * ‖g‖ * E ∧
    ‖conjugatingPressureSource c p v q g‖ ≤ (cMax+cMax^3) * ‖g‖ * E := by
  intro E
  have hp : ‖p‖ ≤ E := Real.le_sqrt_of_sq_le (by
    rw [Real.norm_eq_abs,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _))
  have hq : ‖q‖ ≤ E := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg p))
  have hc₀ := hm.trans_le hc
  have hM₀ := hc₀.trans_le hC
  have hInv : c⁻¹ ≤ cMin⁻¹ := (inv_le_inv₀ hc₀ hm).mpr hc
  have hCube : c^3 ≤ cMax^3 := pow_le_pow_left₀ hc₀.le hC _
  have hvg : |⟪v,g⟫| ≤ cMax * ‖g‖ :=
    (abs_real_inner_le_norm v g).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have hgq : |⟪g,q⟫| ≤ ‖g‖ * E :=
    (abs_real_inner_le_norm g q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  constructor
  · unfold conjugatingScalarSource
    calc
      _ ≤ ‖⟪v,g⟫ * p‖ + ‖c⁻¹ * ⟪g,q⟫‖ := norm_sub_le _ _
      _ = |⟪v,g⟫| * ‖p‖ + c⁻¹ * |⟪g,q⟫| := by
        rw [norm_mul,norm_mul,Real.norm_eq_abs ⟪v,g⟫,Real.norm_eq_abs ⟪g,q⟫,
          Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
      _ ≤ cMax * ‖g‖ * E + cMin⁻¹ * (‖g‖ * E) := add_le_add
        (mul_le_mul hvg hp (norm_nonneg _) (by positivity))
        (mul_le_mul hInv hgq (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · unfold conjugatingPressureSource
    calc
      _ ≤ ‖⟪v,g⟫ • q‖ + ‖(c^3*p) • g‖ := norm_sub_le _ _
      _ = |⟪v,g⟫| * ‖q‖ + c^3 * ‖p‖ * ‖g‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs ⟪v,g⟫,norm_mul,
          Real.norm_of_nonneg (pow_nonneg hc₀.le _)]
      _ ≤ cMax * ‖g‖ * E + cMax^3 * E * ‖g‖ := add_le_add
        (mul_le_mul hvg hq (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul hCube hp (norm_nonneg _) (by positivity))
          (norm_nonneg _))
      _ = _ := by ring

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem componentNorm_rate {E : Type*} [NormedAddCommGroup E]
    (F : A → SpaceTime → E) (U : A → Variables ℝ) {z : SpaceTime} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ i, ‖F i z‖ ≤ k * (U i).kinetic z) :
    componentNorm F z ≤ k * ‖familyKinetic U z‖ := by
  have hh : componentNorm F z ≤ componentNorm (fun i w => k * (U i).kinetic w) z := by
    apply componentNorm_mono
    intro i
    exact (h i).trans (le_abs_self _)
  rw [Real.norm_of_nonneg (componentNorm_nonneg _ _)]
  exact hh.trans_eq (componentNorm_const_mul (fun i => (U i).kinetic) z k hk)

set_option maxHeartbeats 2000000 in
/-- Construct the actual ordinary source piece in the high-order acoustic
estimate. The ordinary norm of the very same projected source on every
subinterval has rate proportional to the inverse spatial scale. -/
theorem exists_conjugating_acoustic_mass_source (τ : Measure ℝ) [SFinite τ]
    (a : ℝ) {R : ℝ} (hR : 0 < R) {cMin cMax : ℝ} (hm : 0 < cMin) (hMC : cMin ≤ cMax)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (mc : Measurable c) (mv : AEStronglyMeasurable v (τ.prod volume))
    (hc₀ : ∀ t, 0 < c (t,0))
    (hc : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ cMax)
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ annularDensityThreshold)
    (U : A → Variables ℝ) (hU : ∀ i, (U i).Sobolev τ)
    (hkin : ∀ i, ∀ᵐ t ∂τ, MemLp (fun x => (U i).kinetic (t,x)) 2 volume) :
    let g := fun z : SpaceTime => gradient (fun y => Real.log (conjugatingWeight a R y)) z.2
    let p := fun i z => conjugatingScalarSource (c z) ((U i).p z) (v z) ((U i).q z) (g z)
    let J := fun i z => conjugatingPressureSource (c z) ((U i).p z) (v z) ((U i).q z) (g z)
    let C := (cMax+cMin⁻¹+massEstimateConstant*(cMax+cMax^3)) * (|a|/2)
    ∃ W : A → Variables ℝ,
      (∀ i, (W i).p = p i ∧ (W i).Sobolev τ ∧
        IsMassSource τ (fun t x => (c (t,x))⁻¹) (J i) (W i)) ∧
      ∀ (σ : Measure ℝ) [SFinite σ], σ ≤ τ →
        ordinaryNorm σ (familyKinetic W) ≤ ENNReal.ofReal (C/R) * ordinaryNorm σ (familyKinetic U) := by
  intro g p J C
  let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
  let k := |a|/(2*R)
  let kP := (cMax+cMin⁻¹)*k
  let kJ := (cMax+cMax^3)*k
  have hM₀ : 0 < cMax := hm.trans_le hMC
  have hkP : 0 ≤ kP := by dsimp only [kP,k]; positivity
  have hkJ : 0 ≤ kJ := by dsimp only [kJ,k]; positivity
  have g_cont : Continuous g := by
    have hg : g = fun z : SpaceTime => (a/(R^2+‖z.2‖^2)) • z.2 :=
      funext fun z => conjugatingWeight_log_gradient a hR z.2
    have hd (z : SpaceTime) : R^2+‖z.2‖^2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (pow_pos hR 2) (sq_nonneg _)).ne'
    rw [hg]
    exact (continuous_const.div (continuous_const.add (continuous_snd.norm.pow 2)) hd).smul continuous_snd
  have mg : AEStronglyMeasurable g (τ.prod volume) := g_cont.aestronglyMeasurable
  have mb : AEStronglyMeasurable (fun z => ⟪v z,g z⟫) (τ.prod volume) := mv.inner mg
  have mP (i : A) : AEStronglyMeasurable (p i) (τ.prod volume) :=
    (mb.mul (hU i).p_meas).sub (mc.inv.aestronglyMeasurable.mul (mg.inner (hU i).q_meas))
  have mJ (i : A) : AEStronglyMeasurable (J i) (τ.prod volume) :=
    (mb.smul (hU i).q_meas).sub (((mc.pow_const 3).aestronglyMeasurable.mul (hU i).p_meas).smul mg)
  have bound : ∀ᵐ z ∂τ.prod volume, ∀ i,
      ‖p i z‖ ≤ kP * (U i).kinetic z ∧ ‖J i z‖ ≤ kJ * (U i).kinetic z := by
    filter_upwards [hc] with z hz i
    have hg := (conjugatingWeight_log_gradient_bounds a hR z.2).1
    have h := conjugatingSource_pair_bound hm hz.1 hz.2.1 ((U i).p z) (v z)
      ((U i).q z) (g z) hz.2.2
    exact ⟨h.1.trans (by dsimp only [kP,k,Variables.kinetic]; gcongr),
      h.2.trans (by dsimp only [kJ,k,Variables.kinetic]; gcongr)⟩
  have hJ (i : A) : ∀ᵐ t ∂τ, MemLp (fun x => J i (t,x)) 2 volume := by
    filter_upwards [hkin i,(mJ i).prodMk_left,Measure.ae_ae_of_ae_prod bound] with t ht hmJ hb
    apply (ht.const_smul kJ).mono' hmJ
    exact hb.mono fun x hx => (hx i).2
  have mρ : Measurable (Function.uncurry ρ) := mc.inv
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hc₀ t)
  obtain ⟨W,hW⟩ := exists_family_mass_source τ hρ₀ mρ hρ p J mP mJ hJ
  refine ⟨W,hW,?_⟩
  intro σ _ hστ
  have hprod : σ.prod volume ≤ τ.prod (volume : Measure Space) := Measure.prod_mono hστ le_rfl
  have hS (i : A) := sobolev_measure_mono hστ (hW i).2.1
  have hraw := (family_mass_source_norms σ hρ₀ mρ hρ W J hS
    (fun i => (hW i).2.2.mono hστ) (fun i => (mJ i).mono_measure hprod)).1
  have hP' : ordinaryNorm σ (componentNorm (fun i => (W i).p)) ≤
      ENNReal.ofReal kP * ordinaryNorm σ (familyKinetic U) := by
    apply ordinaryNorm_le_rate_of_ae hkP
    filter_upwards [ae_mono hprod bound] with z hz
    simpa only [(fun i => (hW i).1),Real.norm_of_nonneg (componentNorm_nonneg _ _)] using
      componentNorm_rate p U hkP (fun i => (hz i).1)
  have hJ' : ordinaryNorm σ (componentNorm J) ≤
      ENNReal.ofReal kJ * ordinaryNorm σ (familyKinetic U) := by
    apply ordinaryNorm_le_rate_of_ae hkJ
    filter_upwards [ae_mono hprod bound] with z hz
    simpa only [Real.norm_of_nonneg (componentNorm_nonneg _ _)] using
      componentNorm_rate J U hkJ (fun i => (hz i).2)
  refine hraw.trans ((add_le_add hP' (mul_le_mul_right hJ' _)).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul massEstimateConstant_pos.le, ← add_mul,
    ← ENNReal.ofReal_add hkP (mul_nonneg massEstimateConstant_pos.le hkJ)]
  congr 2
  dsimp only [kP,kJ,k,C]
  ring

end ChaplyginBlowup.Acoustic
