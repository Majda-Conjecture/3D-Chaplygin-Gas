import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.MorawetzIdentity

/-! Estimate the contributions of the two forcing terms in the energy and radial momentum identities. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz
variable {ι : Type*}

namespace Variables

instance : Add (Variables ι) := ⟨fun U V => ⟨U.p+V.p,U.q+V.q,U.potential+V.potential⟩⟩

def ofFields (p ψ : ι × Space → ℝ) : Variables ι :=
  ⟨p,fun z => gradient (fun x => ψ (z.1,x)) z.2,ψ⟩

def radialTest (U : Variables ι) (R : ℝ) (z : ι × Space) : ℝ :=
  ⟪radialMultiplier R z.2,U.q z⟫ + radialWeight R z.2 * U.potential z

theorem radialTest_ofFields (p ψ : ι × Space → ℝ) (R : ℝ) (z : ι × Space) :
    (ofFields p ψ).radialTest R z = radialWeight R z.2 * dilation (fun x => ψ (z.1,x)) z.2 := by
  simp only [radialTest,ofFields,radialMultiplier,real_inner_smul_left,dilation,mul_add]

private theorem radialTest_add (U V : Variables ι) (R : ℝ) (z : ι × Space) :
    (U+V).radialTest R z = U.radialTest R z + V.radialTest R z := by
  change ⟪_,U.q z+V.q z⟫ + _*(U.potential z+V.potential z) = _
  rw [inner_add_right,mul_add]
  unfold radialTest
  ring

theorem radialTest_bound (U : Variables ι) {R : ℝ} (hR : 0 < R) {z : ι × Space} (hx : z.2 ≠ 0) :
    |U.radialTest R z| ≤ 2*U.size z := by
  obtain ⟨_,hq,hu⟩ := U.components_le_size z
  have hr := norm_pos_iff.mpr hx
  have hmax := hr.trans_le (le_max_left ‖z.2‖ R)
  have h₁ : |⟪radialMultiplier R z.2,U.q z⟫| ≤ U.size z := by
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (radialMultiplier_norm hR _) (norm_nonneg _)).trans (by simpa using hq))
  have h₂ : |radialWeight R z.2*U.potential z| ≤ |U.radial z| := by
    rw [radialWeight,radial,abs_mul,abs_of_nonneg (inv_nonneg.mpr hmax.le),abs_div,
      abs_of_nonneg (norm_nonneg _),div_eq_mul_inv,mul_comm |U.potential z|]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hmax hr).mpr (le_max_left ..)) (abs_nonneg _)
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂.trans hu])

end Variables

def energyWork (c : ι × Space → ℝ) (v : ι × Space → Space) (U F : Variables ι) (z : ι × Space) : ℝ :=
  ⟪vectorFlux (c z) (v z) (U.q z) (U.p z),F.q z⟫ + scalarFlux (c z) (v z) (U.q z) (U.p z)*F.p z

def momentumWork (R : ℝ) (U F : Variables ι) (z : ι × Space) : ℝ :=
  F.p z*U.radialTest R z + U.p z*F.radialTest R z

/-- The forcing terms on the right of the signed identity, in its original variables. -/
theorem momentumWork_ofFields (R : ℝ) (p ψ G f : ι × Space → ℝ) (z : ι × Space) :
    momentumWork R (.ofFields p ψ) (.ofFields G f) z =
      radialWeight R z.2*(G z*dilation (fun x => ψ (z.1,x)) z.2+p z*dilation (fun x => f (z.1,x)) z.2) := by
  simp only [momentumWork,Variables.radialTest_ofFields]
  simp only [Variables.ofFields]
  ring

private theorem vectorFlux_bound {c cMin cMax : ℝ} {v : Space} (h₀ : 0 < cMin)
    (hc : cMin ≤ c) (hv : ‖v‖ ≤ cMax) (U : Variables ι) (z : ι × Space) :
    ‖vectorFlux c v (U.q z) (U.p z)‖ ≤ (cMin⁻¹+cMax)*U.size z := by
  obtain ⟨hp,hq,_⟩ := U.components_le_size z
  have hpos := h₀.trans_le hc
  calc
    _ ≤ ‖c⁻¹ • U.q z‖ + ‖U.p z • v‖ := norm_sub_le _ _
    _ = c⁻¹*‖U.q z‖ + |U.p z| * ‖v‖ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),Real.norm_eq_abs]
    _ ≤ cMin⁻¹*U.size z + U.size z*cMax := add_le_add
      (mul_le_mul ((inv_le_inv₀ hpos h₀).mpr hc) hq (norm_nonneg _) (inv_nonneg.mpr h₀.le))
      (mul_le_mul hp hv (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

private theorem scalarFlux_bound {c cMax : ℝ} {v : Space} (hc : 0 ≤ c)
    (h₁ : c ≤ cMax) (hv : ‖v‖ ≤ cMax) (U : Variables ι) (z : ι × Space) :
    |scalarFlux c v (U.q z) (U.p z)| ≤ (cMax^3+cMax)*U.size z := by
  obtain ⟨hp,hq,_⟩ := U.components_le_size z
  calc
    _ ≤ |c^3*U.p z| + |⟪v,U.q z⟫| := abs_sub _ _
    _ ≤ cMax^3*U.size z + cMax*U.size z := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hc 3)]
      exact add_le_add (mul_le_mul (pow_le_pow_left₀ hc h₁ _) hp (abs_nonneg _) (pow_nonneg (hc.trans h₁) _))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hv hq (norm_nonneg _) (hc.trans h₁)))
    _ = _ := by ring

def workConstant (cMin cMax : ℝ) : ℝ := cMin⁻¹+cMax^3+2*cMax+4

theorem work_bound {cMin cMax R : ℝ} (h₀ : 0 < cMin) (hR : 0 < R)
    (c : ι × Space → ℝ) (v : ι × Space → Space) (U F : Variables ι) {z : ι × Space} (hx : z.2 ≠ 0)
    (hc : cMin ≤ c z) (h₁ : c z ≤ cMax) (hv : ‖v z‖ ≤ c z) :
    |energyWork c v U F z| + |momentumWork R U F z| ≤ workConstant cMin cMax * (U.size z*F.size z) := by
  obtain ⟨hp,hq,_⟩ := F.components_le_size z
  have u₀ : 0 ≤ U.size z := Real.sqrt_nonneg _
  have f₀ : 0 ≤ F.size z := Real.sqrt_nonneg _
  have cm := (h₀.trans_le hc).le.trans h₁
  have hV := vectorFlux_bound h₀ hc (hv.trans h₁) U z
  have hS := scalarFlux_bound (h₀.trans_le hc).le h₁ (hv.trans h₁) U z
  have hQ : |⟪vectorFlux (c z) (v z) (U.q z) (U.p z),F.q z⟫| ≤ (cMin⁻¹+cMax)*U.size z*F.size z :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hV hq (norm_nonneg _) (by positivity))
  have hG : |scalarFlux (c z) (v z) (U.q z) (U.p z)*F.p z| ≤ (cMax^3+cMax)*U.size z*F.size z := by
    rw [abs_mul]
    exact mul_le_mul hS hp (abs_nonneg _) (by positivity)
  have hP : |F.p z*U.radialTest R z| ≤ F.size z*(2*U.size z) := by
    rw [abs_mul]
    exact mul_le_mul hp (U.radialTest_bound hR hx) (abs_nonneg _) f₀
  have hF : |U.p z*F.radialTest R z| ≤ U.size z*(2*F.size z) := by
    rw [abs_mul]
    exact mul_le_mul (U.components_le_size z).1 (F.radialTest_bound hR hx) (abs_nonneg _) u₀
  refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
  exact (add_le_add (add_le_add hQ hG) (add_le_add hP hF)).trans_eq (by unfold workConstant; ring)

private def workMagnitude (R : ℝ) (c : ι × Space → ℝ) (v : ι × Space → Space) (U F : Variables ι)
    (z : ι × Space) : ℝ≥0∞ := ‖energyWork c v U F z‖ₑ + ‖momentumWork R U F z‖ₑ

private theorem workMagnitude_add_le (R : ℝ) (c : ι × Space → ℝ) (v : ι × Space → Space)
    (U F H : Variables ι) (z : ι × Space) :
    workMagnitude R c v U (F+H) z ≤ workMagnitude R c v U F z + workMagnitude R c v U H z := by
  have he : energyWork c v U (F+H) z = energyWork c v U F z + energyWork c v U H z := by
    change ⟪_,F.q z+H.q z⟫ + _*(F.p z+H.p z) = _
    rw [inner_add_right,mul_add]
    unfold energyWork
    ring
  have hm : momentumWork R U (F+H) z = momentumWork R U F z + momentumWork R U H z := by
    simp only [momentumWork,Variables.radialTest_add]
    change (F.p z+H.p z)*_+_*(F.radialTest R z+H.radialTest R z) = _
    ring
  unfold workMagnitude
  rw [he,hm]
  exact (add_le_add (enorm_add_le _ _) (enorm_add_le _ _)).trans_eq (by ac_rfl)

private theorem workMagnitude_le {cMin cMax R : ℝ} (h₀ : 0 < cMin) (hR : 0 < R)
    (c : ι × Space → ℝ) (v : ι × Space → Space) (U F : Variables ι) {z : ι × Space} (hx : z.2 ≠ 0)
    (hc : cMin ≤ c z) (h₁ : c z ≤ cMax) (hv : ‖v z‖ ≤ c z) :
    workMagnitude R c v U F z ≤ ENNReal.ofReal (workConstant cMin cMax)*(‖U.size z‖ₑ*‖F.size z‖ₑ) := by
  have cm := (h₀.trans_le hc).le.trans h₁
  have hK : 0 ≤ workConstant cMin cMax := by unfold workConstant; positivity
  have h := ENNReal.ofReal_le_ofReal (work_bound h₀ hR c v U F hx hc h₁ hv)
  simpa only [workMagnitude,ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← Real.norm_eq_abs,ofReal_norm,ENNReal.ofReal_mul hK,
    ENNReal.ofReal_mul (show 0 ≤ U.size z from Real.sqrt_nonneg _),
    Real.enorm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _),
    Real.enorm_of_nonneg (show 0 ≤ F.size z from Real.sqrt_nonneg _)] using h

/-- Both source terms for the same split F = F⁰ + Fʷ. The right side uses only
(G,∇f) of each source. Neither a finite LE norm in advance nor a separate norm
for f/r is an assumption. -/
theorem mixed_source_work [MeasurableSpace ι] (τ : Measure ι) [SFinite τ] {cMin cMax R : ℝ} (h₀ : 0 < cMin) (hR : 0 < R)
    (c : ι × Space → ℝ) (v : ι × Space → Space)
    (hc : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z)
    (U F H : Variables ι) (hu : U.Sobolev τ) (hf : F.Sobolev τ) (hh : H.Sobolev τ) :
    (∫⁻ z, ‖energyWork c v U (F+H) z‖ₑ + ‖momentumWork R U (F+H) z‖ₑ ∂τ.prod volume) ≤
      9 * ENNReal.ofReal (workConstant cMin cMax) *
        (peakNorm τ U.kinetic * ordinaryNorm τ F.kinetic + localEnergy τ U.size * sourceNorm τ H.kinetic) := by
  let K := ENNReal.ofReal (workConstant cMin cMax)
  have ho := ordinary_pairing τ hu.size_meas hf.size_meas
  have hw : (∫⁻ z, ‖U.size z‖ₑ * ‖H.size z‖ₑ ∂τ.prod volume) ≤ localEnergy τ U.size * sourceNorm τ H.size := by
    simpa only [Real.inner_apply,enorm_mul,mul_comm] using absolute_pairing_bound τ hu.size_meas hh.size_meas
  calc
    _ ≤ ∫⁻ z, K*(‖U.size z‖ₑ*‖F.size z‖ₑ+‖U.size z‖ₑ*‖H.size z‖ₑ) ∂τ.prod volume := by
      apply lintegral_mono_ae
      filter_upwards [hc,Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with z hz hx
      exact (workMagnitude_add_le R c v U F H z).trans ((add_le_add
        (workMagnitude_le h₀ hR c v U F hx hz.1 hz.2.1 hz.2.2)
        (workMagnitude_le h₀ hR c v U H hx hz.1 hz.2.1 hz.2.2)).trans_eq (mul_add _ _ _).symm)
    _ = K*((∫⁻ z, ‖U.size z‖ₑ*‖F.size z‖ₑ ∂τ.prod volume) + ∫⁻ z, ‖U.size z‖ₑ*‖H.size z‖ₑ ∂τ.prod volume) := by
      rw [lintegral_const_mul' K _ ENNReal.ofReal_ne_top,
        lintegral_add_left' (f := fun z => ‖U.size z‖ₑ*‖F.size z‖ₑ) (hu.size_meas.enorm.mul hf.size_meas.enorm)]
    _ ≤ K*((3*peakNorm τ U.kinetic)*(3*ordinaryNorm τ F.kinetic)+localEnergy τ U.size*(9*sourceNorm τ H.kinetic)) := by
      exact mul_le_mul_right (add_le_add (ho.trans (mul_le_mul' hu.peak_bound hf.ordinary_bound))
        (hw.trans (mul_le_mul_right hh.weighted_bound _))) _
    _ = _ := by change _ = 9*K*_; ring

end ChaplyginBlowup.Acoustic
