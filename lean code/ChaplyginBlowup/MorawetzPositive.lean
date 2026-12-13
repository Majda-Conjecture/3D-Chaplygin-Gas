import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.SphericalShell

/-! The volume and surface terms in the Morawetz identity control the spacetime local energy norms of all three unknowns. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic
variable {ι : Type*} [MeasurableSpace ι]

def bulkMass (τ : Measure ι) (R : ℝ) (c : ι × Space → ℝ) (U : Variables ι) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (radialBulk R (c z)⁻¹ ((c z)^3) (U.p z) z.2 (U.q z)) ∂τ.prod volume

def surfaceDensity (c : ι × Space → ℝ) (U : Variables ι) (z : ι × Space) : ℝ≥0∞ :=
  ENNReal.ofReal ((c z)⁻¹*(U.potential z)^2)

def surfaceMass (τ : Measure ι) (R : ℝ) (c : ι × Space → ℝ) (U : Variables ι) : ℝ≥0∞ :=
  2⁻¹*((ENNReal.ofReal (R^2))⁻¹ * ∫⁻ x, ∫⁻ t, surfaceDensity c U (t,x) ∂τ ∂surfaceMeasure R)

def positiveMass (τ : Measure ι) (c : ι × Space → ℝ) (U : Variables ι) : ℝ≥0∞ :=
  ⨆ R : Ioi (0:ℝ), bulkMass τ R c U + surfaceMass τ R c U

private theorem bulk_le_positive (τ : Measure ι) (c : ι × Space → ℝ) (U : Variables ι)
    {R : ℝ} (hR : 0 < R) : bulkMass τ R c U ≤ positiveMass τ c U :=
  (le_add_of_nonneg_right (show 0 ≤ surfaceMass τ R c U from bot_le)).trans
    (le_iSup (fun r : Ioi (0:ℝ) => bulkMass τ r c U + surfaceMass τ r c U) ⟨R,hR⟩)

private theorem surface_le_positive (τ : Measure ι) (c : ι × Space → ℝ) (U : Variables ι)
    {R : ℝ} (hR : 0 < R) : surfaceMass τ R c U ≤ positiveMass τ c U :=
  (le_add_of_nonneg_left (show 0 ≤ bulkMass τ R c U from bot_le)).trans
    (le_iSup (fun r : Ioi (0:ℝ) => bulkMass τ r c U + surfaceMass τ r c U) ⟨R,hR⟩)

private theorem surfaceDensity_meas {c : ι × Space → ℝ} {U : Variables ι}
    (hc : Measurable c) (hu : Measurable U.potential) : Measurable (surfaceDensity c U) :=
  (hc.inv.mul (hu.pow_const 2)).ennreal_ofReal

/-- Express the surface cost as the time integral of the original radius-R surface term. -/
theorem surfaceMass_time (τ : Measure ι) [SFinite τ] {R : ℝ} (hR : 0 < R)
    {c : ι × Space → ℝ} {U : Variables ι} (hc : Measurable c) (hu : Measurable U.potential) :
    surfaceMass τ R c U =
      ∫⁻ t, (2*(ENNReal.ofReal (R^2)))⁻¹ * ∫⁻ x, surfaceDensity c U (t,x) ∂surfaceMeasure R ∂τ := by
  let : IsFiniteMeasure (surfaceMeasure R) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hm := surfaceDensity_meas hc hu
  have hswap : (∫⁻ t, ∫⁻ x, surfaceDensity c U (t,x) ∂surfaceMeasure R ∂τ) =
      ∫⁻ x, ∫⁻ t, surfaceDensity c U (t,x) ∂τ ∂surfaceMeasure R :=
    lintegral_lintegral_swap (f := fun t x => surfaceDensity c U (t,x)) hm.aemeasurable
  have hfin : (2*ENNReal.ofReal (R^2))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  rw [surfaceMass,← hswap,lintegral_const_mul' _ _ hfin,ENNReal.mul_inv (by simp) (by simp)]
  ac_rfl

private theorem spacetime_shell_average (τ : Measure ι) [SFinite τ] (j : ℤ)
    {F : ι × Space → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in cylinder j, (ENNReal.ofReal (‖z.2‖^2))⁻¹*F z ∂τ.prod volume) =
      ∫⁻ r in Ico (radius j) (2*radius j), (ENNReal.ofReal (r^2))⁻¹ *
        ∫⁻ x, ∫⁻ t, F (t,x) ∂τ ∂surfaceMeasure r := by
  let w (x : Space) := (ENNReal.ofReal (‖x‖^2))⁻¹
  have hw : Measurable w := (continuous_norm.measurable.pow_const 2).ennreal_ofReal.inv
  have hm : Measurable (fun z : ι × Space => w z.2*F z) := (hw.comp measurable_snd).mul hF
  have hj : cylinder (ι := ι) j = univ ×ˢ shell j := by ext x; simp [cylinder]
  have hs : shell j = (fun x : Space => ‖x‖) ⁻¹' Ico (radius j) (2*radius j) := by rw [shell,radius_succ]
  change (∫⁻ z in cylinder j, w z.2 * F z ∂τ.prod volume) = _
  rw [hj,setLIntegral_prod _ hm.aemeasurable.restrict,Measure.restrict_univ]
  rw [lintegral_lintegral_swap (f := fun t x => w x*F (t,x)) hm.aemeasurable]
  have he (x : Space) : (∫⁻ t, w x*F (t,x) ∂τ) = w x*∫⁻ t,F (t,x) ∂τ :=
    lintegral_const_mul'' _ (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
  simp_rw [he]
  rw [hs]
  exact shell_surface_average (radius_pos j) hF.lintegral_prod_left'

private theorem kinetic_shell (τ : Measure ι) (j : ℤ) (c : ι × Space → ℝ) (U : Variables ι)
    {cMin cMax : ℝ} (h₀ : 0 < cMin) (hMax : 0 < cMax) (hc : ∀ z, cMin ≤ c z ∧ c z ≤ cMax) :
    (ENNReal.ofReal (radius j))⁻¹ * (∫⁻ z in cylinder j, ENNReal.ofReal ((U.p z)^2+‖U.q z‖^2) ∂τ.prod volume) ≤
      ENNReal.ofReal (4/min (cMin^3) cMax⁻¹)*positiveMass τ c U := by
  let S := radius j
  let m := min (cMin^3) cMax⁻¹
  have hS : 0 < S := radius_pos j
  have hm : 0 < m := lt_min (pow_pos h₀ 3) (inv_pos.mpr hMax)
  have hC : 0 ≤ 4/m := by positivity
  let B (z : ι × Space) := radialBulk (2*S) (c z)⁻¹ ((c z)^3) (U.p z) z.2 (U.q z)
  have hpoint (z : ι × Space) (hz : z ∈ cylinder j) :
      S⁻¹*((U.p z)^2+‖U.q z‖^2) ≤ (4/m)*B z := by
    have hz' : ‖z.2‖ < 2*S := by
      have HH : ‖z.2‖ < radius (j+1) := hz.2
      simpa only [radius_succ,S] using HH
    have lo := (min_le_left (cMin^3) cMax⁻¹).trans (pow_le_pow_left₀ h₀.le (hc z).1 3)
    have hi := (min_le_right (cMin^3) cMax⁻¹).trans ((inv_le_inv₀ hMax (h₀.trans_le (hc z).1)).mpr (hc z).2)
    have hcore : m*((U.p z)^2+‖U.q z‖^2) ≤ (c z)^3*(U.p z)^2+(c z)⁻¹*‖U.q z‖^2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right lo (sq_nonneg _)) (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
    dsimp only [B]
    rw [radialBulk_eq (by positivity : 0 < 2*S), if_neg (not_lt.mpr hz'.le)]
    calc
      _ = (4/m)*(m*((U.p z)^2+‖U.q z‖^2)/(2*(2*S))) := by field_simp [hm.ne',hS.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcore (by positivity)) hC
  have hs : MeasurableSet (cylinder (ι := ι) j) := measurable_snd (shell_measurable j)
  change (ENNReal.ofReal S)⁻¹*_ ≤ ENNReal.ofReal (4/m)*_
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hS).ne')]
  calc
    _ ≤ ∫⁻ z in cylinder j, ENNReal.ofReal (4/m)*ENNReal.ofReal (B z) ∂τ.prod volume := by
      apply setLIntegral_mono' hs
      intro z hz
      simpa only [ENNReal.ofReal_mul (inv_nonneg.mpr hS.le),ENNReal.ofReal_inv_of_pos hS,
        ENNReal.ofReal_mul hC] using ENNReal.ofReal_le_ofReal (hpoint z hz)
    _ ≤ ∫⁻ z, ENNReal.ofReal (4/m)*ENNReal.ofReal (B z) ∂τ.prod volume :=
      lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (bulk_le_positive τ c U (by positivity : 0 < 2*S)) _

private theorem radial_shell (τ : Measure ι) [SFinite τ] (j : ℤ) (c : ι × Space → ℝ) (U : Variables ι)
    {cMax : ℝ} (hMax : 0 < cMax) (hc : ∀ z, 0 < c z ∧ c z ≤ cMax)
    (mc : Measurable c) (mu : Measurable U.potential) :
    (ENNReal.ofReal (radius j))⁻¹ * (∫⁻ z in cylinder j, ‖U.radial z‖ₑ^2 ∂τ.prod volume) ≤
      (2*ENNReal.ofReal cMax)*positiveMass τ c U := by
  let S := radius j
  let s := ENNReal.ofReal S
  have hS : 0 < S := radius_pos j
  have hs₀ : s ≠ 0 := (ENNReal.ofReal_pos.mpr hS).ne'
  have hJ : MeasurableSet (cylinder (ι := ι) j) := measurable_snd (shell_measurable j)
  have hrad (z : ι × Space) (hz : z ∈ cylinder j) :
      ‖U.radial z‖ₑ^2 ≤ ENNReal.ofReal cMax*((ENNReal.ofReal (‖z.2‖^2))⁻¹*surfaceDensity c U z) := by
    have hx : 0 < ‖z.2‖ := hS.trans_le hz.1
    let p := U.potential z
    have hc' : p^2 ≤ cMax*((c z)⁻¹*p^2) := by
      calc
        _ = c z*((c z)⁻¹*p^2) := by rw [← mul_assoc,mul_inv_cancel₀ (hc z).1.ne',one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hc z).2 (mul_nonneg (inv_nonneg.mpr (hc z).1.le) (sq_nonneg _))
    have h : (p/‖z.2‖)^2 ≤ cMax*((‖z.2‖^2)⁻¹*((c z)⁻¹*p^2)) := by
      rw [div_pow,div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (‖z.2‖^2)⁻¹)).trans_eq (by ring)
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _) 2,Real.norm_eq_abs,sq_abs]
    simpa only [Variables.radial,p,surfaceDensity,ENNReal.ofReal_mul hMax.le,
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg ‖z.2‖)),ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hx)] using
      ENNReal.ofReal_le_ofReal h
  let M := positiveMass τ c U
  let f (r : ℝ) := (ENNReal.ofReal (r^2))⁻¹ * ∫⁻ x,∫⁻ t,surfaceDensity c U (t,x) ∂τ ∂surfaceMeasure r
  have hf (r : ℝ) (hr : r ∈ Ico S (2*S)) : f r ≤ 2*M := by
    have h := mul_le_mul_right (surface_le_positive τ c U (hS.trans_le hr.1)) 2
    change 2*(2⁻¹*f r) ≤ 2*M at h
    simpa only [ENNReal.mul_inv_cancel_left (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ∞)] using h
  have hvol : volume (Ico S (2*S)) = s := by rw [Real.volume_Ico,show 2*S-S=S by ring]
  have havg : (∫⁻ r in Ico S (2*S),f r) ≤ (2*M)*s := by
    apply (setLIntegral_mono' measurableSet_Ico hf).trans_eq
    rw [setLIntegral_const,hvol]
  change s⁻¹ * _ ≤ _
  calc
    _ ≤ s⁻¹ * (∫⁻ z in cylinder j, ENNReal.ofReal cMax * ((ENNReal.ofReal (‖z.2‖^2))⁻¹*surfaceDensity c U z) ∂τ.prod volume) :=
      mul_le_mul_right (setLIntegral_mono' hJ hrad) _
    _ = s⁻¹*(ENNReal.ofReal cMax * ∫⁻ r in Ico S (2*S),f r) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,spacetime_shell_average τ j (surfaceDensity_meas mc mu)]
    _ ≤ s⁻¹*(ENNReal.ofReal cMax*((2*M)*s)) := mul_le_mul_right (mul_le_mul_right havg _) _
    _ = _ := by
      calc
        _ = ((2*ENNReal.ofReal cMax)*M)*(s⁻¹*s) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hs₀ ENNReal.ofReal_ne_top,mul_one]

/-- Coercivity of the positive spacetime terms uniformly in the radius.
All three components, including ψ/r, are controlled by their actual integrals. -/
theorem localEnergy_sq_le_morawetz (τ : Measure ι) [SFinite τ] {cMin cMax : ℝ}
    (h₀ : 0 < cMin) (hMax : 0 < cMax) (c : ι × Space → ℝ) (U : Variables ι)
    (hc : ∀ z, cMin ≤ c z ∧ c z ≤ cMax) (mc : Measurable c)
    (mp : Measurable U.p) (mq : Measurable U.q) (mu : Measurable U.potential) :
    (localEnergy τ U.size)^2 ≤
      (ENNReal.ofReal (4/min (cMin^3) cMax⁻¹)+2*ENNReal.ofReal cMax)*positiveMass τ c U := by
  let B := (ENNReal.ofReal (4/min (cMin^3) cMax⁻¹)+2*ENNReal.ofReal cMax)*positiveMass τ c U
  have split (z : ι × Space) : ‖U.size z‖ₑ^2 =
      ENNReal.ofReal ((U.p z)^2+‖U.q z‖^2) + ‖U.radial z‖ₑ^2 := by
    rw [Real.enorm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (show 0 ≤ U.size z from Real.sqrt_nonneg _) 2]
    change ENNReal.ofReal ((Real.sqrt ((U.p z)^2+‖U.q z‖^2+(U.radial z)^2))^2) = _
    rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _) 2,Real.norm_eq_abs,sq_abs]
  have hj (j : ℤ) : ((weight j)⁻¹*shellL2 τ U.size j)^2 ≤ B := by
    have hK := kinetic_shell τ j c U h₀ hMax hc
    have hU := radial_shell τ j c U hMax (fun z => ⟨h₀.trans_le (hc z).1,(hc z).2⟩) mc mu
    rw [mul_pow,← ENNReal.inv_pow,weight_square,shellL2,l2_square_integral]
    simp_rw [split]
    rw [lintegral_add_left (f := fun z => ENNReal.ofReal ((U.p z)^2+‖U.q z‖^2))
      (((mp.pow_const 2).add (mq.norm.pow_const 2)).ennreal_ofReal),mul_add]
    exact (add_le_add hK hU).trans_eq (add_mul _ _ _).symm
  have h : localEnergy τ U.size ≤ B^((2:ℝ)⁻¹) := by
    apply iSup_le
    intro j
    exact (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2:ℝ))).mpr (by simpa only [ENNReal.rpow_two] using hj j)
  exact (by simpa only [ENNReal.rpow_two] using (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2:ℝ))).mp h)

end ChaplyginBlowup.Acoustic
