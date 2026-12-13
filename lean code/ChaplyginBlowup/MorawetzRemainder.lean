import ChaplyginBlowup.MorawetzBulk
import ChaplyginBlowup.AcousticOdd
import ChaplyginBlowup.EnvelopeMultipliers

/-! The radial envelope gives a uniform bound on the error terms due to the variable coefficients. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal
namespace ChaplyginBlowup.Acoustic

private theorem coefficient_bounds {c : Space → ℝ} {x : Space} {cMin cMax B : ℝ}
    (hc : DifferentiableAt ℝ c x) (h₀ : 0 < cMin) (h₁ : cMin ≤ c x) (h₂ : c x ≤ cMax)
    (hB : ‖fderiv ℝ c x‖ ≤ B) :
    ‖fderiv ℝ (fun y => (c y)⁻¹) x‖ ≤ (cMin^2)⁻¹*B ∧
    ‖fderiv ℝ (fun y => (c y)^3) x‖ ≤ 3*cMax^2*B := by
  have hp := h₀.trans_le h₁
  have ha : fderiv ℝ (fun y => (c y)⁻¹) x = -((c x)^2)⁻¹ • fderiv ℝ c x :=
    ((hasDerivAt_inv hp.ne').comp_hasFDerivAt x hc.hasFDerivAt).fderiv
  constructor
  · rw [ha,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul ((inv_le_inv₀ (sq_pos_of_pos hp) (sq_pos_of_pos h₀)).mpr
      (pow_le_pow_left₀ h₀.le h₁ 2)) hB (norm_nonneg _) (by positivity)
  · rw [fderiv_fun_pow 3 hc,norm_smul]
    norm_num [nsmul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (c x))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ 2) (by norm_num))
      hB (norm_nonneg _) (by positivity)

/-- A local bound uniform in R. The constant is expressed only in the two sound speed
bounds and κ; odd velocity gives κ = π/2. -/
theorem morawetzRemainder_bound {R cMin cMax B κ : ℝ} (hR : 0 < R) {x : Space}
    (hx₀ : x ≠ 0) (hx : ‖x‖ ≠ R) {c p ψ : Space → ℝ} {v : Space → Space}
    (hc : DifferentiableAt ℝ c x) (h₀ : 0 < cMin) (h₁ : cMin ≤ c x) (h₂ : c x ≤ cMax)
    (hDc : ‖fderiv ℝ c x‖ ≤ B) (hDv : ‖fderiv ℝ v x‖ ≤ B) (hκ : 0 ≤ κ)
    (hv : ‖v x‖ ≤ κ*‖x‖*B) :
    |morawetzRemainder R c p ψ v x| ≤ (3*cMax^2+2*(cMin^2)⁻¹+3*κ+1)*B*
      ((p x)^2+‖gradient ψ x‖^2+(ψ x/‖x‖)^2) := by
  let X := radialMultiplier R x
  let g := weightGradient R x
  let q := gradient ψ x
  let P := |p x|
  let U := |ψ x / ‖x‖|
  let Y := (p x)^2+‖q‖^2+U^2
  let a := fun y => (c y)⁻¹
  let b := fun y => (c y)^3
  have hr := norm_pos_iff.mpr hx₀
  have hB := (norm_nonneg _).trans hDc
  have hU : 0 ≤ U := abs_nonneg _
  have hP : 0 ≤ P := abs_nonneg _
  have hA : 0 ≤ (cMin^2)⁻¹ := by positivity
  have hM : 0 ≤ 3*cMax^2 := by positivity
  have hYp : P^2 ≤ Y := by dsimp [P,Y]; rw [sq_abs]; nlinarith [sq_nonneg ‖q‖,sq_nonneg U]
  have hp2 : P^2 = (p x)^2 := sq_abs _
  have hYq : ‖q‖^2 ≤ Y := by dsimp only [Y]; nlinarith [sq_nonneg (p x),sq_nonneg U]
  have hYu : U^2 ≤ Y := by dsimp only [Y]; nlinarith [sq_nonneg (p x),sq_nonneg ‖q‖]
  have hYpq : P*‖q‖ ≤ Y := by nlinarith [sq_nonneg (P-‖q‖)]
  have hYpu : P*U ≤ Y := by nlinarith [sq_nonneg (P-U)]
  have hψ : |ψ x| = ‖x‖*U := by
    dsimp only [U]
    rw [abs_div,abs_of_nonneg (norm_nonneg x)]
    field_simp [hr.ne']
  obtain ⟨ha,hb⟩ := coefficient_bounds hc h₀ h₁ h₂ hDc
  have hX : ‖X‖ ≤ 1 := radialMultiplier_norm hR x
  have hRgrad : ‖x‖^2*‖g‖ ≤ 1 := radialWeight_scaled_bound hR x
  have hdx : ‖fderiv ℝ (radialMultiplier R) x (v x)‖ ≤ 2*κ*B := by
    apply (le_of_mul_le_mul_left _ hr)
    calc
      _ ≤ 2*‖v x‖ := radialMultiplier_scaled_derivative hR hx _
      _ ≤ 2*(κ*‖x‖*B) := by gcongr
      _ = _ := by ring
  have hdv : ‖fderiv ℝ v x X‖ ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ v x‖*‖X‖ := (fderiv ℝ v x).le_opNorm X
      _ ≤ B*1 := mul_le_mul hDv hX (norm_nonneg _) hB
      _ = _ := mul_one B
  have happly (L : Space →L[ℝ] ℝ) : |L X| ≤ ‖L‖ :=
    (L.le_opNorm X).trans (by simpa using mul_le_mul_of_nonneg_left hX (norm_nonneg L))
  have hpa : |fderiv ℝ b x X*(p x)^2| ≤ 3*cMax^2*B*Y := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (p x))]
    exact mul_le_mul ((happly _).trans hb) (hp2 ▸ hYp) (sq_nonneg _) (mul_nonneg hM hB)
  have hqa : |fderiv ℝ a x X*‖q‖^2| ≤ (cMin^2)⁻¹*B*Y := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖q‖)]
    exact mul_le_mul ((happly _).trans ha) hYq (sq_nonneg _) (mul_nonneg hA hB)
  have hnGrad : ‖gradient a x‖ = ‖fderiv ℝ a x‖ :=
    (InnerProductSpace.toDual ℝ Space).symm.norm_map _
  have hscalar : |⟪g,gradient a x⟫*(ψ x)^2| ≤ (cMin^2)⁻¹*B*Y := by
    calc
      _ = |⟪g,gradient a x⟫| * |ψ x|^2 := by rw [abs_mul,abs_pow]
      _ ≤ (‖g‖*((cMin^2)⁻¹*B))*(‖x‖*U)^2 := by
        rw [hψ]
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hnGrad.trans_le ha) (norm_nonneg _))
      _ = ((cMin^2)⁻¹*B) * ((‖x‖^2*‖g‖)*U^2) := by ring
      _ ≤ ((cMin^2)⁻¹*B)*(1*U^2) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hYu (mul_nonneg hA hB)
  have hshear : P*|⟪fderiv ℝ (radialMultiplier R) x (v x)-fderiv ℝ v x X,q⟫| ≤
      (2*κ+1)*B*Y := by
    calc
      _ ≤ P*(((2*κ*B)+B)*‖q‖) := by
        apply mul_le_mul_of_nonneg_left _ hP
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add hdx hdv)) (norm_nonneg _))
      _ = ((2*κ+1)*B)*(P*‖q‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYpq (by positivity)
  have hadv : P*|⟪g,v x⟫*ψ x| ≤ κ*B*Y := by
    calc
      _ = P*(|⟪g,v x⟫| * |ψ x|) := by rw [abs_mul]
      _ ≤ P*((‖g‖*(κ*‖x‖*B))*(‖x‖*U)) := by
        rw [hψ]
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      _ = (κ*B)*((‖x‖^2*‖g‖)*(P*U)) := by ring
      _ ≤ (κ*B)*(1*(P*U)) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hYpu (mul_nonneg hκ hB)
  have hY : 0 ≤ Y := (sq_nonneg U).trans hYu
  have hpU : (ψ x/‖x‖)^2 = U^2 := (sq_abs _).symm
  rw [hpU]
  change |(1/2:ℝ)*(fderiv ℝ b x X * (p x)^2+fderiv ℝ a x X * ‖q‖^2+
      ⟪g,gradient a x⟫*(ψ x)^2) + p x*(⟪fderiv ℝ (radialMultiplier R) x (v x) -
        fderiv ℝ v x X,q⟫ + ⟪g,v x⟫*ψ x)| ≤ _*B*Y
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  change _ + P*_ ≤ _
  have ht := (abs_add_le (fderiv ℝ b x X * (p x)^2+fderiv ℝ a x X * ‖q‖^2)
    (⟪g,gradient a x⟫*(ψ x)^2)).trans (add_le_add (abs_add_le _ _) (le_refl _))
  have hvsum := mul_le_mul_of_nonneg_left (abs_add_le ⟪fderiv ℝ (radialMultiplier R) x (v x) -
    fderiv ℝ v x X,q⟫ (⟪g,v x⟫*ψ x)) hP
  rw [mul_add] at hvsum
  nlinarith only [ht,hpa,hqa,hscalar,hshear,hadv,hvsum,
    mul_nonneg (mul_nonneg hM hB) hY,mul_nonneg (mul_nonneg hA hB) hY]

theorem ae_morawetzRemainder_bound {R cMin cMax : ℝ} (hR : 0 < R) (h₀ : 0 < cMin)
    {c p ψ : Space → ℝ} {B : ℝ → ℝ} {v : Space → Space} (hc : Differentiable ℝ c)
    (hv : Differentiable ℝ v) (hodd : ∀ x, v (-x) = -v x)
    (h₁ : ∀ x, cMin ≤ c x) (h₂ : ∀ x, c x ≤ cMax)
    (hDc : ∀ x, ‖fderiv ℝ c x‖ ≤ B ‖x‖) (hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ B ‖x‖) :
    ∀ᵐ x : Space ∂volume, |morawetzRemainder R c p ψ v x| ≤
      (3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1)*B ‖x‖*
      ((p x)^2+‖gradient ψ x‖^2+(ψ x/‖x‖)^2) := by
  filter_upwards [ae_off_sphere R,volume.ae_ne (0 : Space)] with x hx hx₀
  exact morawetzRemainder_bound hR hx₀ hx (hc x) h₀ (h₁ x) (h₂ x) (hDc x) (hDv x)
    (by positivity : 0 ≤ Real.pi/2) (odd_semicircle_bound hodd hv hDv x)

/-- Joint energy density used in the three-component LE norm, including the Hardy term. -/
def localEnergySize (p ψ : ℝ) (q x : Space) : ℝ :=
  Real.sqrt (p^2+‖q‖^2+(ψ/‖x‖)^2)

/-- Spacetime form of the coefficient error, with a radius-independent constant
and exactly one factor of the radial L¹ envelope. -/
theorem spacetime_remainder_bound {ι : Type*} [MeasurableSpace ι] (τ : Measure ι) {R cMin cMax : ℝ}
    (hR : 0 < R) (h₀ : 0 < cMin) {c p ψ : ι → Space → ℝ} {v : ι → Space → Space} {B : ℝ → ℝ}
    (hc : ∀ t, Differentiable ℝ (c t)) (hv : ∀ t, Differentiable ℝ (v t))
    (hodd : ∀ t x, v t (-x) = -v t x)
    (h₁ : ∀ t x, cMin ≤ c t x) (h₂ : ∀ t x, c t x ≤ cMax)
    (hDc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖) (hDv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Set.Ioi 0)) (hn : ∀ r ∈ Set.Ioi 0, 0 ≤ B r) :
    let U (z : ι × Space) := localEnergySize (p z.1 z.2) (ψ z.1 z.2) (gradient (ψ z.1) z.2) z.2
    (∫⁻ z : ι × Space, ‖morawetzRemainder R (c z.1) (p z.1) (ψ z.1) (v z.1) z.2‖ₑ ∂τ.prod volume) ≤
      ENNReal.ofReal (3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1) *
      (2*eLpNorm B 1 (volume.restrict (Set.Ioi 0))*(Dyadic.localEnergy τ U)^2) := by
  let U (z : ι × Space) := localEnergySize (p z.1 z.2) (ψ z.1 z.2) (gradient (ψ z.1) z.2) z.2
  let C := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∫⁻ z : ι × Space, ENNReal.ofReal C * (ENNReal.ofReal (B ‖z.2‖) * ‖U z‖ₑ^2) ∂τ.prod volume := by
      apply lintegral_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_off_sphere R),
        Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with z hsurf hx
      have h := morawetzRemainder_bound (p := p z.1) (ψ := ψ z.1) hR hx hsurf (hc z.1 z.2) h₀
        (h₁ z.1 z.2) (h₂ z.1 z.2) (hDc z.1 z.2) (hDv z.1 z.2) (by positivity : 0 ≤ Real.pi/2)
        (odd_semicircle_bound (hodd z.1) (hv z.1) (hDv z.1) z.2)
      have hsq : ‖U z‖ₑ^2 = ENNReal.ofReal ((p z.1 z.2)^2+‖gradient (ψ z.1) z.2‖^2+
          (ψ z.1 z.2/‖z.2‖)^2) := by
        dsimp only [U,localEnergySize]
        rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _),← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
          Real.sq_sqrt (by positivity)]
      have he : ENNReal.ofReal |morawetzRemainder R (c z.1) (p z.1) (ψ z.1) (v z.1) z.2| =
          ‖morawetzRemainder R (c z.1) (p z.1) (ψ z.1) (v z.1) z.2‖ₑ := by
        rw [← Real.norm_eq_abs,ofReal_norm]
      rw [← he,hsq,← ENNReal.ofReal_mul (hn _ (norm_pos_iff.mpr hx)),← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (h.trans_eq (mul_assoc _ _ _))
    _ = ENNReal.ofReal C * ∫⁻ z : ι × Space, ENNReal.ofReal (B ‖z.2‖) * ‖U z‖ₑ^2 ∂τ.prod volume :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (Dyadic.quadratic_envelope τ U hm hn) _

end ChaplyginBlowup.Acoustic
