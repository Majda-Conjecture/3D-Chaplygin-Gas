import ChaplyginBlowup.CutoffCommutator
import ChaplyginBlowup.RadialEnvelopePointwise
import ChaplyginBlowup.AcousticSourceWork

/-! The two acoustic sources introduced by spatial localization decay as R⁻¹ in the ordinary source norm. -/
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open Helmholtz

def cutForcingError (R : ℝ) (a : Space → ℝ) (p : ℝ) (u : Space → ℝ) (v : Space → Space) (x : Space) : ℝ :=
  |pressureCutError (outerCutoff R) a p (u x) (v x) (gradient u x) x| +
    ‖gradient (fun y => u y * ⟪v y,gradient (outerCutoff R) y⟫) x‖

theorem cutForcingError_flat {R : ℝ} (hR : 0 < R) (a : Space → ℝ) (p : ℝ)
    {u : Space → ℝ} {v : Space → Space} {x : Space} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hx : ‖x‖ < R ∨ 2*R < ‖x‖) : cutForcingError R a p u v x = 0 := by
  obtain ⟨hgrad,hess⟩ := outerCutoff_flat hR x hx
  apply le_antisymm _ (add_nonneg (abs_nonneg _) (norm_nonneg _))
  exact (add_le_add (pressureCutError_bound _ _ _ _ _ _ _) (potentialCutError_bound _ hu hv (outerCutoff_smooth R))).trans
    (by simp [hgrad,hess])

/-- L bounds |v|, |a| and the first derivatives multiplied by |x|. This form
also applies when the radial derivative envelope is unbounded near the origin. -/
theorem cutForcingError_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {R L : ℝ}, 0 < R → 0 ≤ L → ∀ (a u : Space → ℝ) (v : Space → Space) (p : ℝ) (x : Space),
      DifferentiableAt ℝ u x → DifferentiableAt ℝ v x → |a x| ≤ L → ‖v x‖ ≤ L →
      ‖x‖*‖fderiv ℝ a x‖ ≤ L → ‖x‖*‖fderiv ℝ v x‖ ≤ L →
      cutForcingError R a p u v x ≤ K*L/R*(|p|+‖gradient u x‖+|u x/‖x‖|) := by
  obtain ⟨C,hC,hd⟩ := outerCutoff_derivatives
  refine ⟨10*C,by positivity,?_⟩
  intro R L hR hL a u v p x hu hv ha hV hDa hDv
  by_cases out : ‖x‖ < R ∨ 2*R < ‖x‖
  · rw [cutForcingError_flat hR a p hu hv out]
    positivity
  push Not at out
  have hr : 0 < ‖x‖ := hR.trans_le out.1
  let r := ‖x‖
  let J := ‖gradient (outerCutoff R) x‖
  let H := ‖fderiv ℝ (gradient (outerCutoff R)) x‖
  let A := |a x|
  let V := ‖v x‖
  let D := ‖fderiv ℝ a x‖
  let W := ‖fderiv ℝ v x‖
  let P := |p|
  let Q := ‖gradient u x‖
  let U := |u x/‖x‖|
  let s := C/R
  have hJ : J ≤ s := (hd R hR x).1
  have hH : r*H ≤ 2*s := calc
    _ ≤ (2*R)*(C/R^2) := mul_le_mul out.2 (hd R hR x).2.1 (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [s]; field_simp
  have huval : |u x| = U*r := by dsimp [U,r]; rw [abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
  have rz : 0 ≤ r := norm_nonneg _
  have jz : 0 ≤ J := norm_nonneg _
  have hz : 0 ≤ H := norm_nonneg _
  have az : 0 ≤ A := abs_nonneg _
  have vz : 0 ≤ V := norm_nonneg _
  have dz : 0 ≤ D := norm_nonneg _
  have wz : 0 ≤ W := norm_nonneg _
  have pz : 0 ≤ P := abs_nonneg _
  have qz : 0 ≤ Q := norm_nonneg _
  have uz : 0 ≤ U := abs_nonneg _
  have sz : 0 ≤ s := div_nonneg hC.le hR.le
  have aL : A ≤ L := ha
  have vL : V ≤ L := hV
  have dL : r*D ≤ L := hDa
  have wL : r*W ≤ L := hDv
  calc
    _ ≤ P*(V*J)+2*A*Q*J+|u x| * (D*J+3*A*H)+(Q*(V*J)+|u x| * (V*H+W*J)) :=
      add_le_add (pressureCutError_bound _ _ _ _ _ _ _) (potentialCutError_bound _ hu hv (outerCutoff_smooth R))
    _ = P*(V*J)+2*A*Q*J+U*((r*D)*J+3*A*(r*H))+(Q*(V*J)+U*(V*(r*H)+(r*W)*J)) := by rw [huval]; ring
    _ ≤ P*(L*s)+2*L*Q*s+U*(L*s+3*L*(2*s))+(Q*(L*s)+U*(L*(2*s)+L*s)) := by gcongr
    _ = (L*s)*(P+3*Q+10*U) := by ring
    _ ≤ (L*s)*(10*(P+Q+U)) := mul_le_mul_of_nonneg_left (by linarith only [pz,qz]) (mul_nonneg hL sz)
    _ = _ := by dsimp [P,Q,U,s]; ring

def cutForcingOn (R : ℝ) (c p ψ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  cutForcingError R (fun y => (c (z.1,y))⁻¹) (p z) (fun y => ψ (z.1,y)) (fun y => v (z.1,y)) z.2

/-- Pointwise cost of both physical error sources. The constant is uniform in space, time and cutoff radius. -/
theorem cutForcingOn_spatial_bound {a T cMin cMax b : ℝ} (hmn : 0 < cMin) (hmax : cMin ≤ cMax) (hb : 0 ≤ b)
    {B : ℝ → ℝ} (hmono : AntitoneOn B (Ioi 0)) (hpos : ∀ s ∈ Ioi (0:ℝ), 0 ≤ B s)
    (henv : eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal b)
    {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => c (t,x)))
    (hψ : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => ψ (t,x)))
    (hv : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => v (t,x)))
    (hcoeff : ∀ t ∈ Icc a T, ∀ x : Space, cMin ≤ c (t,x) ∧ ‖v (t,x)‖ ≤ cMax ∧
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ Icc a T, ∀ x : Space,
      ‖cutForcingOn R c p ψ v (t,x)‖ ≤ A/R * (Variables.ofFields p ψ).size (t,x) := by
  let U := Variables.ofFields p ψ
  let L := cMin⁻¹+cMax+b+(cMin^2)⁻¹*b
  have hMax := hmn.trans_le hmax
  have hInv := inv_pos.mpr hmn
  have hInvb : 0 ≤ (cMin^2)⁻¹*b := by positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨K,hK,herr⟩ := cutForcingError_bound
  refine ⟨3*K*L,by positivity,?_⟩
  intro R hR t ht x
  obtain ⟨hlo,hvx,hdc,hdv⟩ := hcoeff t ht x
  obtain ⟨hvd,had⟩ := radial_coefficient_derivatives hmn hb hmono hpos henv (hc t ht x) hlo hdc hdv
  have ha : |(c (t,x))⁻¹| ≤ cMin⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hmn.trans_le hlo))]
    exact (inv_le_inv₀ (hmn.trans_le hlo) hmn).2 hlo
  have H := herr hR hL (fun y => (c (t,y))⁻¹) (fun y => ψ (t,y)) (fun y => v (t,y)) (p (t,x)) x
    (hψ t ht x) (hv t ht x) (by dsimp [L]; linarith) (by dsimp [L]; linarith)
    (by dsimp [L]; linarith) (by dsimp [L]; linarith)
  obtain ⟨hP,hQ,hr⟩ := U.components_le_size (t,x)
  rw [Real.norm_of_nonneg (show 0 ≤ cutForcingOn R c p ψ v (t,x) from add_nonneg (abs_nonneg _) (norm_nonneg _))]
  refine H.trans ?_
  change K*L/R*(|U.p (t,x)| + ‖U.q (t,x)‖ + |U.radial (t,x)|) ≤ _
  calc
    _ ≤ (K*L/R) * (3*U.size (t,x)) := mul_le_mul_of_nonneg_left (by linarith only [hP,hQ,hr]) (by positivity)
    _ = _ := by ring

/-- This signature uses exactly the spatial coefficient bounds from (3.2).
Finiteness of the original time integral of the kinetic energy norm suffices. -/
theorem cutForcingOn_ordinary {a T cMin cMax b : ℝ} (hmn : 0 < cMin) (hmax : cMin ≤ cMax) (hb : 0 ≤ b)
    {B : ℝ → ℝ} (hmono : AntitoneOn B (Ioi 0)) (hpos : ∀ s ∈ Ioi (0:ℝ), 0 ≤ B s)
    (henv : eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal b)
    {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => c (t,x)))
    (hψ : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => ψ (t,x)))
    (hv : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => v (t,x)))
    (hcoeff : ∀ t ∈ Icc a T, ∀ x : Space, cMin ≤ c (t,x) ∧ ‖v (t,x)‖ ≤ cMax ∧
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hU : (Variables.ofFields p ψ).Sobolev (volume.restrict (Icc a T)))
    (hfin : ordinaryNorm (volume.restrict (Icc a T)) (Variables.ofFields p ψ).kinetic ≠ ∞) :
    Tendsto (fun n : ℕ => ordinaryNorm (volume.restrict (Icc a T)) (cutForcingOn ((n:ℝ)+1) c p ψ v)) atTop (𝓝 0) := by
  let τ := volume.restrict (Icc a T)
  let U := Variables.ofFields p ψ
  obtain ⟨A,hA,hbound⟩ := cutForcingOn_spatial_bound (p := p) hmn hmax hb hmono hpos henv hc hψ hv hcoeff
  have hsize : ordinaryNorm τ U.size ≠ ∞ :=
    (hU.ordinary_bound.trans_lt (ENNReal.mul_lt_top (by norm_num) hfin.lt_top)).ne
  have hO (R : ℝ) (hR : 0 < R) : ordinaryNorm τ (cutForcingOn R c p ψ v) ≤ ENNReal.ofReal (A/R) * ordinaryNorm τ U.size := by
    rw [ordinaryNorm,ordinaryNorm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := T))] with t ht
    let M := A/R
    have hM : 0 ≤ M := by dsimp [M]; positivity
    calc
      _ ≤ eLpNorm (M • fun x => U.size (t,x)) 2 volume := by
        apply eLpNorm_mono
        intro x
        rw [show ‖(M • fun y => U.size (t,y)) x‖ = M*U.size (t,x) from
          Real.norm_of_nonneg (mul_nonneg hM (Real.sqrt_nonneg _))]
        exact hbound R hR t ht x
      _ = _ := by rw [eLpNorm_const_smul,Real.enorm_of_nonneg hM]
  have hdec : Tendsto (fun n : ℕ => A/((n:ℝ)+1)) atTop (𝓝 0) := by
    have hK' : Tendsto (fun _ : ℕ => A) atTop (𝓝 (A)) := tendsto_const_nhds
    simpa only [mul_zero,mul_one_div] using hK'.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdec' : Tendsto (fun n : ℕ => ENNReal.ofReal (A/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hdec
  have hend := ((ENNReal.continuous_mul_const hsize).tendsto 0).comp hdec'
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (A/((n:ℝ)+1)) * ordinaryNorm τ U.size) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using hend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ≥0∞)) tendsto_const_nhds hz
    (fun _ => bot_le) (fun n => hO _ (by positivity))

end ChaplyginBlowup.Acoustic
