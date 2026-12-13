import ChaplyginBlowup.ClosedSlabMomentumFarField

/-! On positive radii the manuscript imposes integrability and
monotonicity. A bounded envelope for bounded physical coefficients can
be chosen without spending either radial norm at the origin. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

/-- Clip the envelope at an actual coefficient bound. Its value at the
origin is chosen independently, since both radial integrals use positive radii. -/
theorem exists_bounded_physical_radial_envelope {B : ℝ → ℝ} (hB : Measurable B)
    (hMono : AntitoneOn B (Ioi 0)) (hN : ∀ r ∈ Ioi 0, 0 ≤ B r) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ → ℝ, Measurable A ∧ AntitoneOn A (Ioi 0) ∧ (∀ r, 0 ≤ A r) ∧
      (∀ r, A r ≤ M) ∧
      (∀ (p : ℝ≥0∞), eLpNorm A p (volume.restrict (Ioi 0)) ≤ eLpNorm B p (volume.restrict (Ioi 0))) ∧
      ∀ (r y : ℝ), y ≤ M → (0 < r → y ≤ B r) → y ≤ A r := by
  let A (r : ℝ) := if 0 < r then min (B r) M else M
  have hA {r : ℝ} (hr : r ∈ Ioi 0) : A r = min (B r) M := if_pos hr
  have hA₀ (r : ℝ) : 0 ≤ A r := by
    by_cases hr : 0 < r
    · exact (le_min (hN r hr) hM).trans_eq (hA hr).symm
    · simpa only [A,if_neg hr] using hM
  refine ⟨A,Measurable.ite measurableSet_Ioi (hB.min measurable_const) measurable_const,?_,hA₀,?_,?_,?_⟩
  · intro r hr s hs hrs
    simp only [hA hr,hA hs]
    exact min_le_min_right M (hMono hr hs hrs)
  · intro r
    by_cases hr : 0 < r
    · exact (hA hr).le.trans (min_le_right _ _)
    · exact (if_neg hr : A r = M).le
  · intro p
    apply eLpNorm_mono_ae_real
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (hA₀ r),hA hr]
    exact min_le_left _ _
  · intro r y hy h
    by_cases hr : 0 < r
    · exact (le_min (h hr) hy).trans_eq (hA hr).symm
    · simpa only [A,if_neg hr] using hy

/-- Compensate for the fixed component norm conversion in the feedback
bound before choosing the slab. Only the fixed radial moment bound changes. -/
theorem exists_scaled_bounded_radial_envelope {T ε M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {B : ℝ → ℝ} (hB : Measurable B) (hMono : AntitoneOn B (Ioi 0)) (hN : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hn : let r := volume.restrict (Ioi (0:ℝ))
          eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r ≤ ENNReal.ofReal (ε/3)) :
    let r := volume.restrict (Ioi (0:ℝ))
    ∃ A : ℝ → ℝ, Measurable A ∧ AntitoneOn A (Ioi 0) ∧ (∀ x, 0 ≤ A x) ∧ (∀ x, A x ≤ M) ∧
      (∀ x y, y ≤ M → (0 < x → y ≤ 3*B x) → y ≤ A x) ∧
      eLpNorm A 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm A 4 r ≤ ENNReal.ofReal ε ∧
      T*(eLpNorm A 4 r).toReal^(4/3:ℝ) ≤ (3:ℝ)^(4/3:ℝ)*(T*(eLpNorm B 4 r).toReal^(4/3:ℝ)) := by
  intro r
  let C := (3:ℝ) • B
  have hc (x : ℝ) : C x = 3*B x := rfl
  obtain ⟨A,hAm,hMonoA,hA,hCap,hLp,hLift⟩ := exists_bounded_physical_radial_envelope
    (B := C) (hB.const_smul (3:ℝ)) (fun _ hr _ hs hrs => mul_le_mul_of_nonneg_left (hMono hr hs hrs) (by norm_num))
    (fun x hx => mul_nonneg (by norm_num) (hN x hx)) hM
  have hNorm (p : ℝ≥0∞) : eLpNorm A p r ≤ 3*eLpNorm B p r := by
    have h := hLp p
    simpa only [C,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat] using h
  let t := (ENNReal.ofReal T)^(3/4:ℝ)
  have hSmall : eLpNorm B 1 r+t*eLpNorm B 4 r ≤ ENNReal.ofReal (ε/3) := hn
  have ht : t ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top).ne'
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_of_nonneg_left (bot_le : 0 ≤ eLpNorm B 1 r)).trans hSmall)
  have hF := (ENNReal.lt_top_of_mul_ne_top_right hFin ht).ne
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (3:ℝ≥0∞) ≠ ⊤) hF) (hNorm 4)
  have hR : (eLpNorm A 4 r).toReal ≤ 3*(eLpNorm B 4 r).toReal := by simpa using hReal
  refine ⟨A,hAm,hMonoA,hA,hCap,hLift,?_,?_⟩
  · calc
      _ ≤ 3*eLpNorm B 1 r+t*(3*eLpNorm B 4 r) := add_le_add (hNorm 1) (mul_le_mul_of_nonneg_left (hNorm 4) (bot_le : 0 ≤ t))
      _ = 3*(eLpNorm B 1 r+t*eLpNorm B 4 r) := by rw [mul_add,mul_left_comm t]
      _ ≤ 3*ENNReal.ofReal (ε/3) := mul_le_mul_of_nonneg_left hSmall (by norm_num)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_ofNat (n := 3),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
        congr 1
        ring
  · calc
      _ ≤ T*(3*(eLpNorm B 4 r).toReal)^(4/3:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hR (by norm_num)) hT.le
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) ENNReal.toReal_nonneg]; ring

end ChaplyginBlowup.Acoustic
