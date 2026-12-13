import ChaplyginBlowup.AcousticCountedNorm
import ChaplyginBlowup.AcousticCutoffCosts

/-! For a finite family of equations with a spatial cutoff, combine the forcing components before taking the time and annular norms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A X E F : Type*} [Fintype A] [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem componentNorm_mono {u : A → X → E} {v : A → X → F} {x : X}
    (h : ∀ a, ‖u a x‖ ≤ ‖v a x‖) : componentNorm u x ≤ componentNorm v x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2))

theorem componentNorm_add_le (u v : A → X → E) (x : X) :
    componentNorm (fun a z => u a z + v a z) x ≤ componentNorm u x + componentNorm v x := by
  let U : PiLp 2 (fun _ : A => E) := WithLp.toLp 2 (fun a => u a x)
  let V : PiLp 2 (fun _ : A => E) := WithLp.toLp 2 (fun a => v a x)
  have h := norm_add_le U V
  simp only [PiLp.norm_eq_of_L2] at h
  exact h

theorem componentNorm_const_mul (u : A → X → ℝ) (x : X) (c : ℝ) (hc : 0 ≤ c) :
    componentNorm (fun a z => c * u a z) x = c * componentNorm u x := by
  unfold componentNorm
  simp_rw [norm_mul, Real.norm_of_nonneg hc, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem kinetic_reference_bound (U V : Variables ℝ) (z : SpaceTime) :
    ‖U.kinetic z‖ ≤ 2*V.size z + (|U.p z-V.p z| + ‖U.q z-V.q z‖) := by
  have hp : |U.p z| ≤ |U.p z-V.p z| + |V.p z| :=
    by simpa only [sub_add_cancel] using abs_add_le (U.p z-V.p z) (V.p z)
  have hq : ‖U.q z‖ ≤ ‖U.q z-V.q z‖ + ‖V.q z‖ :=
    by simpa only [sub_add_cancel] using norm_add_le (U.q z-V.q z) (V.q z)
  obtain ⟨hP,hQ,_⟩ := V.components_le_size z
  rw [Real.norm_of_nonneg (show 0 ≤ U.kinetic z from Real.sqrt_nonneg _)]
  linarith only [U.kinetic_le_components z, hp, hq, hP, hQ]

private theorem kinetic_eq_of_zero_difference (U V : Variables ℝ) (z : SpaceTime)
    (h : |U.p z-V.p z| + ‖U.q z-V.q z‖ ≤ 0) : U.kinetic z = V.kinetic z := by
  have he := le_antisymm h (add_nonneg (abs_nonneg _) (norm_nonneg _))
  obtain ⟨hp,hq⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (norm_nonneg _)).1 he
  simp only [Variables.kinetic, sub_eq_zero.mp (abs_eq_zero.mp hp), sub_eq_zero.mp (norm_eq_zero.mp hq)]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 800000 in
/-- The two physical source norms converge for the actual cutoff equations of
a family, using the common radius and the original decomposition of sources. -/
theorem family_actual_cut_source_limits {s T : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {p ψ f g G H : A → SpaceTime → ℝ}
    (hc : ContDiff ℝ ∞ c) (h₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ a, ContDiff ℝ ∞ (p a)) (hψ : ∀ a, ContDiff ℝ ∞ (ψ a))
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (hg : ∀ a, ContDiff ℝ ∞ (g a))
    (hU : ∀ a, (Variables.ofFields (p a) (ψ a)).Sobolev (volume.restrict (Icc s T)))
    (hF : ∀ a, (Variables.ofFields (G a) (f a)).Sobolev (volume.restrict (Icc s T)))
    (hV : ∀ a, (Variables.ofFields (H a) (g a)).Sobolev (volume.restrict (Icc s T)))
    (uFin : ordinaryNorm (volume.restrict (Icc s T))
      (componentNorm fun a => (Variables.ofFields (p a) (ψ a)).kinetic) ≠ ⊤)
    (oFin : ordinaryNorm (volume.restrict (Icc s T))
      (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic) ≠ ⊤)
    (wFin : sourceNorm (volume.restrict (Icc s T))
      (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic) ≠ ⊤)
    (hforcing : ∀ a, ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ Icc s T, ∀ x : Space,
      ‖cutForcingOn R c (p a) (ψ a) v (t,x)‖ ≤ K/R * (Variables.ofFields (p a) (ψ a)).size (t,x)) :
    let τ := volume.restrict (Icc s T)
    let χ := fun n : ℕ => outerCutoff ((n:ℝ)+1)
    Tendsto (fun n => ordinaryNorm τ (componentNorm fun a =>
      (Variables.ofFields (cutPressureSource (χ n) c (p a) (ψ a) (G a) v)
        (cutPotentialSource (χ n) (ψ a) (f a) v)).kinetic))
      atTop (𝓝 (ordinaryNorm τ (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic))) ∧
    Tendsto (fun n => sourceNorm τ (componentNorm fun a =>
      (Variables.ofFields (cutField (χ n) (H a)) (cutField (χ n) (g a))).kinetic))
      atTop (𝓝 (sourceNorm τ (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic))) := by
  intro τ χ
  let U (a : A) := Variables.ofFields (p a) (ψ a)
  let F (a : A) := Variables.ofFields (G a) (f a)
  let V (a : A) := Variables.ofFields (H a) (g a)
  let r (n : ℕ) := (n:ℝ)+1
  let O (n : ℕ) (a : A) := Variables.ofFields
    (cutPressureSource (χ n) c (p a) (ψ a) (G a) v) (cutPotentialSource (χ n) (ψ a) (f a) v)
  let W (n : ℕ) (a : A) := Variables.ofFields (cutField (χ n) (H a)) (cutField (χ n) (g a))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : 1 ≤ r n := by
    dsimp [r]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have sl (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  have tm : ∀ᵐ z : SpaceTime ∂τ.prod volume, z.1 ∈ Icc s T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  choose C hC hcst using hforcing
  let M := ∑ a, C a
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ => hC a
  have hCM (a : A) : C a ≤ M := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ a)
  obtain ⟨K,hK,cut⟩ := Variables.cutError_bound
  have Kpos : 0 ≤ 2+K := by positivity
  let D := (2+K) • componentNorm (fun a => (F a).size) + M • componentNorm (fun a => (U a).size)
  let Q := (2+K) • componentNorm (fun a => (V a).size)
  have mF : AEStronglyMeasurable (componentNorm fun a => (F a).size) (τ.prod volume) :=
    componentNorm_meas fun a => (hF a).size_meas
  have mU : AEStronglyMeasurable (componentNorm fun a => (U a).size) (τ.prod volume) :=
    componentNorm_meas fun a => (hU a).size_meas
  have mD : AEStronglyMeasurable D (τ.prod volume) := (mF.const_smul _).add (mU.const_smul _)
  have fD : ordinaryNorm τ D ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ordinaryNorm_add_le (mF.const_smul (2+K)) (mU.const_smul M))
    rw [Variables.ordinary_mul, Variables.ordinary_mul]
    have h₁ := ((Variables.Sobolev.family_ordinary_bound hF).trans_lt (ENNReal.mul_lt_top (by norm_num) oFin.lt_top)).ne
    have h₂ := ((Variables.Sobolev.family_ordinary_bound hU).trans_lt (ENNReal.mul_lt_top (by norm_num) uFin.lt_top)).ne
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by finiteness) h₁, ENNReal.mul_ne_top (by finiteness) h₂⟩
  have fQ : sourceNorm τ Q ≠ ⊤ := by
    change sourceNorm τ ((2+K) • componentNorm (fun a => (V a).size)) ≠ ⊤
    rw [Variables.dyadic_mul]
    exact ENNReal.mul_ne_top (by finiteness)
      (((Variables.Sobolev.family_weighted_bound hV).trans_lt (ENNReal.mul_lt_top (by norm_num) wFin.lt_top)).ne)
  have hcut (Z : Variables ℝ) (n : ℕ) (z : SpaceTime) : Z.cutError (r n) z ≤ K*Z.size z := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ Z.cutError (r n) z from add_nonneg (abs_nonneg _) (norm_nonneg _))]
      using cut Z _ (hr n) z
  have od (n : ℕ) (a : A) (z : SpaceTime) : |(O n a).p z-(F a).p z| + ‖(O n a).q z-(F a).q z‖ ≤
      (F a).cutError (r n) z + cutForcingOn (r n) c (p a) (ψ a) v z :=
    ordinary_cut_difference hc h₀ (hψ a) hv (r n) z.1 (((hf a).comp (sl z.1)).differentiable (by simp)) z.2
  have wd (n : ℕ) (a : A) (z : SpaceTime) : |(W n a).p z-(V a).p z| + ‖(W n a).q z-(V a).q z‖ =
      (V a).cutError (r n) z := by
    obtain ⟨he,hq,_⟩ := ofFields_cut (r n) (H a) (g a) z.1 z.2 (((hg a).comp (sl z.1)).differentiable (by simp) z.2)
    change |(W n a).p (z.1,z.2)-(V a).p z| + ‖(W n a).q (z.1,z.2)-(V a).q z‖ = _
    rw [show (W n a).p (z.1,z.2) = ((V a).spatialCut (r n)).p z from he,
      show (W n a).q (z.1,z.2) = ((V a).spatialCut (r n)).q z from hq]
    rfl
  constructor
  · apply ordinary_tendsto_dominated (D := D) _ mD fD _ _
    · intro n
      exact componentNorm_meas fun a => (cut_sobolev_sources τ hc h₀ (hp a) (hψ a) hv (hf a) (hg a)
        (hF a).p_meas (hV a).p_meas (hr n)).1.kinetic_meas
    · intro n
      filter_upwards [tm] with z ht
      rw [Real.norm_of_nonneg (componentNorm_nonneg _ _)]
      have bound (a : A) : ‖(O n a).kinetic z‖ ≤ (2+K)*(F a).size z + M*(U a).size z := by
        have he := hcst a (r n) (hr n) z.1 ht z.2
        have non : 0 ≤ cutForcingOn (r n) c (p a) (ψ a) v z := add_nonneg (abs_nonneg _) (norm_nonneg _)
        rw [Real.norm_of_nonneg non] at he
        have hrM := (div_le_self (hC a) (hr₁ n)).trans (hCM a)
        have hs := he.trans (mul_le_mul_of_nonneg_right hrM (Real.sqrt_nonneg _))
        linarith only [kinetic_reference_bound (O n a) (F a) z, od n a z, hcut (F a) n z, hs]
      let u (a : A) (z : SpaceTime) := (2+K)*(F a).size z
      let w (a : A) (z : SpaceTime) := M*(U a).size z
      have maj : componentNorm (fun a => (O n a).kinetic) z ≤ componentNorm (fun a z => u a z+w a z) z :=
        componentNorm_mono (fun a => (bound a).trans (le_abs_self _))
      refine (maj.trans (componentNorm_add_le u w z)).trans ?_
      have dnn : 0 ≤ D z := add_nonneg (mul_nonneg Kpos (componentNorm_nonneg _ _))
        (mul_nonneg hM (componentNorm_nonneg _ _))
      rw [Real.norm_of_nonneg dnn, show D z = (2+K)*componentNorm (fun a => (F a).size) z +
        M*componentNorm (fun a => (U a).size) z from rfl]
      exact add_le_add (componentNorm_const_mul (fun a => (F a).size) z (2+K) Kpos).le
        (componentNorm_const_mul (fun a => (U a).size) z M hM).le
    · apply Eventually.of_forall
      intro z
      obtain ⟨N,hN⟩ := exists_nat_gt ‖z.2‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hin : ‖z.2‖ < r n := by dsimp [r]; linarith [show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn]
      unfold componentNorm
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      have zero : cutForcingOn (r n) c (p a) (ψ a) v z = 0 :=
        cutForcingError_flat (hr n) _ _ (((hψ a).comp (sl z.1)).differentiable (by simp) z.2)
          ((hv.comp (sl z.1)).differentiable (by simp) z.2) (Or.inl hin)
      exact congrArg (fun y : ℝ => ‖y‖^2) (kinetic_eq_of_zero_difference (O n a) (F a) z (by
        simpa only [Variables.cutError_inner (hr n) (F a) z hin, zero, add_zero] using od n a z))
  · apply dyadic_tendsto_inside (D := Q) fQ _ _
    · intro n
      apply Eventually.of_forall
      intro z
      rw [Real.norm_of_nonneg (componentNorm_nonneg _ _),
        Real.norm_of_nonneg (show 0 ≤ Q z from mul_nonneg Kpos (componentNorm_nonneg _ _))]
      change _ ≤ (2+K)*componentNorm (fun a => (V a).size) z
      rw [← componentNorm_const_mul (fun a => (V a).size) z (2+K) Kpos]
      apply componentNorm_mono
      intro a
      apply le_trans _ (le_abs_self _)
      linarith only [kinetic_reference_bound (W n a) (V a) z, wd n a z, hcut (V a) n z]
    · intro n
      apply Eventually.of_forall
      intro z hin
      unfold componentNorm
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (fun y : ℝ => ‖y‖^2) (kinetic_eq_of_zero_difference (W n a) (V a) z (by
        rw [wd, Variables.cutError_inner (hr n) (V a) z hin]))

end ChaplyginBlowup.Acoustic
