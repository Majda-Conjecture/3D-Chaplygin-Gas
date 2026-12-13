import ChaplyginBlowup.LocalHarmonic
import ChaplyginBlowup.ProjectionLaplacian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/- Dilation and component-energy identities adapt the files MeanL2Scaling,
MeanHarmonicScaling, MeanScalarSobolev and MeanHarmonicComponents of OpenAI,
NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd,
under Apache-2.0. See ThirdParty/OpenAI-LICENSE.txt. -/
noncomputable section
open MeasureTheory InnerProductSpace Laplacian Metric Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace ChaplyginBlowup.LocalHarmonic
open Helmholtz

theorem weaklyHarmonic_iff {U : Set Space} {f : Space → ℝ} :
    WeaklyHarmonicOn U f ↔ ∀ φ : Space → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      tsupport φ ⊆ U → (∫ x, f x * Δ φ x) = 0 :=
  ⟨fun h φ hc hs => h ⟨φ,hs,hc,fun _ _ => trivial⟩,
   fun h φ => h φ φ.hasCompactSupport φ.contDiff⟩

theorem lpNorm_sq_eq_integral_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (f : Space → V)
    (hf : MemLp f 2 volume) : (lpNorm f 2 volume) ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hn : ‖hf.toLp f‖ = lpNorm f 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]
  rw [← hn, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem lpNorm_sq_eq_integral_sq (f : Space → ℝ) (hf : MemLp f 2 volume) :
    (lpNorm f 2 volume) ^ 2 = ∫ x, f x ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using lpNorm_sq_eq_integral_norm_sq f hf


theorem laplacian_comp_const_smul (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x : Space) : Δ (fun y => f (a • y)) x = a^2 * Δ f (a • x) := by
  have hfinite (n : ℕ) : ContDiff ℝ n f := hf.of_le (mod_cast le_top)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  rw [iteratedFDeriv_comp_const_smul a (hfinite 2)]
  simp only [smul_apply, smul_eq_mul, Finset.mul_sum]


theorem memLp_dilation {V : Type*} [NormedAddCommGroup V]
    (f : Space → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : a ≠ 0) :
    MemLp (fun x => f (a • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => f (a • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume ha)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).comp_smul ha

theorem lpNorm_dilation_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : Space → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : 0 < a) :
    lpNorm (fun x => f (a • x)) 2 volume ^ 2 = (a^3)⁻¹ * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_eq_integral_norm_sq _ (memLp_dilation f hf a ha.ne'),
    lpNorm_sq_eq_integral_norm_sq f hf]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖f x‖^2) a (hR := ha.le)]
  simp [Space, smul_eq_mul]

/-- The distributional harmonic test identity is preserved by spatial dilation. -/
theorem scalarWeakHarmonicOn_dilation (f : Space → ℝ) (R : ℝ) (hR : 0 < R)
    (hf : WeaklyHarmonicOn (Metric.ball (0 : Space) R) f) :
    WeaklyHarmonicOn (Metric.ball (0 : Space) 1) (fun x => f (R • x)) := by
  rw [weaklyHarmonic_iff] at hf ⊢
  intro φ hc hs ht
  let ψ : Space → ℝ := fun y => φ (R⁻¹ • y)
  have hcψ : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero hR.ne')
  have hsψ : ContDiff ℝ ∞ ψ := hs.comp (contDiff_id.const_smul R⁻¹)
  have htψ : tsupport ψ ⊆ Metric.ball (0 : Space) R := by
    intro x hx
    have hx' : R⁻¹ • x ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_const_smul R⁻¹) hx
    have hn : ‖R⁻¹ • x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using ht hx'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hn
    simp only [Metric.mem_ball, dist_zero_right]
    calc
      ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp
      _ < R * 1 := mul_lt_mul_of_pos_left hn hR
      _ = R := mul_one _
  have H := hf ψ hcψ hsψ htψ
  have hΔ (x : Space) : Δ ψ x = R⁻¹ ^ 2 * Δ φ (R⁻¹ • x) :=
    laplacian_comp_const_smul φ hs R⁻¹ x
  simp_rw [hΔ] at H
  have H' : (R⁻¹)^2 * (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 := by
    rw [← integral_const_mul]
    convert H using 1
    congr 1
    funext x
    ring
  have hz : (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 :=
    (mul_eq_zero.mp H').resolve_left (pow_ne_zero 2 (inv_ne_zero hR.ne'))
  have hi := Measure.integral_comp_smul volume
    (fun x => f x * Δ φ (R⁻¹ • x)) R
  have heval (x : Space) : R⁻¹ • (R • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  simp_rw [heval] at hi
  rw [hz, smul_zero] at hi
  exact hi


theorem scalar_component_memLp (u : Space → Space) (hu : MemLp u 2 volume)
    (i : Fin 3) : MemLp (fun x => u x i) 2 volume :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp_memLp' hu


theorem sum_component_energy (u : Space → Space) (hu : MemLp u 2 volume) :
    (∑ i : Fin 3, lpNorm (fun x => u x i) 2 volume ^ 2) = lpNorm u 2 volume ^ 2 := by
  simp_rw [lpNorm_sq_eq_integral_sq _ (scalar_component_memLp u hu _)]
  rw [lpNorm_sq_eq_integral_norm_sq u hu,
    ← integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq
      (scalar_component_memLp u hu i).aestronglyMeasurable).1 (scalar_component_memLp u hu i))]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (EuclideanSpace.real_norm_sq_eq (u x)).symm

/-- Uniform component bounds combine without a dimension-dependent loss in the energy. -/
theorem ae_vector_bound_of_component_bounds (u : Space → Space) (hu : MemLp u 2 volume)
    (U : Set Space) (C : ℝ)
    (hc : ∀ i : Fin 3, ∀ᵐ x ∂volume,
      x ∈ U → u x i ^ 2 ≤ C * lpNorm (fun y => u y i) 2 volume ^ 2) :
    ∀ᵐ x ∂volume, x ∈ U → ‖u x‖ ^ 2 ≤ C * lpNorm u 2 volume ^ 2 := by
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin 3,
      x ∈ U → u x i ^ 2 ≤ C * lpNorm (fun y => u y i) 2 volume ^ 2 :=
    ae_all_iff.2 hc
  filter_upwards [hall] with x hx
  intro hxU
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_component_energy u hu, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hx i hxU)



theorem scaled_component_bound (f : Space → ℝ) (hf : MemLp f 2 volume)
    {R : ℝ} (hR : 0 < R) (hh : WeaklyHarmonicOn (ball 0 R) f) :
    ∀ᵐ x ∂volume, x ∈ closedBall (0 : Space) (R/16) →
      f x ^ 2 ≤ interiorConstant^2 / R^3 * lpNorm f 2 volume ^ 2 := by
  have h := unit_ae_bound (fun x => f (R • x)) (memLp_dilation f hf R hR.ne')
    (scalarWeakHarmonicOn_dilation f R hR hh)
  have ha := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hR.ne')).ae h
  filter_upwards [ha] with x hx
  intro hxball
  have hxsmall : ‖R⁻¹ • x‖ ≤ 1/16 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hnorm : ‖x‖ ≤ R/16 := by simpa using hxball
    calc
      _ ≤ R⁻¹ * (R/16) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hR.le)
      _ = _ := by field_simp
  have H := hx hxsmall
  have heval : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [heval] at H
  have hs := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs, mul_pow, lpNorm_dilation_sq f hf R hR] at hs
  rw [div_eq_mul_inv]
  exact hs.trans_eq ((mul_comm ((R^3)⁻¹ * lpNorm f 2 volume ^ 2) (interiorConstant^2)).trans
    (mul_assoc (interiorConstant^2) ((R^3)⁻¹) (lpNorm f 2 volume ^ 2)).symm)

/-- A single outer annulus supplies no forcing inside its inner radius. -/
theorem projection_inner_pointwise (s : ℤ) (H : Fields volume) :
    let G := projection volume (Dyadic.restrictInput s H)
    ∀ᵐ x ∂volume, x ∈ closedBall (0 : Space) (Dyadic.radius s / 16) →
      ‖G x‖^2 ≤ (interiorConstant^2 / (Dyadic.radius s)^3) * lpNorm G 2 volume ^ 2 := by
  let G := projection volume (Dyadic.restrictInput s H)
  apply ae_vector_bound_of_component_bounds (G : Space → Space) (Lp.memLp G)
  intro i
  apply scaled_component_bound _ (scalar_component_memLp G (Lp.memLp G) i) (Dyadic.radius_pos s)
  intro φ hs
  have hd : Disjoint (tsupport (φ : Space → ℝ)) (Dyadic.shell s) := by
    apply Set.disjoint_left.mpr
    intro x hφ hshell
    have hlt : ‖x‖ < Dyadic.radius s := by simpa using hs hφ
    exact (not_lt_of_ge hshell.1) hlt
  simpa only [G, Newtonian.inner_axis] using restricted_projection_harmonic s H φ hd i

end ChaplyginBlowup.LocalHarmonic
