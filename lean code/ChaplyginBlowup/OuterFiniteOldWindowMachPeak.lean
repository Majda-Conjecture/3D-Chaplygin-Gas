import ChaplyginBlowup.OuterFiniteOldWindowPeak

/-! A single small-Mach threshold controls all finite prefixes at all old
endpoints. The central shear belongs to the old layer where its peak was
formed. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem eventually_finite_old_window_retains_curl_peaks {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {S : ℝ} (j N : ℕ) (u : Fin (N+1) → Flow) (T : Fin N → ℝ) (_sub : ∀ i, S ≤ T i)
        (q : Fin N → ℕ) (_hThree : ∀ i, 3 ≤ q i)
        (V : (i : Fin N) → List Space → Trace (T i) (HilbertSpatialL2 Space))
        (C : (i : Fin N) → List Space → Trace (T i) (HilbertSpatialL2 ℝ)),
      (∀ i t, HasSpatialWeakDerivativesTo (q i) (fun l => V i l t)) →
      (∀ i (t : Icc (0:ℝ) (T i)), (V i [] t : Space → Space) =ᵐ[volume]
        fun x => (u i.succ).v t x-(u i.castSucc).v t x) →
      (∀ i, ‖spatialSobolevTraceSize (V i) (q i)+spatialSobolevTraceSize (C i) (q i)‖ ≤
        (outerLayerFrequency z (j+i))⁻¹) →
      (∀ i t, t ∈ Icc 0 S → ContDiff ℝ ∞ ((u i).v t)) →
      (∀ t ∈ Icc 0 S, ∀ x, ‖curl ((u (Fin.last N)).v t) x-curl ((u 0).v t) x‖ ≤ μ^2) ∧
      ∀ {A : ℝ} {p w : Space} {B E : Space →L[ℝ] Space}, 0 ≤ S →
        20 ≤ A → 8*‖B‖ ≤ A → ‖E‖ ≤ 1 → ‖p‖ = 1 → ‖w‖ = 1 → ⟪p,w⟫ = 0 →
        fderiv ℝ ((u 0).v S) 0 = μ • (B+A • (innerSL ℝ p).smulRight w+E) →
        μ*A/4 ≤ ‖curl ((u (Fin.last N)).v S) 0‖ := by
  obtain ⟨K,hK,tail⟩ := exists_finite_oldWindow_curl_constant
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hSmall : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)) Iio_subset_Iic_self)
  filter_upwards [hX.eventually (eventually_outerLayerFrequency_initial_budget D (inv_pos.mpr (mul_pos zero_lt_two hK))),
    hZ.eventually (eventually_ge_atTop (2:ℝ)),self_mem_nhdsWithin,hSmall] with μ total hz hμ hμ₁
  intro z S j N u T sub q hThree V C weak rep paid smooth
  have pos : 0 < μ := hμ
  have hpow : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul pos.le,show -1/D*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  rw [hpow] at total
  have hterm := total.1.le_tsum j (fun _ _ => inv_nonneg.mpr (Real.exp_pos _).le)
  have budget : 2*K*(outerLayerFrequency z j)⁻¹ ≤ μ^2 := by
    have h := mul_le_mul_of_nonneg_left (hterm.trans (le_of_lt total.2)) (mul_nonneg zero_le_two hK.le)
    simpa only [← mul_assoc,mul_inv_cancel₀ (mul_pos zero_lt_two hK).ne',one_mul] using h
  have reach := tail hz j N u T sub q hThree V C weak rep paid smooth
  have hFreq := (finite_oldWindow_sobolev_sum hz j N 0 T sub q (fun _ => Nat.zero_le _) V C paid).2
  have keep (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
      ‖curl ((u (Fin.last N)).v t) x-curl ((u 0).v t) x‖ ≤ μ^2 := by
    apply (reach t ht x).1.trans
    calc
      _ ≤ K*(2*(outerLayerFrequency z j)⁻¹) := mul_le_mul_of_nonneg_left hFreq hK.le
      _ = 2*K*(outerLayerFrequency z j)⁻¹ := by ring
      _ ≤ _ := budget
  refine ⟨keep,?_⟩
  intro A p w B E hS hA hB hE hp hw hpw shear
  have hLow := outer_curl_lowerBound_of_rankOne pos.le ((by norm_num : (0:ℝ) ≤ 20).trans hA)
    p w hp hw hpw B E shear
  have hDiff := keep S ⟨hS,le_rfl⟩ 0
  have hRev := norm_sub_norm_le (curl ((u 0).v S) 0) (curl ((u (Fin.last N)).v S) 0)
  rw [norm_sub_rev] at hRev
  have margin : A/4+μ ≤ A-4*‖B‖-4*‖E‖ := by linarith only [hA,hB,hE,hμ₁]
  linarith only [mul_le_mul_of_nonneg_left margin pos.le,hLow,hDiff,hRev]

end ChaplyginBlowup.Acoustic
