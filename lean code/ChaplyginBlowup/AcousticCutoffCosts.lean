import ChaplyginBlowup.AcousticCutoffSources
import ChaplyginBlowup.AcousticCutoffRegularity
import ChaplyginBlowup.CutoffTraces

/-! For smooth solutions, the ordinary and weighted source norms of the cutoff equations converge to the original norms. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open Helmholtz ChaplyginBlowup.Dyadic

private theorem kinetic_le_reference {ι : Type*} (W V : Variables ι) (z : ι × Space) :
    ‖W.kinetic z‖ ≤ 2*V.size z + (|W.p z-V.p z| + ‖W.q z-V.q z‖) := by
  have hp : |W.p z| ≤ |W.p z-V.p z| + |V.p z| := by simpa only [sub_add_cancel] using abs_add_le (W.p z-V.p z) (V.p z)
  have hq : ‖W.q z‖ ≤ ‖W.q z-V.q z‖ + ‖V.q z‖ := by simpa only [sub_add_cancel] using norm_add_le (W.q z-V.q z) (V.q z)
  obtain ⟨hP,hQ,_⟩ := V.components_le_size z
  rw [show ‖W.kinetic z‖ = W.kinetic z from Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith only [W.kinetic_le_components z,hp,hq,hP,hQ]

private theorem kinetic_eq_of_match {ι : Type*} (W V : Variables ι) (z : ι × Space)
    (h : |W.p z-V.p z| + ‖W.q z-V.q z‖ ≤ 0) : W.kinetic z = V.kinetic z := by
  have he : |W.p z-V.p z| + ‖W.q z-V.q z‖ = 0 := le_antisymm h (by positivity)
  obtain ⟨hp,hq⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (norm_nonneg _)).1 he
  have p := sub_eq_zero.mp (abs_eq_zero.mp hp)
  have q := sub_eq_zero.mp (norm_eq_zero.mp hq)
  simp only [Variables.kinetic,p,q]

/-- The interval and the two source decompositions stay fixed as the cutoff radius grows.
The bound on the extra physical forcing is supplied by cutForcingOn_spatial_bound. -/
theorem actual_cut_source_limits {a T : ℝ} {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hU : (Variables.ofFields p ψ).Sobolev (volume.restrict (Icc a T)))
    (hF : (Variables.ofFields G f).Sobolev (volume.restrict (Icc a T)))
    (hZ : (Variables.ofFields H g).Sobolev (volume.restrict (Icc a T)))
    (uFin : ordinaryNorm (volume.restrict (Icc a T)) (Variables.ofFields p ψ).kinetic ≠ ⊤)
    (oFin : ordinaryNorm (volume.restrict (Icc a T)) (Variables.ofFields G f).kinetic ≠ ⊤)
    (wFin : sourceNorm (volume.restrict (Icc a T)) (Variables.ofFields H g).kinetic ≠ ⊤)
    (hforcing : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ Icc a T, ∀ x : Space,
      ‖cutForcingOn R c p ψ v (t,x)‖ ≤ A/R * (Variables.ofFields p ψ).size (t,x)) :
    let τ := volume.restrict (Icc a T)
    let χ := fun n : ℕ => outerCutoff ((n:ℝ)+1)
    Tendsto (fun n => ordinaryNorm τ (Variables.ofFields (cutPressureSource (χ n) c p ψ G v)
      (cutPotentialSource (χ n) ψ f v)).kinetic) atTop (𝓝 (ordinaryNorm τ (Variables.ofFields G f).kinetic)) ∧
    Tendsto (fun n => sourceNorm τ (Variables.ofFields (cutField (χ n) H) (cutField (χ n) g)).kinetic)
      atTop (𝓝 (sourceNorm τ (Variables.ofFields H g).kinetic)) := by
  let τ := volume.restrict (Icc a T)
  let U := Variables.ofFields p ψ
  let F := Variables.ofFields G f
  let Z := Variables.ofFields H g
  let r (n : ℕ) : ℝ := (n:ℝ)+1
  let χ (n : ℕ) := outerCutoff (r n)
  let O (n : ℕ) := Variables.ofFields (cutPressureSource (χ n) c p ψ G v) (cutPotentialSource (χ n) ψ f v)
  let W (n : ℕ) := Variables.ofFields (cutField (χ n) H) (cutField (χ n) g)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hsli (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  have traceTime : ∀ᵐ z ∂τ.prod (volume : Measure Space), z.1 ∈ Icc a T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  obtain ⟨K,hK,cut⟩ := Variables.cutError_bound
  obtain ⟨A,hA,hbound⟩ := hforcing
  let D := (2+K) • F.size + A • U.size
  have mD : AEStronglyMeasurable D (τ.prod volume) := (hF.size_meas.const_smul _).add (hU.size_meas.const_smul _)
  have fD : ordinaryNorm τ D ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ordinaryNorm_add_le (hF.size_meas.const_smul (2+K)) (hU.size_meas.const_smul A))
    rw [Variables.ordinary_mul,Variables.ordinary_mul]
    have h₁ := (hF.ordinary_bound.trans_lt (ENNReal.mul_lt_top (by norm_num) oFin.lt_top)).ne
    have h₂ := (hU.ordinary_bound.trans_lt (ENNReal.mul_lt_top (by norm_num) uFin.lt_top)).ne
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by finiteness) h₁, ENNReal.mul_ne_top (by finiteness) h₂⟩
  have hcut (V : Variables ℝ) (n : ℕ) (z : SpaceTime) : V.cutError (r n) z ≤ K*V.size z := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ V.cutError (r n) z from add_nonneg (abs_nonneg _) (norm_nonneg _))] using cut V _ (hr n) z
  have diff (n : ℕ) (z : SpaceTime) : |(O n).p z-F.p z| + ‖(O n).q z-F.q z‖ ≤
      F.cutError (r n) z + cutForcingOn (r n) c p ψ v z :=
    ordinary_cut_difference hc hc₀ hψ hv (r n) z.1 ((hf.comp (hsli z.1)).differentiable (by simp)) z.2
  have wdiff (n : ℕ) (z : SpaceTime) : |(W n).p z-Z.p z| + ‖(W n).q z-Z.q z‖ = Z.cutError (r n) z := by
    obtain ⟨he,hq,_⟩ := ofFields_cut (r n) H g z.1 z.2 ((hg.comp (hsli z.1)).differentiable (by simp) z.2)
    change |(W n).p (z.1,z.2)-Z.p z| + ‖(W n).q (z.1,z.2)-Z.q z‖ = _
    rw [show (W n).p (z.1,z.2) = (Z.spatialCut (r n)).p (z.1,z.2) from he,
      show (W n).q (z.1,z.2) = (Z.spatialCut (r n)).q (z.1,z.2) from hq]
    rfl
  constructor
  · apply ordinary_tendsto_dominated (D := D) _ mD fD _ _
    · intro n
      exact (cut_sobolev_sources τ hc hc₀ hp hψ hv hf hg hF.p_meas hZ.p_meas (hr n)).1.kinetic_meas
    · intro n
      filter_upwards [traceTime] with z ht
      have he := hbound (r n) (hr n) z.1 ht z.2
      have hnon : 0 ≤ cutForcingOn (r n) c p ψ v z := add_nonneg (abs_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnon] at he
      have hAr : A/r n ≤ A := div_le_self hA (by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n])
      have hh := he.trans (mul_le_mul_of_nonneg_right hAr (Real.sqrt_nonneg _))
      have dnorm : ‖D z‖ = (2+K)*F.size z + A*U.size z :=
        Real.norm_of_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (mul_nonneg hA (Real.sqrt_nonneg _)))
      rw [dnorm]
      linarith only [kinetic_le_reference (O n) F z,diff n z,hcut F n z,hh]
    · apply Filter.Eventually.of_forall
      intro z
      obtain ⟨N,hN⟩ := exists_nat_gt ‖z.2‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hin : ‖z.2‖ < r n := by dsimp [r]; linarith [show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn]
      have hzero : cutForcingOn (r n) c p ψ v z = 0 :=
        cutForcingError_flat (hr n) _ _ ((hψ.comp (hsli z.1)).differentiable (by simp) z.2)
          ((hv.comp (hsli z.1)).differentiable (by simp) z.2) (Or.inl hin)
      apply kinetic_eq_of_match
      simpa only [Variables.cutError_inner (hr n) F z hin,hzero,add_zero] using diff n z
  · let E := (2+K) • Z.size
    apply dyadic_tendsto_inside (D := E) _ _ _
    · rw [show E = (2+K) • Z.size from rfl, Variables.dyadic_mul]
      exact ENNReal.mul_ne_top (by finiteness) ((hZ.weighted_bound.trans_lt (ENNReal.mul_lt_top (by norm_num) wFin.lt_top)).ne)
    · intro n
      apply Filter.Eventually.of_forall
      intro z
      have hn : ‖E z‖ = (2+K)*Z.size z := Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      rw [hn]
      linarith only [kinetic_le_reference (W n) Z z,wdiff n z,hcut Z n z]
    · intro n
      apply Filter.Eventually.of_forall
      intro z hin
      apply kinetic_eq_of_match
      rw [wdiff,Variables.cutError_inner (hr n) Z z hin]

end ChaplyginBlowup.Acoustic
