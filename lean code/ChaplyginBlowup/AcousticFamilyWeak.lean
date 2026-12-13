import ChaplyginBlowup.AcousticFamilyWeakInterior
import ChaplyginBlowup.AcousticClosedInterval

/-! The closed-interval estimate for a finite family of weak acoustic solutions retains the energy traces at both endpoints. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

/-- The joint weak estimate on the original closed time slab, for an internally
smooth common background and Sobolev source potentials. -/
theorem weak_family_energy_mixed_estimate_smooth_background {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℝ}, 0 ≤ T →
      ∀ (U F Z : A → Variables ℝ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
        {B : ℝ → ℝ} {E : A → ℝ → EnergySpace},
      (∀ i, (U i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, (F i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, (Z i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) + ((F i).potential+(Z i).potential) w)) →
      (∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      (⨆ t : Icc 0 T, familyKineticSliceNorm U t) +
        localEnergy (volume.restrict (Icc 0 T)) (componentNorm fun i => (U i).size) ≤
      ENNReal.ofReal C * (familyKineticSliceNorm U 0 +
        (ordinaryNorm (volume.restrict (Icc 0 T)) (familyKinetic F) +
          sourceNorm (volume.restrict (Icc 0 T)) (familyKinetic Z))) := by
  obtain ⟨δ,C,hδ,hC,hwin⟩ := weak_family_energy_mixed_estimate_interior h₀ h₁ hν hsub
  let M := max 1 C
  refine ⟨δ,M,hδ,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro A _ _ _ T hT U F Z c v B E hU hF hZ hE hrep hc hv hP hΨ hcoeff hodd htD hxD hmono hpos henv
  rcases eq_or_lt_of_le hT with rfl | hT'
  · have hzero : (volume : Measure ℝ).restrict (Icc 0 0) = 0 := by
      rw [Measure.restrict_eq_zero, Icc_self]
      simp
    have hM : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left ..)
    rw [hzero]
    simp only [localEnergy,shellL2,sourceNorm,ordinaryNorm,Measure.zero_prod,Measure.restrict_zero,
      eLpNorm_measure_zero,mul_zero,iSup_const,tsum_zero,lintegral_zero_measure,add_zero]
    apply le_trans _ (show familyKineticSliceNorm U 0 ≤ ENNReal.ofReal M * familyKineticSliceNorm U 0 from by
      simpa only [one_mul] using mul_le_mul_left hM (familyKineticSliceNorm U 0))
    apply iSup_le
    intro t
    have ht : (t:ℝ) = 0 := le_antisymm t.property.2 t.property.1
    rw [ht]
  · let a (n : ℕ) : ℝ := T * smoothingRadius (n+2)
    let b (n : ℕ) : ℝ := T - a n
    have ha (n : ℕ) : 0 < a n := mul_pos hT' (smoothingRadius_pos _)
    have hb (n : ℕ) : b n < T := sub_lt_self _ (ha n)
    have hab (n : ℕ) : a n ≤ b n := by
      have hsmall : smoothingRadius (n+2) ≤ 1/3 := by
        unfold smoothingRadius
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      have ha' : a n ≤ T*(1/3) := mul_le_mul_of_nonneg_left hsmall hT'.le
      dsimp only [b]
      linarith
    have ha₀ : Tendsto a atTop (𝓝 0) := by
      simpa only [a,mul_zero,Function.comp_def] using (tendsto_const_nhds (x := T)).mul
        (smoothingRadius_zero.comp (tendsto_add_atTop_nat 2))
    have hbT : Tendsto b atTop (𝓝 T) := by
      simpa only [b,sub_zero] using (tendsto_const_nhds (x := T)).sub ha₀
    have hs (n : ℕ) : Icc (a n) (b n) ⊆ Icc 0 T :=
      fun t ht => ⟨(ha n).le.trans ht.1,ht.2.trans (hb n).le⟩
    have hleft (n : ℕ) : a n ∈ Icc 0 T := hs n (left_mem_Icc.mpr (hab n))
    have htrace := familyKineticSliceNorm_continuousOn hE hrep
    have hsize := componentNorm_meas (fun i => (hU i).size_meas)
    have hclosed := mixed_bound_of_interior_profiles hT' ha₀ hbT hleft hs
      (familyKineticSliceNorm U) (componentNorm fun i => (U i).size) hsize
      (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top htrace
      (Eventually.of_forall (fun n => hwin U F Z hU hF hZ hE hrep hc hv hP hΨ hcoeff hodd htD hxD hmono hpos henv
        (ha n) (hab n) (hb n)))
    exact hclosed.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) _)

end ChaplyginBlowup.Acoustic
