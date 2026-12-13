import ChaplyginBlowup.OuterSeedFirstRayCarlemanNorm

/-! Put the original scaled cutoff and angular factor back into the
same normalized first profile. At each time the normalization is a
constant in the label variables. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev DerivativeWeight

set_option maxHeartbeats 12500000 in
/-- A bound on the raw amplitude in the original labels gives the same
spatial label bounds for the actual first amplitude. The scale of the
cutoff is paid by its original spatial radius. -/
theorem exists_first_packet_normalized_amplitude_label_jet_bound :
    ∃ Ccut : ℝ, 1 ≤ Ccut ∧
      ∀ {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
        (_ : 0 < μ) (_ : 0 < ℓ)
        {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      let I := Icc (0:ℝ) (S/μ)
      let L := Metric.closedBall (0:Space) ℓ
      let α := ray.data.amplitude
      ∀ (g : Trace (S/μ) ℝ), (∀ t, 0 < g t) →
      ∀ (F : I → Space → Space),
        (∀ t, ContDiffOn ℝ ∞ (F t) L) →
        (∀ (t : I) (y : L), F t y = ray.data.w y (μ*t)) →
      ∀ {A H r : ℝ}, 0 ≤ A → 0 ≤ H → 0 ≤ r →
        (∀ m (t : I) (y : L), ‖iteratedFDerivWithin ℝ m (F t) L y‖ ≤
          g t*(H*weight m A r)) →
        ∀ m (t : I) (y : L),
        ‖iteratedFDerivWithin ℝ m
            (fun x => (α*g t)⁻¹ • a (t,ray.maps t x)) L y‖ ≤
          (3*μ*Ccut*H)*weight m A (max (Ccut*ℓ⁻¹) r) := by
  obtain ⟨Ccut,hCcut,hCut⟩ := SpatialCutoff.cutoff_gevrey.uniform
  refine ⟨Ccut,hCcut,?_⟩
  intro μ S ℓ K v ray hμ hℓ c N a V hLeading I L α g hg F hF hRead A H r hA hH hr hBudget m t y
  rcases hLeading with ⟨hα,_,_,hAmp,_⟩
  let Lχ : Space →L[ℝ] Space := ℓ⁻¹ • ContinuousLinearMap.id ℝ Space
  let χ : Space → ℝ := SpatialCutoff.χ₀ ∘ Lχ
  have hχ : ContDiff ℝ ∞ χ := SpatialCutoff.cutoff_gevrey.smooth.comp Lχ.contDiff
  have hLχ : ‖Lχ‖ ≤ ℓ⁻¹ := by
    dsimp only [Lχ]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hℓ.le) norm_id_le
  have hL : UniqueDiffOn ℝ L := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hℓ)⟩
  have hCutBound (n : ℕ) : ‖iteratedFDerivWithin ℝ n χ L y‖ ≤ Ccut*weight n A (Ccut*ℓ⁻¹) := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hL
      (hχ.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) y.property,
      Lχ.iteratedFDeriv_comp_right SpatialCutoff.cutoff_gevrey.smooth _
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
    have h := (iteratedFDeriv ℝ n SpatialCutoff.χ₀ (Lχ y)).norm_compContinuousLinearMap_le
      (fun _ => Lχ)
    simp only [prod_const,card_univ,Fintype.card_fin] at h
    have hCut0 : ‖iteratedFDeriv ℝ n SpatialCutoff.χ₀ (Lχ y)‖ * ‖Lχ‖^n ≤
        (Ccut^(n+1)*(n.factorial:ℝ)^2)*(ℓ⁻¹)^n := by
      exact mul_le_mul (hCut n (Lχ y)) (pow_le_pow_left₀ (norm_nonneg _) hLχ n)
        (by positivity) (by positivity [hCcut])
    refine h.trans (hCut0.trans ?_)
    unfold weight
    rw [pow_succ,mul_pow]
    have hExp : 1 ≤ Real.exp (A*(n:ℝ)^16) := Real.one_le_exp (by positivity)
    calc
      _ = Ccut*((Ccut^n*(ℓ⁻¹)^n)*(n.factorial:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity [hCcut]) hExp) (zero_le_one.trans hCcut)
  let app := lsmul ℝ ℝ (E := Space)
  have hApp : ‖app‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r'
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖r' • x‖ ≤ _
    rw [norm_smul,one_mul]
  let P (x : Space) := χ x • F t x
  have hP : ContDiffOn ℝ ∞ P L := hχ.contDiffOn.smul (hF t)
  have hPBound : ‖iteratedFDerivWithin ℝ m P L y‖ ≤
      3*Ccut*(g t*H)*weight m A (max (Ccut*ℓ⁻¹) r) := by
    apply norm_iteratedFDerivWithin_bilinear_le_weight app hApp y.property hL hχ.contDiffOn (hF t)
      hA (mul_nonneg (zero_le_one.trans hCcut) (inv_nonneg.mpr hℓ.le)) hr
      (zero_le_one.trans hCcut) (mul_nonneg (hg t).le hH) hCutBound
    intro n
    exact (hBudget n t y).trans_eq (by ring)
  let d := μ/g t
  let C := d • ContinuousLinearMap.id ℝ Space
  have hEq : EqOn (fun x => (α*g t)⁻¹ • a (t,ray.maps t x)) (C ∘ P) L := by
    intro x hx
    change (α*g t)⁻¹ • a (t,ray.maps t x) = d • (χ x • F t x)
    have h := hAmp t (⟨x,hx⟩ : L)
    change a (t,ray.maps t x) = (μ*α*χ x) • ray.data.w (⟨x,hx⟩ : L) (μ*t) at h
    rw [h,← hRead t (⟨x,hx⟩ : L)]
    simp only [smul_smul]
    congr 1
    dsimp only [d]
    field_simp [show α ≠ 0 from hα.ne',(hg t).ne']
  have hCnorm : ‖C‖ ≤ μ/g t := by
    unfold C
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hμ.le (hg t).le)]
    exact mul_le_of_le_one_right (div_nonneg hμ.le (hg t).le) norm_id_le
  rw [iteratedFDerivWithin_congr hEq y.property m]
  calc
    _ ≤ ‖C‖*‖iteratedFDerivWithin ℝ m P L y‖ :=
      C.norm_iteratedFDerivWithin_comp_left (hP y y.property) hL y.property
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
    _ ≤ (μ/g t)*(3*Ccut*(g t*H)*weight m A (max (Ccut*ℓ⁻¹) r)) :=
      mul_le_mul hCnorm hPBound (norm_nonneg _) (div_nonneg hμ.le (hg t).le)
    _ = _ := by field_simp [(hg t).ne']

set_option maxHeartbeats 12500000 in
/-- A bound on the raw amplitude in the original labels gives the same
spatial label bounds for the actual first profile. The scale of the
cutoff is paid by its original spatial radius. -/
theorem exists_first_packet_normalized_label_jet_bound :
    ∃ Ccut : ℝ, 1 ≤ Ccut ∧
      ∀ {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
        (_ : 0 < μ) (_ : 0 < ℓ) (_ : ℓ ≤ 1)
        {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      let I := Icc (0:ℝ) (S/μ)
      let L := Metric.closedBall (0:Space) ℓ
      let α := ray.data.amplitude
      ∀ (g : Trace (S/μ) ℝ), (∀ t, 0 < g t) →
      ∀ (F : I → Space → Space),
        (∀ t, ContDiffOn ℝ ∞ (F t) L) →
        (∀ (t : I) (y : L), F t y = ray.data.w y (μ*t)) →
      ∀ {A H r : ℝ}, 0 ≤ A → 0 ≤ H → 0 ≤ r →
        (∀ m (t : I) (y : L), ‖iteratedFDerivWithin ℝ m (F t) L y‖ ≤
          g t*(H*weight m A r)) →
        ∀ m (t : I) θ (y : L),
        ‖iteratedFDerivWithin ℝ m
            (fun x => (α*g t)⁻¹ • (V 1 ((t,ray.maps t x),θ)).fst) L y‖ ≤
          (3*μ*Angle.period*Ccut*H)*weight m A (max (Ccut*ℓ⁻¹) r) := by
  obtain ⟨Ccut,hCcut,est⟩ := exists_first_packet_normalized_amplitude_label_jet_bound
  refine ⟨Ccut,hCcut,?_⟩
  intro μ S ℓ K v ray hμ hℓ hℓ₁ c N a V hLeading I L α g hg F hF hRead A H r hA hH hr hBudget m t θ y
  have hMain := est ray hμ hℓ hLeading g hg F hF hRead hA hH hr hBudget m t y
  rcases hLeading with ⟨_,_,ha,_,hV,_⟩
  let f (x : Space) := (α*g t)⁻¹ • a (t,ray.maps t x)
  let B := Angle.profile ℓ θ • ContinuousLinearMap.id ℝ Space
  have hL : UniqueDiffOn ℝ L := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hℓ)⟩
  have hMap : MapsTo (fun x : Space => ((t:ℝ),ray.maps t x)) L (I ×ˢ (univ : Set Space)) :=
    fun _ _ => ⟨t.property,mem_univ _⟩
  have hX : ContDiffOn ℝ ∞ (fun x : Space => ((t:ℝ),ray.maps t x)) L :=
    contDiffOn_const.prodMk (ray.smooth_forward.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hf : ContDiffOn ℝ ∞ f L := (ha.comp hX hMap).const_smul _
  have hEq : (fun x => (α*g t)⁻¹ • (V 1 ((t,ray.maps t x),θ)).fst) = B ∘ f := by
    funext x
    rw [hV]
    change (α*g t)⁻¹ • (Angle.profile ℓ θ • a (t,ray.maps t x)) =
      Angle.profile ℓ θ • ((α*g t)⁻¹ • a (t,ray.maps t x))
    exact smul_comm _ _ _
  have hB : ‖B‖ ≤ Angle.period := by
    dsimp only [B]
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) norm_id_le).trans (Angle.profile_abs_le hℓ hℓ₁ θ)
  rw [hEq]
  calc
    _ ≤ ‖B‖*‖iteratedFDerivWithin ℝ m f L y‖ :=
      B.norm_iteratedFDerivWithin_comp_left (hf y y.property) hL y.property
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
    _ ≤ _ := (mul_le_mul hB hMain (norm_nonneg _) Angle.period_pos.le).trans_eq (by ring)

end ChaplyginBlowup.Seed
