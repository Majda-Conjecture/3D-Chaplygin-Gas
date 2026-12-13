import ChaplyginBlowup.OuterSeedFirstPacketPhysicalSpatial
import ChaplyginBlowup.SeedDifferentiatedScalarProfile
import ChaplyginBlowup.OrderedSpatialMultiplication
import ChaplyginBlowup.ConjugatingWeightInterpolation

/-! The actual leading profile separates the original angular factor
from the closed physical amplitude. Weighted spatial and periodic
cylinder norms come from the same supported coordinate jets. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray TimeSobolev DerivativeWeight

/-- The angular and slow variables of a separated profile retain their
derivative orders on the closed physical slab. -/
theorem profileMixedJet_separated_smul
    {T ℓ : ℝ} {a : SpaceTime → Space} (hT : 0 < T)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    let I := Icc (0:ℝ) T
    let Ω := I ×ˢ (univ : Set Space)
    let u (e : SpaceTime × ℝ) := profile ℓ e.2 • a e.1
    ContDiffOn ℝ ∞ a Ω →
    ∀ (t : I) (i j : ℕ) (l : List (Fin 3)) (x : Space) (θ : ℝ),
      profileMixedJet T u t i j l (x,θ) =
        iteratedDeriv j (profile ℓ) θ • orderedDerivative (l.map axis)
          (fun y => orderedDerivativeWithin Ω (List.replicate i ((1,0):SpaceTime)) a (t,y)) x := by
  intro I Ω u ha t i j l x θ
  let P := Ω ×ˢ (univ : Set ℝ)
  have hs : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hf : ContDiff ℝ ∞ (profile ℓ) := profile_smooth hℓ hℓ₁
  have hu : ContDiffOn ℝ ∞ u P := by
    unfold u
    exact (hf.comp contDiff_snd).contDiffOn.smul
      (ha.comp contDiff_fst.contDiffOn (fun _ h => h.1))
  have he := physical_profile_fixed_angle_word hT t i j θ l hu
  rw [congrFun he x]
  let B := iteratedDeriv j (profile ℓ) θ • ContinuousLinearMap.id ℝ Space
  let d := List.replicate i ((1,0):SpaceTime)
  let J := orderedDerivativeWithin P (List.replicate j ((0,1):SpaceTime × ℝ)) u
  have hJ : EqOn (fun z => J (z,θ)) (B ∘ a) Ω := by
    intro z hz
    apply (closedProfile_angleJet_eq_iteratedDeriv hs hu j hz θ).trans
    unfold u
    exact iteratedDeriv_smul_const (hf.contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) (a z)
  have hSlice : (fun y : Space => orderedDerivativeWithin Ω d (fun z => J (z,θ)) (t,y)) =
      B ∘ (fun y => orderedDerivativeWithin Ω d a (t,y)) := by
    funext y
    have hy : ((t:ℝ),y) ∈ Ω := ⟨t.property,mem_univ y⟩
    exact (orderedDerivativeWithin_congr_eqOn hJ d hy).trans
      (orderedDerivativeWithin_map hs ha B d hy)
  have hSmooth : ContDiff ℝ ∞ (fun y : Space => orderedDerivativeWithin Ω d a (t,y)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs ha d).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  change orderedDerivative (l.map axis)
    (fun y : Space => orderedDerivativeWithin Ω d (fun z => J (z,θ)) (t,y)) x = _
  rw [hSlice]
  exact orderedDerivative_map isOpen_univ (l.map axis) B hSmooth.contDiffOn (mem_univ x)

/-- This identity applies to the first profile of the actual selected
wave packet. Closed time derivatives are within the original interval. -/
theorem first_packet_physical_mixed_jet_eq
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let Ω := I ×ˢ (univ : Set Space)
    let u (e : SpaceTime × ℝ) := (V 1 e).fst
    ∀ (t : I) (i j : ℕ) (l : List (Fin 3)) (x : Space) (θ : ℝ),
      profileMixedJet T u t i j l (x,θ) =
        iteratedDeriv j (profile ℓ) θ • orderedDerivative (l.map axis)
          (fun y => orderedDerivativeWithin Ω (List.replicate i ((1,0):SpaceTime)) a (t,y)) x := by
  intro T I Ω u t i j l x θ
  have read : u = fun e => profile ℓ e.2 • a e.1 := by
    unfold u
    rw [hProfiles.2.2.2.2.1]
  rw [read]
  exact profileMixedJet_separated_smul ray.time_pos hℓ hℓ₁ hProfiles.2.2.1 t i j l x θ

private theorem physical_mixed_weight_product {A r s : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (m j : ℕ) : weight m A r*weight j A s ≤ weight (m+j) A (max r s) := by
  have hChoose : 1 ≤ ((m+j).choose m:ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right m j)
  have hW (k : ℕ) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ weight k A R := by unfold weight; positivity
  have h := choose_mul_weights_le (Nat.le_add_right m j) hA hr hs (le_max_left r s) (le_max_right r s)
  rw [Nat.add_sub_cancel_left] at h
  calc
    _ ≤ ((m+j).choose m:ℝ)*weight m A r*weight j A s :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hW m r hr) hChoose) (hW j s hs)
    _ ≤ _ := h
    _ ≤ _ := mul_le_of_le_one_left (hW _ _ (hr.trans (le_max_left _ _)))
      (inv_le_one_of_one_le₀ hChoose)

private theorem continuous_supported_spatial_l2 {F : Type*} [NormedAddCommGroup F]
    {f : Space → F} (hf : Continuous f) {s : Set Space} (hs : IsCompact s)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x ∈ s, ‖f x‖ ≤ C)
    (hZero : ∀ x ∉ s, f x = 0) :
    MemLp f 2 (volume : Measure Space) ∧
      lpNorm f 2 (volume : Measure Space) ≤ (((volume : Measure Space) s)^(1/2:ℝ)).toReal*C := by
  have hIndicator : s.indicator f = f := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx f
    · exact (indicator_of_notMem hx f).trans (hZero x hx).symm
  let μ := (volume : Measure Space).restrict s
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C :=
    (ae_restrict_mem hs.isClosed.measurableSet).mono (fun x hx => hBound x hx)
  have hm : MemLp f 2 (volume : Measure Space) := by
    rw [← hIndicator,memLp_indicator_iff_restrict hs.isClosed.measurableSet]
    exact MemLp.of_bound hf.aestronglyMeasurable C hb
  have hLp := eLpNorm_le_of_ae_bound (p := (2:ℝ≥0∞)) hb
  change eLpNorm f 2 μ ≤ _ at hLp
  have hpow : ((volume : Measure Space) s)^(1/2:ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hs.measure_lt_top (μ := (volume : Measure Space))).ne
  refine ⟨hm,?_⟩
  have hL : eLpNorm f 2 (volume : Measure Space) ≤ ((volume : Measure Space) s)^(1/2:ℝ)*ENNReal.ofReal C := by
    rw [← hIndicator,eLpNorm_indicator_eq_eLpNorm_restrict hs.isClosed.measurableSet]
    rwa [Measure.restrict_apply_univ,ENNReal.toReal_ofNat,← one_div] at hLp
  rw [← toReal_eLpNorm hm.1]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hpow ENNReal.ofReal_ne_top) hL).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC])

set_option maxHeartbeats 17000000 in
/-- Read the original periodic cylinder norm of the actual normalized
first profile. A physical amplitude time grade can be supplied
separately, including the zeroth grade from the inverse-flow estimate. -/
theorem exists_first_packet_physical_mixed_bounds :
    ∃ Cθ : ℝ, 1 ≤ Cθ ∧
      ∀ {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
        (_ : 0 < ℓ) (_ : ℓ ≤ 1) (_ : 0 ≤ K)
        {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let Ω := I ×ˢ (univ : Set Space)
      let u (e : SpaceTime × ℝ) := (V 1 e).fst
      ∀ (g : Trace T ℝ) (t : I) (i : ℕ) {A H r aw R : ℝ},
        0 ≤ A → 0 ≤ H → 0 ≤ r → 0 ≤ aw → 0 < R →
        let D := K*(ℓ/2)
        let B := Metric.closedBall (0:Space) D
        let amp (x : Space) := (ray.data.amplitude*g t)⁻¹ •
          orderedDerivativeWithin Ω (List.replicate i ((1,0):SpaceTime)) a (t,x)
        (∀ m x, ‖iteratedFDeriv ℝ m amp x‖ ≤ H*weight m A r) →
        ∀ (j : ℕ) (l : List (Fin 3)),
          let J (z : Space × ℝ) := (ray.data.amplitude*g t)⁻¹ • profileMixedJet T u t i j l z
          let cost := Cθ*H*weight (l.length+j) A (max r (Cθ*ℓ⁻¹))
          let weighted (z : Space × ℝ) := conjugatingWeight aw R z.1 • J z
          let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 period))
          (∀ z, ‖J z‖ ≤ cost) ∧
          MemLp weighted 2 ν ∧ lpNorm weighted 2 ν ≤
            Real.sqrt period*(((volume : Measure Space) B)^(1/2:ℝ)).toReal*((1+D/R)^aw*cost) := by
  obtain ⟨Cθ,hCθ,hAngular⟩ := exists_profile_constant
  refine ⟨Cθ,hCθ,?_⟩
  intro μ S ℓ K v ray hℓ hℓ₁ hK c N a V hProfiles T I Ω u g t i A H r aw R hA hH hr haw hR D B amp
    hAmp j l J cost weighted ν
  have hD : 0 ≤ D := mul_nonneg hK (by positivity)
  have hSupport (m : ℕ) (x : Space) (hx : x ∉ B) : iteratedFDeriv ℝ m amp x = 0 :=
    ray.leading_amplitude_time_spatial_support hℓ hℓ₁ hK hProfiles t (ray.data.amplitude*g t)⁻¹ i m x hx
  have hId := first_packet_physical_mixed_jet_eq hℓ hℓ₁ hProfiles t i j l
  rcases hProfiles with ⟨_,_,ha,_,_,_⟩
  have hΩ : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Icc ray.time_pos).prod uniqueDiffOn_univ
  let q (x : Space) := orderedDerivativeWithin Ω (List.replicate i ((1,0):SpaceTime)) a (t,x)
  have hq : ContDiff ℝ ∞ q := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hΩ ha _).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hAmpSmooth : ContDiff ℝ ∞ amp := hq.const_smul _
  let L := (ray.data.amplitude*g t)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hEq (z : Space × ℝ) : J z =
      iteratedDeriv j (profile ℓ) z.2 • orderedDerivative (l.map axis) amp z.1 := by
    have hm := orderedDerivative_map isOpen_univ (l.map axis) L hq.contDiffOn (mem_univ z.1)
    change orderedDerivative (l.map axis) amp z.1 =
      (ray.data.amplitude*g t)⁻¹ • orderedDerivative (l.map axis) q z.1 at hm
    dsimp only [J]
    rw [hId z.1 z.2,hm]
    exact smul_comm _ _ _
  have hw (x : Space) : ‖orderedDerivative (l.map axis) amp x‖ ≤ H*weight l.length A r := by
    have h := orderedDerivative_norm_le_of_tensor_bound hAmpSmooth (fun m => H*weight m A r)
      hAmp (l.map axis) x
    have hProd : (∏ k : Fin (l.map axis).length, ‖(l.map axis).get k‖) = 1 := by
      apply Finset.prod_eq_one
      intro k _
      obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.get_mem (l.map axis) k)
      rw [← hj]
      simp [axis,PiLp.norm_single]
    simpa only [hProd,mul_one,List.length_map] using h
  have hθ (θ : ℝ) : |iteratedDeriv j (profile ℓ) θ| ≤ Cθ*weight j A (Cθ*ℓ⁻¹) := by
    have he : 1 ≤ Real.exp (A*(j:ℝ)^16) := Real.one_le_exp (by positivity)
    refine (hAngular ℓ hℓ hℓ₁ j θ).trans ?_
    unfold weight
    rw [pow_succ,mul_pow]
    calc
      _ = Cθ*((Cθ^j*(ℓ⁻¹)^j)*(j.factorial:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity [hCθ]) he)
        (zero_le_one.trans hCθ)
  have hRad : 0 ≤ Cθ*ℓ⁻¹ := mul_nonneg (zero_le_one.trans hCθ) (inv_nonneg.mpr hℓ.le)
  have hCost : 0 ≤ cost := by dsimp only [cost,weight]; positivity [hCθ]
  have hPoint (z : Space × ℝ) : ‖J z‖ ≤ cost := by
    rw [hEq,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ (Cθ*weight j A (Cθ*ℓ⁻¹))*(H*weight l.length A r) :=
        mul_le_mul (hθ z.2) (hw z.1) (norm_nonneg _) (by unfold weight; positivity [hCθ])
      _ = (Cθ*H)*(weight l.length A r*weight j A (Cθ*ℓ⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (physical_mixed_weight_product hA hr hRad l.length j)
        (mul_nonneg (zero_le_one.trans hCθ) hH)
  refine ⟨hPoint,?_⟩
  have hZero (z : Space × ℝ) (hz : z.1 ∉ B) : J z = 0 := by
    rw [hEq]
    have hrw := iteratedFDeriv_apply_directionWord (l.map axis).length (l.map axis).get hAmpSmooth z.1
    rw [List.ofFn_get,hSupport _ _ hz] at hrw
    rw [← hrw]
    change _ • (0:Space) = 0
    exact smul_zero _
  have hJ : Continuous J := by
    have hcθ : Continuous (iteratedDeriv j (profile ℓ)) :=
      ContDiff.continuous_iteratedDeriv j (profile_smooth hℓ hℓ₁)
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    have hc := (orderedDerivative_contDiffOn isOpen_univ (l.map axis) hAmpSmooth.contDiffOn).continuousOn
    exact ((hcθ.comp continuous_snd).smul ((continuousOn_univ.mp hc).comp continuous_fst)).congr
      (fun z => (hEq z).symm)
  have hWeighted : Continuous weighted :=
    ((conjugatingWeight_contDiff aw R).continuous.comp continuous_fst).smul hJ
  let P := (1+D/R)^aw*cost
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg (by positivity) _) hCost
  have hBcompact : IsCompact B := isCompact_closedBall _ _
  have hSlice (θ : ℝ) :
      MemLp (fun x => weighted (x,θ)) 2 volume ∧
      lpNorm (fun x => weighted (x,θ)) 2 volume ≤ (((volume : Measure Space) B)^(1/2:ℝ)).toReal*P := by
    apply continuous_supported_spatial_l2 (hWeighted.comp (continuous_id.prodMk continuous_const)) hBcompact hP
    · intro x hx
      have hx' : ‖x-(0:Space)‖ ≤ D := by
        simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hx
      have hw := conjugatingWeight_le_of_displacement haw hR hx'
      have h0 : conjugatingWeight aw R (0:Space) = 1 := by simp [conjugatingWeight]
      rw [h0,mul_one] at hw
      change ‖conjugatingWeight aw R x • J (x,θ)‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (conjugatingWeight_pos aw R x).le]
      exact mul_le_mul hw (hPoint (x,θ)) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
    · intro x hx
      change conjugatingWeight aw R x • J (x,θ) = 0
      rw [hZero (x,θ) hx,smul_zero]
  have h := periodCylinder_l2_of_spatial_slices hWeighted period_pos.le
    (mul_nonneg ENNReal.toReal_nonneg hP) (fun θ _ => hSlice θ)
  exact ⟨h.1,h.2.trans_eq (by dsimp only [P]; ring)⟩

set_option maxHeartbeats 11000000 in
/-- In the zeroth time grade, the actual label bound and the original
inverse particle map give the weighted physical space-angle estimate. -/
theorem exists_first_packet_spatial_angle_bounds :
    ∃ Cθ : ℝ, 1 ≤ Cθ ∧
      ∀ {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
        (_ : 0 < ℓ) (_ : ℓ ≤ 1) (_ : 0 ≤ K)
        {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let L := Metric.closedBall (0:Space) ℓ
      let u (e : SpaceTime × ℝ) := (V 1 e).fst
      ∀ (g : Trace T ℝ) {A H r D rY aw R : ℝ},
        0 ≤ A → 0 ≤ H → 0 ≤ r → 0 ≤ D → 0 ≤ rY → 0 ≤ aw → 0 < R →
        (∀ m (t : I) (y : L),
          ‖iteratedFDerivWithin ℝ m
            (fun x => (ray.data.amplitude*g t)⁻¹ • a (t,ray.maps t x)) L y‖ ≤ H*weight m A r) →
        (∀ j, 0 < j → ∀ (t : I) x,
          ‖iteratedFDeriv ℝ j ((ray.maps t).symm : Space → Space) x‖ ≤ D*weight j A rY) →
        ∀ (t : I) (j : ℕ) (l : List (Fin 3)),
          let rPhys := rY*(D*r+2)*Real.exp A
          let B := Metric.closedBall (0:Space) (K*(ℓ/2))
          let J (z : Space × ℝ) := (ray.data.amplitude*g t)⁻¹ • profileMixedJet T u t 0 j l z
          let cost := Cθ*H*weight (l.length+j) A (max rPhys (Cθ*ℓ⁻¹))
          let weighted (z : Space × ℝ) := conjugatingWeight aw R z.1 • J z
          let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 period))
          (∀ z, ‖J z‖ ≤ cost) ∧ MemLp weighted 2 ν ∧ lpNorm weighted 2 ν ≤
            Real.sqrt period*(((volume : Measure Space) B)^(1/2:ℝ)).toReal*((1+K*(ℓ/2)/R)^aw*cost) := by
  obtain ⟨Cθ,hCθ,bound⟩ := exists_first_packet_physical_mixed_bounds
  refine ⟨Cθ,hCθ,?_⟩
  intro μ S ℓ K v ray hℓ hℓ₁ hK c N a V hProfiles T I L u g A H r D rY aw R hA hH hr hD hrY haw hR
    hLabel hY t j l rPhys B J cost weighted ν
  have hrPhys : 0 ≤ rPhys := by dsimp only [rPhys]; positivity
  have hSpatial := ray.normalized_amplitude_physical_spatial hℓ hℓ₁ hK hProfiles g
    hA hH hr hD hrY hLabel hY t
  exact bound ray hℓ hℓ₁ hK hProfiles g t 0 hA hH hrPhys haw hR
    (fun m x => (hSpatial.2 m x).1) j l

end ChaplyginBlowup.Seed
