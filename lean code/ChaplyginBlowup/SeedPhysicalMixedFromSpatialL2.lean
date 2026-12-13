import ChaplyginBlowup.SeedDifferentiatedScalarProfile

/-! Recover the physical mixed norm, including the pointwise value and the
integral over a full period, from the fixed-angle spatial energy on the
closed slab. The spatial Sobolev loss is independent of the angular order. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem profile_mixed_bounds_of_spatial_gevrey {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] :
    ∃ E : ℝ, 0 < E ∧ ∀ {T A R : ℝ}, 0 < T → 0 ≤ A → 0 ≤ R →
    ∀ (t : Icc (0:ℝ) T) (i j : ℕ) (U : SpaceTime × ℝ → F),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let d := List.replicate i ((1,0):SpaceTime)
      let α := List.replicate j ((0,1):SpaceTime × ℝ)
      ContDiffOn ℝ ∞ U Ω →
      (∀ θ : ℝ, SpatialGevreyL2 (fun x => orderedDerivativeWithin S d
        (fun z => orderedDerivativeWithin Ω α U (z,θ)) (t,x)) A R) →
      ∀ l : List (Fin 3), ProfileMixedBounds (profileMixedJet T U t i j l)
        (((1+E*(1+8*R+(4*R)^2*4))*A)*(4*R)^l.length*(l.length.factorial:ℝ)^2) := by
  obtain ⟨E,hE,embed⟩ := exists_SpatialGevreySup_of_L2 (F := F)
  refine ⟨E,hE,?_⟩
  intro T A R hT hA hR t i j U S Ω d α su rates l
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let f (θ : ℝ) (x : Space) := orderedDerivativeWithin S d
    (fun z => orderedDerivativeWithin Ω α U (z,θ)) (t,x)
  have smooth (θ : ℝ) : ContDiff ℝ ∞ (f θ) := by
    have sθ : ContDiffOn ℝ ∞ (fun z => orderedDerivativeWithin Ω α U (z,θ)) S :=
      (orderedDerivativeWithin_contDiffOn ho su α).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hz => ⟨hz,mem_univ θ⟩)
    exact contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sθ d).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ (x:Space)⟩))
  let K := E*(1+8*R+(4*R)^2*4)
  have hk : 0 ≤ K := by dsimp only [K]; positivity
  have a : A ≤ (1+K)*A := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right (mul_nonneg hk hA)
  have k : K*A ≤ (1+K)*A := by rw [add_mul,one_mul]; exact le_add_of_nonneg_left hA
  let cost := ((1+K)*A)*(4*R)^l.length*(l.length.factorial:ℝ)^2
  have pos : 0 ≤ cost := by dsimp only [cost]; positivity
  have slice (θ : ℝ) : MemLp (fun x => profileMixedJet T U t i j l (x,θ)) 2 volume ∧
      lpNorm (fun x => profileMixedJet T U t i j l (x,θ)) 2 volume ≤ cost := by
    rw [physical_profile_fixed_angle_word hT t i j θ l su]
    exact spatialGevreyL2_mono hA hR a (by linarith : R ≤ 4*R) (rates θ) l
  have point (y : Space × ℝ) : ‖profileMixedJet T U t i j l y‖ ≤ cost := by
    obtain ⟨x,θ⟩ := y
    rw [congrFun (physical_profile_fixed_angle_word hT t i j θ l su) x]
    exact spatialGevreySup_mono (mul_nonneg hk hA) (by positivity) k le_rfl
      (embed hA hR (smooth θ) (rates θ)) l x
  have joint : Continuous (profileMixedJet T U t i j l) := continuous_mixed_coordinate_angle_jet hT
    (orderedDerivativeWithin_contDiffOn ho su (List.replicate i (((1,0):SpaceTime),(0:ℝ)))) t t.property j l
  exact ⟨point,slice,periodCylinder_l2_of_spatial_slices joint period_pos.le pos (fun θ _ => slice θ)⟩

end ChaplyginBlowup.Seed
