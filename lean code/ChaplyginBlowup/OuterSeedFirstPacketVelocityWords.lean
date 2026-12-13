import ChaplyginBlowup.OuterSeedFirstPacketCylinderWords
import ChaplyginBlowup.DerivativeWeightMonotonicity

/-! The initial transverse velocity arrays on the actual closed
cylinder used by the first acoustic longitudinal solve. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

/-- Read the velocity component of the acoustic array on the same measure
and with the same factor after differentiation. -/
theorem profileVelocityCylinder_memLp_le_of_sound {T : ℝ} (hT : 0 < T)
    (V : SoundProfile)
    (hV : ContDiffOn ℝ ∞ V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (q : ℝ) (j : ℕ) (t : Icc (0:ℝ) T) (m : ℕ)
    {p : ℝ≥0∞} {ν : Measure (Space × ℝ)} :
    let d := transverseLabelAngleAxis
    let U := profileSlabTimeWordJet d q (profileSoundFibre V) j t m
    let W := profileSlabTimeWordJet d q (fun z => (V ((z.1,z.2.1),z.2.2)).fst) j t m
    MemLp U p ν → MemLp W p ν ∧ lpNorm W p ν ≤ lpNorm U p ν := by
  intro d U W hU
  let L := (ContinuousLinearMap.fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun u => by
    change ‖u.snd‖ ≤ 1*‖u‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
  let F := profileSoundFibre V
  have hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) :=
    profileSoundFibre_contDiffOn hV
  have hRead : (fun z : ℝ × (Space × ℝ) => (V ((z.1,z.2.1),z.2.2)).fst) = L ∘ F := by
    funext z
    change (V ((z.1,z.2.1),z.2.2)).fst =
      (soundFibreEquiv.symm (soundFibreEquiv (V ((z.1,z.2.1),z.2.2)))).fst
    rw [soundFibreEquiv.symm_apply_apply]
  have hMap := profileSlabTimeSlice_map hT L hF j t
  have hSmooth := profileSlabTimeSlice_contDiff hT hF j t
  have he : W = fun x => q • orderedWordJet d (L ∘ profileSlabTimeSlice T F j t) x m := by
    funext x
    dsimp only [W,profileSlabTimeWordJet]
    rw [hRead,hMap]
  have hW : Continuous W := he.symm ▸ continuous_orderedWordJet_smul d q (L.contDiff.comp hSmooth) m
  have hNorm (x : Space × ℝ) : ‖W x‖ ≤ ‖U x‖ := by
    rw [he]
    change ‖q • orderedWordJet d (L ∘ profileSlabTimeSlice T F j t) x m‖ ≤
      ‖q • orderedWordJet d (profileSlabTimeSlice T F j t) x m‖
    rw [norm_smul,norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_orderedWordJet_map_le d L hSmooth m x).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) hL
  simpa only [one_mul] using memLp_and_lpNorm_le_of_pointwise_norm_le_mul hW.aestronglyMeasurable
    hU zero_le_one (fun x => (hNorm x).trans_eq (one_mul _).symm)

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray DerivativeWeight

/-- The selected first profile supplies the literal velocity used in the
closed acoustic source, on both of its original cylinder measures. -/
theorem FirstOuterPacketLeadingProfilesOn.velocityCylinderWords
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (h : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (q : ℝ) (j : ℕ) (t : Icc (0:ℝ) (S/μ)) (m : ℕ)
    {p : ℝ≥0∞} {ν : Measure (Space × ℝ)} :
    let d := transverseLabelAngleAxis
    let U := profileSlabTimeWordJet d q (profileSoundFibre (V 1)) j t m
    let W := profileSlabTimeWordJet d q (fun z => Angle.profile ℓ z.2.2 • a (z.1,z.2.1)) j t m
    MemLp U p ν → MemLp W p ν ∧ lpNorm W p ν ≤ lpNorm U p ν := by
  rcases h with ⟨_,_,_,_,hOne,hSmooth,_⟩
  have eq : (fun z : ℝ × (Space × ℝ) => (V 1 ((z.1,z.2.1),z.2.2)).fst) =
      fun z => Angle.profile ℓ z.2.2 • a (z.1,z.2.1) := by rw [hOne]
  have read := profileVelocityCylinder_memLp_le_of_sound ray.time_pos (V 1) hSmooth q j t m (p := p) (ν := ν)
  exact eq ▸ read

/-- The same cutoff amplitude vanishes outside the original label ball. -/
theorem FirstOuterPacketLeadingProfilesOn.amplitude_zero_outside
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (h : FirstOuterPacketLeadingProfilesOn ray c N a V) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    ∀ (t : Icc (0:ℝ) (S/μ)) y, y ∉ Metric.closedBall (0:Space) (ℓ/2) →
      a (t,ray.maps t y) = 0 := by
  rcases h with ⟨_,_,_,_,hOne,_,_,_,hSupport,_⟩
  have hProfile : ∃ θ, Angle.profile ℓ θ ≠ 0 := by
    by_contra! hz
    have hz' : Angle.profile ℓ = 0 := funext hz
    have hd := Angle.profile_slope_zero hℓ hℓ₁
    rw [hz'] at hd
    simp at hd
    exact hℓ.ne' hd.symm
  obtain ⟨θ,hθ⟩ := hProfile
  intro t y hy
  have hz := congrArg Prod.fst (hSupport t y hy θ).1
  rw [hOne] at hz
  exact (smul_eq_zero.mp hz).resolve_left hθ

end ChaplyginBlowup.Seed
