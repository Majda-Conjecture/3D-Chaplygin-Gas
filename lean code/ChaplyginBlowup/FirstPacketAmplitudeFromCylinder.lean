import ChaplyginBlowup.OuterSeedFirstPacketCylinderWords

/-! Recover the actual slow amplitude from the first angular derivative
at zero of its original first profile, on the same closed time slab. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

/-- A chosen spatial-angle word is an entry of the same physical array.
The sound-state norm is recovered through the original fibre map. -/
theorem closedProfileAngleWord_norm_le_cylinderArray
    {T : ℝ} (hT : 0 < T) (F : SoundProfile)
    (hF : ContDiffOn ℝ ∞ F ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (t : Icc (0:ℝ) T) (k j : ℕ) (l : List (Fin 3)) (q : ℝ) (y : Space × ℝ) :
    ‖q • closedProfileAngleWord t
      ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)) j F y‖ ≤
      ‖soundFibreEquiv.symm.toContinuousLinearMap‖ *
        ‖profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre F) k t (l.length+j) y‖ := by
  let inds := l.map Fin.castSucc++List.replicate j (Fin.last 3)
  have read : profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre F)
      k t inds.length y inds.get = q • soundFibreEquiv (closedProfileAngleWord t
        ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)) j F y) := by
    have words := closedProfile_angleFirst_eq_timeSliceWord hT
      (soundFibreEquiv.toContinuousLinearMap ∘ F) (l.map axis) k j t y.1 y.2
      (soundFibreEquiv.contDiff.comp_contDiffOn hF)
    have mapped := congrFun (closedProfileAngleWord_map hT soundFibreEquiv.toContinuousLinearMap hF t
      (((l.map axis).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)) j) y
    change q • orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ inds.get))
      (profileSlabTimeSlice T (profileSoundFibre F) k t) y = _
    rw [← List.map_ofFn,List.ofFn_get]
    simp only [inds,List.map_append,List.map_map,List.map_replicate,
      transverseLabelAngleAxis,Function.comp_def,Fin.lastCases_last,Fin.lastCases_castSucc]
    convert congrArg (q • ·) (words.symm.trans mapped) using 1
    all_goals simp only [List.map_map]; rfl
  have bound := soundFibreEquiv.symm.toContinuousLinearMap.le_opNorm
    (q • soundFibreEquiv (closedProfileAngleWord t
      ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)) j F y))
  simp only [← soundFibreEquiv.map_smul,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at bound
  rw [soundFibreEquiv.map_smul,← read] at bound
  have cap := bound.trans (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le
        (profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre F) k t inds.length y)
        inds.get) (norm_nonneg _))
  have len : inds.length = l.length+j := by
    simp only [inds,List.length_append,List.length_map,List.length_replicate]
  exact len ▸ cap

/-- The original angular slope at zero recovers every slow amplitude
word, including the closed one-sided time grades. -/
theorem FirstOuterRayPhysicalFlow.amplitude_closed_word_le_cylinderArray
    {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (profiles : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (t : Icc (0:ℝ) (S/μ)) (k : ℕ) (l : List (Fin 3)) (q : ℝ) (x : Space) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    ‖q • orderedDerivative (l.map axis)
      (fun y => orderedDerivativeWithin Ω (List.replicate k ((1,0):SpaceTime)) a (t,y)) x‖ ≤
      ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖ *
        ‖profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre (V 1))
          k t (l.length+1) (x,0)‖ := by
  intro Ω
  have smooth := profiles.2.2.2.2.2.1
  have cap := closedProfileAngleWord_norm_le_cylinderArray ray.time_pos (V 1) smooth t k 1 l q (x,0)
  have project := congrFun (closedProfileAngleWord_map ray.time_pos (fst ℝ Space ℝ) smooth t
    ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)) 1) (x,0)
  have read := closedProfileAngleWord_eq_profileMixedJet ray.time_pos smooth.fst t k 1 l (x,0)
  have scalar : ‖q • profileMixedJet (S/μ) (fun e => (V 1 e).fst) t k 1 l (x,0)‖ ≤
      ‖soundFibreEquiv.symm.toContinuousLinearMap‖ *
        ‖profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre (V 1))
          k t (l.length+1) (x,0)‖ := by
    rw [← read]
    change ‖q • closedProfileAngleWord t
      ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime))
        1 ((fst ℝ Space ℝ) ∘ V 1) (x,0)‖ ≤ _
    rw [project]
    exact (norm_fst_le (q • closedProfileAngleWord t
      ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)) 1 (V 1) (x,0))).trans cap
  rw [first_packet_physical_mixed_jet_eq hℓ hℓ₁ profiles,
    iteratedDeriv_one,Angle.profile_slope_zero hℓ hℓ₁] at scalar
  rw [smul_comm q,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)] at scalar
  simpa only [← mul_assoc,mul_inv_cancel₀ hℓ.ne',one_mul] using
    mul_le_mul_of_nonneg_left scalar hℓ.le

private theorem spacetime_linear_norm_le (A : SpaceTime →L[ℝ] Space) :
    ‖A‖ ≤ ‖A (1,0)‖+‖A.comp (inr ℝ ℝ Space)‖ := by
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro q
  have split : q = q.1 • ((1,0):SpaceTime)+(0,q.2) := by ext <;> simp
  have lin : A q = q.1 • A (1,0)+(A.comp (inr ℝ ℝ Space)) q.2 := by
    conv_lhs => rw [split,map_add,map_smul]
    rfl
  rw [lin,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_smul,mul_comm ‖q.1‖] using
      mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg (A (1,0)))
  · exact ((A.comp (inr ℝ ℝ Space)).le_opNorm q.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le q) (norm_nonneg _))

/-- Two spatial-angle grades and the first closed time grade control
the full slow spacetime derivative of the original amplitude. -/
theorem FirstOuterRayPhysicalFlow.closed_amplitude_derivative_le_of_cylinder
    {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (profiles : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (B : ℕ → ℝ)
    (jets : ∀ (t : Icc (0:ℝ) (S/μ)) k, k ≤ 1 → ∀ m y,
      ‖profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (V 1)) k t m y‖ ≤ B m) :
    ∀ z ∈ Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space),
      ‖fderivWithin ℝ a (Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)) z‖ ≤
        ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖*(B 1+3*B 2) := by
  intro z hz
  have word (k : ℕ) (hk : k ≤ 1) (l : List (Fin 3)) :
      ‖orderedDerivative (l.map axis) (fun y => orderedDerivativeWithin
        (Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space))
          (List.replicate k ((1,0):SpaceTime)) a (z.1,y)) z.2‖ ≤
        ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖*B (l.length+1) := by
    simpa only [one_smul] using
      (ray.amplitude_closed_word_le_cylinderArray hℓ hℓ₁ profiles ⟨z.1,hz.1⟩ k l 1 z.2).trans
        (mul_le_mul_of_nonneg_left (jets ⟨z.1,hz.1⟩ k hk (l.length+1) (z.2,0))
          (mul_nonneg hℓ.le (norm_nonneg _)))
  let D := fderivWithin ℝ a (Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)) z
  have time : ‖D (1,0)‖ ≤ ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖*B 1 := by
    simpa only [List.map_nil,orderedDerivative,List.replicate_one,orderedDerivativeWithin,
      List.length_nil,zero_add] using word 1 le_rfl []
  have space (i : Fin 3) : ‖D.comp (inr ℝ ℝ Space) (axis i)‖ ≤
      ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖*B 2 := by
    rw [← fderiv_spaceSlice (profiles.2.2.1.differentiableOn (by simp)) hz.1 z.2]
    simpa only [List.map_cons,List.map_nil,orderedDerivative,directional,List.replicate_zero,
      orderedDerivativeWithin,List.length_cons,List.length_nil,zero_add] using word 0 (by decide) [i]
  have spatial : ‖D.comp (inr ℝ ℝ Space)‖ ≤
      3*(ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖*B 2) := by
    exact (opNorm_le_sum_axis _).trans ((Finset.sum_le_sum (fun i _ => space i)).trans_eq (by simp))
  exact ((spacetime_linear_norm_le D).trans (add_le_add time spatial)).trans_eq (by ring)

/-- The amplitude is fixed by the physical ray, independently of the
chosen truncation and the auxiliary second profile. -/
theorem FirstOuterRayPhysicalFlow.leading_amplitude_eqOn
    {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {c c' : SpaceTime → ℝ} {N N' : ℕ} {a a' : SpaceTime → Space}
    {V V' : ℕ → SoundProfile}
    (profiles : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (profiles' : FirstOuterPacketLeadingProfilesOn ray c' N' a' V') :
    EqOn a a' (Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)) := by
  intro z hz
  by_cases hy : (ray.maps z.1).symm z.2 ∈ Metric.closedBall (0:Space) ℓ
  · simpa only [Homeomorph.apply_symm_apply] using
      (profiles.2.2.2.1 ⟨z.1,hz.1⟩ ⟨(ray.maps z.1).symm z.2,hy⟩).trans
        (profiles'.2.2.2.1 ⟨z.1,hz.1⟩ ⟨(ray.maps z.1).symm z.2,hy⟩).symm
  · have off : z.2 ∉ (ray.maps z.1 : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2) := by
      rintro ⟨y,hy',hxy⟩
      apply hy
      rw [← hxy,(ray.maps z.1).symm_apply_apply]
      exact Metric.closedBall_subset_closedBall (by linarith only [hℓ]) hy'
    have hK : 0 ≤ K := (norm_nonneg _).trans (ray.distortion ⟨z.1,hz.1⟩ (0:Space)).1
    exact ((ray.leading_amplitude_support hℓ hℓ₁ hK profiles ⟨z.1,hz.1⟩).1 z.2 off).trans
      ((ray.leading_amplitude_support hℓ hℓ₁ hK profiles' ⟨z.1,hz.1⟩).1 z.2 off).symm

end ChaplyginBlowup.Seed
