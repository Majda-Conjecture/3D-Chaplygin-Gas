import ChaplyginBlowup.ClosedBackgroundSpatialCaps
import ChaplyginBlowup.ReanchoredFiniteParticleFlow
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths

/-! The original closed Sobolev velocity supplies the actual initialized
particle flow and its joint two derivatives on a neighborhood of the slab. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 19000000 in
/-- Extending the closed time paths and reanchoring at time zero gives the
particle flow for the original velocity, with the same closed-slab values. -/
theorem exists_locally_bounded_particle_flow_of_closedSobolev_velocity {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (v : SpaceTime → Space) (U V W : List Space → Trace T SpatialL2)
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hV : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t))
    (hW : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hv : ∀ t : Icc (0:ℝ) T, Continuous (fun x => v (t,x)))
    (hRep : ∀ t : Icc (0:ℝ) T, (U [] t : Space → Space) =ᵐ[volume] fun x => v (t,x)) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let O := Ioo (-η) (T+η) ×ˢ (univ : Set Space)
    ∃ (vExt : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space),
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      ContDiff ℝ 2 vExt ∧ (∀ t, ContDiff ℝ ∞ (fun x => vExt (t,x))) ∧
      (∀ a b : ℝ, ∃ M K : ℝ≥0, ∀ t ∈ Icc a b, ∀ x,
        ‖vExt (t,x)‖ ≤ M ∧ ‖fderiv ℝ (fun y => vExt (t,y)) x‖ ≤ K) ∧ EqOn vExt v S ∧ Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ 2 X O ∧
      (∀ x, X (0,x) = x) ∧ EqOn (directional (1,0) X) (vExt ∘ flowLift X) O ∧
      (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ)) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x))) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => Y (t,x))) := by
  intro S O
  obtain ⟨F,G,H,hFG,hRate,hSlices,hJoint,hWord⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  let vExt (z : SpaceTime) := F [] z.1 z.2
  have hExt : ContDiff ℝ 2 vExt := hJoint []
  have hExtEq : EqOn vExt v S := by
    intro z hz
    let t : Icc (0:ℝ) T := ⟨z.1,hz.1⟩
    exact congrFun (Measure.eq_of_ae_eq ((hFG [] t).1.symm.trans (hRep t))
      (F [] t).continuous (hv t)) z.2
  let L := T+2*η
  have hL : 0 < L := by dsimp only [L]; linarith
  let I := Icc (0:ℝ) L
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Sbig := I ×ˢ (univ : Set Space)
  let b (z : SpaceTime) := vExt (z.1-η,z.2)
  have hb : ContDiff ℝ 2 b := hExt.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hbs (t : I) : ContDiff ℝ ∞ (fun x => b (t,x)) := (hSlices [] (t-η)).1
  have hWords (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => b (t,x)) := by
    intro w _
    refine ⟨fun t => F w (t-η),?_,?_⟩
    · have hFc : Continuous (F w) := continuous_iff_continuousAt.mpr fun t => ((hRate w t).1).continuousAt
      exact hFc.comp (continuous_subtype_val.sub continuous_const)
    · intro t x
      exact congrFun (hWord w (t-η)) x
  have hDerWords := (hWords 1).fderiv hbs
  obtain ⟨D,hD,hDrep⟩ := hDerWords [] (by simp)
  obtain ⟨K₀,hK₀⟩ := (isCompact_range hD.norm).bddAbove
  let K : ℝ≥0 := ⟨max K₀ 0,le_max_right K₀ 0⟩
  have hGrad (t : I) (x : Space) : ‖velocityJacobian b (t,x)‖ ≤ (K:ℝ) := by
    have he : D t x = velocityJacobian b (t,x) := hDrep t x
    rw [← he]
    have hK : ‖D t‖ ≤ (K:ℝ) := (hK₀ ⟨t,rfl⟩).trans (le_max_left K₀ 0)
    exact ((D t).norm_coe_le_norm x).trans hK
  let bClamp (s : ℝ) (x : Space) := b (projIcc 0 L hL.le s,x)
  have hBc : Continuous (Function.uncurry bClamp) := hb.continuous.comp
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  have hLip (s : ℝ) : LipschitzWith K (bClamp s) := by
    let t := projIcc 0 L hL.le s
    apply lipschitzWith_of_nnnorm_fderiv_le ((hbs t).differentiable (by simp))
    exact fun x => NNReal.coe_le_coe.mp (hGrad t x)
  obtain ⟨P,hPzero,hPder,_,_,_⟩ := exists_particleFlow hBc hLip
  let X₀ (z : SpaceTime) := P z.1 0 z.2
  have hODE₀ (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun s => X₀ (s,x)) (b (t,X₀ (t,x))) I t := by
    simpa only [bClamp,projIcc_of_mem hL.le ht,X₀] using (hPder t 0 x).hasDerivWithinAt (s := I)
  obtain ⟨A,_,_,hAv,_,_⟩ := exists_particle_paths_of_closed_flow (X := X₀) (v := b) hL.le K.coe_nonneg
    hODE₀ (hPzero 0) hbs hWords hGrad
  let s : I := ⟨η, hη.le,by dsimp only [L]; linarith⟩
  have hA₁ : ContDiffOn ℝ 1 (fun z : SpaceTime => A.field (projIcc 0 L hL.le z.1) z.2) Sbig := by
    apply (hb.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffOn.congr
    intro z hz
    rw [projIcc_of_mem hL.le hz.1]
    exact hAv ⟨z.1,hz.1⟩ z.2
  obtain ⟨ΦL,hXL,hYL,hLzero,hLder,hLtwo,hLX,hLY⟩ := exists_contDiffTwo_particleFlow_with_anchor hL A s hA₁
  let Φ (t : ℝ) := ΦL (t+η)
  let X (z : SpaceTime) := Φ z.1 z.2
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  let shift (z : SpaceTime) := (z.1+η,z.2)
  have hShift : ContDiff ℝ 2 shift := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hMap : MapsTo shift O Sbig := fun z hz => by
    have ht : z.1 ∈ Ioo (-η) (T+η) := hz.1
    exact ⟨⟨by linarith only [ht.1],by dsimp only [L]; linarith only [ht.2]⟩,mem_univ _⟩
  have hSO : S ⊆ O := fun z hz => ⟨⟨by linarith only [hη,hz.1.1],by linarith only [hη,hz.1.2]⟩,hz.2⟩
  have hX : ContDiffOn ℝ 2 X O := hLtwo.comp hShift.contDiffOn hMap
  have hDO (t : ℝ) (ht : t ∈ Ioo (-η) (T+η)) (x : Space) :
      HasDerivAt (fun r => X (r,x)) (vExt (t,X (t,x))) t := by
    have h := (hLder (t+η) x).scomp t ((hasDerivAt_id' t).add_const η)
    have hm : t+η ∈ I := (hMap (show (t,x) ∈ O from ⟨ht,mem_univ _⟩)).1
    have he := hAv ⟨t+η,hm⟩ (X (t,x))
    simpa only [X,Φ,Function.comp_def,one_smul,projIcc_of_mem hL.le hm,he,b,vExt,add_sub_cancel_right] using h
  have hEq : EqOn (directional (1,0) X) (vExt ∘ flowLift X) O := by
    have hOpen : IsOpen O := isOpen_Ioo.prod isOpen_univ
    intro z hz
    have hd := hasDerivAt_timeSlice ((hX.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by norm_num))
    exact hd.unique (hDO z.1 hz.1 z.2)
  have hCaps := exists_compact_time_spatial_caps F
    (fun l => continuous_iff_continuousAt.mpr fun t => ((hRate l t).1).continuousAt) hWord
  refine ⟨vExt,Φ,hExt,fun t => (hSlices [] t).1,hCaps,hExtEq,hXL.comp hShift.continuous,hYL.comp hShift.continuous,hX,?_,hEq,?_,?_,?_⟩
  · intro x
    change ΦL (0+η) x = x
    rw [zero_add]
    exact hLzero x
  · intro t x
    have ht := (hSO (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ _⟩)).1
    have hx := (hDO t ht x).hasDerivWithinAt (s := Icc 0 T)
    rw [hExtEq (show ((t:ℝ),X (t,x)) ∈ S from ⟨t.property,mem_univ _⟩)] at hx
    exact hx
  · intro t
    exact hLX ⟨t+η,(hMap (hSO (show ((t:ℝ),(0:Space)) ∈ S from ⟨t.property,mem_univ _⟩))).1⟩
  · intro t
    exact hLY ⟨t+η,(hMap (hSO (show ((t:ℝ),(0:Space)) ∈ S from ⟨t.property,mem_univ _⟩))).1⟩

set_option maxHeartbeats 19000000 in
/-- Extending the closed time paths and reanchoring at time zero gives the
particle flow for the original velocity, with the same closed-slab values. -/
theorem exists_finite_particle_flow_of_closedSobolev_velocity {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (v : SpaceTime → Space) (U V W : List Space → Trace T SpatialL2)
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hV : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t))
    (hW : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hv : ∀ t : Icc (0:ℝ) T, Continuous (fun x => v (t,x)))
    (hRep : ∀ t : Icc (0:ℝ) T, (U [] t : Space → Space) =ᵐ[volume] fun x => v (t,x)) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let O := Ioo (-η) (T+η) ×ˢ (univ : Set Space)
    ∃ (vExt : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space),
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      ContDiff ℝ 2 vExt ∧ EqOn vExt v S ∧ Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ 2 X O ∧
      (∀ x, X (0,x) = x) ∧ EqOn (directional (1,0) X) (vExt ∘ flowLift X) O ∧
      (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ)) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x))) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => Y (t,x))) := by
  intro S O
  obtain ⟨V,Φ,hJ,_,_,h⟩ := exists_locally_bounded_particle_flow_of_closedSobolev_velocity hT hη v U V W
    hU hV hW hUV hVW hv hRep
  exact ⟨V,Φ,hJ,h⟩

end ChaplyginBlowup.Acoustic
