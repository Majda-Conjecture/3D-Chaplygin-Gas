import ChaplyginBlowup.SeedPreparedSlowTimeBounds
import ChaplyginBlowup.SoundVelocityTimeField
import ChaplyginBlowup.SoundPhysicalSmooth
import ChaplyginBlowup.FlowTransportedPhaseJoint
import ChaplyginBlowup.RayFirstAmplitudePaths
import ChaplyginBlowup.InitialPacket
import ChaplyginBlowup.RayAmplitudePathSmooth
import ChaplyginBlowup.ParticleMaterialReadout
import ChaplyginBlowup.RayNormalPathLength
import ChaplyginBlowup.RayNormalMaterialReadout
import ChaplyginBlowup.ParticleFlowOutsideSupport

/-! Construct the actual first packet on the prepared Chaplygin flow.
The cutoff is transported by the same inverse flow as the phase. The
amplitude evolves along its own label with the prescribed e₂ datum. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev Newtonian

/-- The physical normal of the prepared seed, with its actual one-sided
material equation and its comparison to the unperturbed normal. -/
structure SeedNormalGeometry (T : ℝ) (w : Flow) (X m : SpaceTime → Space) : Prop where
  initial : ∀ a, m (0,a) = axis 0
  material : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
    fderivWithin ℝ m (Icc (0:ℝ) T ×ˢ univ) z (1,w.v z.1 z.2) =
      -((fderiv ℝ (w.v z.1) z.2).adjoint (m z))
  lengthLaw : ∀ {B : ℝ}, 0 ≤ B →
    (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w.v t) x‖ ≤ B) →
    ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      Real.exp (-(B*z.1)) ≤ ‖m z‖ ∧ ‖m z‖ ≤ Real.exp (B*z.1)
  exterior : ∀ {R : ℝ}, (∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → w.v t x = 0) →
    ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → X (t,x) = x ∧ m (t,x) = axis 0

set_option maxHeartbeats 28000000 in
theorem exists_firstPacketPaths_with_normal_on_preparedBase {T : ℝ} (hT : 0 < T) {μ X₀ : ℝ}
    (hX₀ : 2 ≤ X₀) (w : Flow) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre)),
      (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
      (∀ (t : I) x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) →
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ F : I → (Space →ᵇ AcousticFibre),
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
      ∃ (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ)
        (m : SpaceTime → Space) (U : Space → Trace T Space),
        ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
        ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiff ℝ ∞ U ∧
        (∀ x, X (0,x) = x ∧ U x (leftEndpoint hT.le) = axis 1) ∧
        (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
        (∀ t x, φ (t,X (t,x)) = ⟪axis 0,x⟫_ℝ) ∧
        (∀ t ∈ I, X (t,0) = 0 ∧ φ (t,0) = 0 ∧
          fderivWithin ℝ φ S (t,0) (1,0) = 0) ∧
        (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
          fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
        SeedNormalGeometry T w X m ∧
        let χ (a : Space) := μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • a)
        let A (t : I) (x : Space) := χ (Y (t,x)) • U (Y (t,x)) t
        let E (z : SpaceTime) := A (projIcc 0 T hT.le z.1) z.2
        ContDiffOn ℝ ∞ E S ∧
        (∀ x θ, (Angle.profile (angularWidth X₀) θ) •
          A (leftEndpoint hT.le) x =
          initialComponent μ X₀ x θ • axis 1) ∧
        (∀ t : I, HasCompactSupport (A t) ∧ tsupport (A t) ⊆
          (fun x : Space => X (t,x)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
        (∀ (t : I) (a : Space),
          let z : SpaceTime := (t,X (t,a))
          let M := fderiv ℝ (fun x => w.v t x) z.2
          A t z.2 = χ a • U a t ∧ ⟪m z,A t z.2⟫_ℝ = 0 ∧
          HasDerivWithinAt (fun r => X (r,a)) (w.v t z.2) I t ∧
          HasDerivWithinAt (fun r => A (projIcc 0 T hT.le r) (X (r,a)))
            (amplitudeRhs M (m z) (A t z.2)) I t) ∧
        ∀ z ∈ S, fderivWithin ℝ E S z (1,w.v z.1 z.2) =
          amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (E z) := by
  intro I S Z hSym hState hSpace hTime
  let C := WithLp.sndL 2 ℝ ℝ Space
  obtain ⟨G,hGrep⟩ := exists_projected_smoothTimeField_of_acoustic_jets Z C hSpace
  let v (z : SpaceTime) := G.field (projIcc 0 T hT.le z.1) z.2
  have hv : ContDiffOn ℝ ∞ v S := by
    refine (C.contDiff.comp_contDiffOn (soundPhysical_jet_smoothOn hT.le Z hSpace hTime [])).congr ?_
    intro z _
    exact hGrep _ _
  have hvEq (t : I) : (fun x => v (t,x)) = w.v t := by
    funext x
    change G.field (projIcc 0 T hT.le t) x = w.v t x
    rw [projIcc_of_mem hT.le t.property,Subtype.coe_eta,hGrep]
    exact (hState t x).1.symm
  have hm₀ : axis (0:Fin 3) ≠ 0 := by
    intro he
    have h := congrArg (fun y : Space => y 0) he
    simp [axis] at h
  obtain ⟨X,Y,φ,m,P,L,N,hXs,hYs,hφs,hms,hL,hN,hP,hXY,hφ,hInit,hPhase,hFlow⟩ :=
    exists_smooth_flowTransportedPhase hT G hm₀ (0:Space) hv
  have hNe (z : SpaceTime) (hz : z ∈ S) : m z ≠ 0 := norm_pos_iff.mp
    ((mul_pos (norm_pos_iff.mpr hm₀) (Real.exp_pos _)).trans_le (hPhase z hz).2.1)
  have hNne (a : Space) (t : I) : N a t ≠ 0 := by
    rw [(hFlow a t).2.2.1]
    exact hNe (t,X (t,a)) ⟨t.property,mem_univ _⟩
  have hOrth (a : Space) : ⟪N a (leftEndpoint hT.le),axis 1⟫_ℝ = 0 := by
    rw [(hInit a).2,real_inner_comm,inner_axis]
    simp [axis]
  obtain ⟨U,hU,hU₀,_,hRay⟩ := exists_firstAmplitude_paths hT.le hL hN hNne
    (fun a t => (hFlow a t).2.2.2.2) (contDiff_const (c := axis 1)) hOrth
  have hFX : ContDiffOn ℝ ∞ (fun z : SpaceTime => (z.1,X z)) S :=
    contDiff_fst.contDiffOn.prodMk hXs
  have hMapX : MapsTo (fun z : SpaceTime => (z.1,X z)) S S := fun z hz =>
    ⟨hz.1,mem_univ _⟩
  have hMJ : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (L z.2) z.1) S := by
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
    have hMx : ContDiffOn ℝ ∞
        (fun z => (fderivWithin ℝ v S z).comp (inr ℝ ℝ Space)) S :=
      (hv.fderivWithin hS (m := ∞) (by simp)).clm_comp contDiffOn_const
    refine (hMx.comp hFX hMapX).congr ?_
    intro z hz
    let t : I := ⟨z.1,hz.1⟩
    have h := (hFlow z.2 t).2.1
    change L z.2 t = fderiv ℝ (fun x => v (z.1,x)) (X z) at h
    rw [fderiv_spaceSlice (hv.differentiableOn (by simp)) hz.1] at h
    change L z.2 (projIcc 0 T hT.le z.1) =
      (fderivWithin ℝ v S (z.1,X z)).comp (inr ℝ ℝ Space)
    rw [show projIcc 0 T hT.le z.1 = t from projIcc_of_mem hT.le hz.1]
    exact h
  have hNJ : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (N z.2) z.1) S := by
    refine (hms.comp hFX hMapX).congr ?_
    intro z hz
    let t : I := ⟨z.1,hz.1⟩
    change N z.2 (projIcc 0 T hT.le z.1) = m (z.1,X z)
    rw [show projIcc 0 T hT.le z.1 = t from projIcc_of_mem hT.le hz.1]
    exact (hFlow z.2 t).2.2.1
  have hUJ : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (U z.2) z.1) S :=
    amplitudePath_smoothOn hT hL hN hNne (contDiff_const (c := axis 1))
      (F := fun _ => 0) contDiff_const hU₀
      (fun a t => by simpa only [ContinuousMap.zero_apply,add_zero] using (hRay a t).2) hMJ hNJ
      (by simpa only [traceExtension,ContinuousMap.zero_apply] using
        (contDiffOn_const (c := (0:Space)) (s := S)))
  have hv₀c : Continuous (fun t : ℝ => v (t,0)) :=
    (G.field.continuous.comp continuous_projIcc).eval continuous_const
  have hv₀z : EqOn (fun t : ℝ => v (t,0)) (fun _ => (0:Space)) I := by
    apply Set.EqOn.of_subset_closure _ hv₀c.continuousOn continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico hT.ne])
    intro t ht
    have he : v (t,0) = w.v t 0 := congrFun (hvEq ⟨t,Ico_subset_Icc_self ht⟩) (0:Space)
    change v (t,0) = 0
    rw [he]
    have hb : w.v t 0 = -w.v t 0 := by simpa only [neg_zero] using (hSym t ht).1 0
    have hh : (2:ℝ) • w.v t 0 = 0 := by
      rw [two_smul]
      nth_rw 1 [hb]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  have hXc : ContinuousOn (fun t : ℝ => X (t,0)) I :=
    hXs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,mem_univ _⟩)
  have hLip (t : ℝ) : LipschitzWith ‖G.derivative.field‖₊ (fun x => v (t,x)) := by
    let r := projIcc 0 T hT.le t
    apply lipschitzWith_of_nnnorm_fderiv_le ((G.smooth r).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (G.field r : Space → Space) x‖ ≤ ‖G.derivative.field‖
    rw [← G.derivativeField_eq]
    exact ((G.derivative.field r).norm_coe_le_norm x).trans (G.derivative.field.norm_coe_le_norm r)
  have hXzero : EqOn (fun t : ℝ => X (t,0)) (fun _ => (0:Space)) I := by
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => (univ : Set Space))
      (v := fun t x => v (t,x)) (K := ‖G.derivative.field‖₊) (fun t _ => (hLip t).lipschitzOnWith) hXc
    · intro t ht
      exact ((hFlow 0 ⟨t,Ico_subset_Icc_self ht⟩).2.2.2.1).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · exact fun _ _ => mem_univ _
    · exact continuousOn_const
    · intro t ht
      have ht₀ : v (t,0) = 0 := hv₀z (Ico_subset_Icc_self ht)
      rw [ht₀]
      exact hasDerivWithinAt_const _ _ _
    · exact fun _ _ => mem_univ _
    · exact (hInit (0:Space)).1
  have hXW (t : ℝ) (ht : t ∈ I) (a : Space) :
      HasDerivWithinAt (fun s => X (s,a)) (w.v t (X (t,a))) I t := by
    let s : I := ⟨t,ht⟩
    have h := (hFlow a s).2.2.2.1
    change HasDerivWithinAt (fun r => X (r,a)) (v (t,X (t,a))) I t at h
    rw [show v (t,X (t,a)) = _ from congrFun (hvEq s) (X (t,a))] at h
    exact h
  have hGradRep : ∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 :=
    fun z hz => (hPhase z hz).1
  have hNormal : SeedNormalGeometry T w X m := by
    constructor
    · intro a
      have he := (hFlow a (leftEndpoint hT.le)).2.2.1
      change N a (leftEndpoint hT.le) = m (0,X (0,a)) at he
      rw [(hInit a).2,(hInit a).1] at he
      exact he.symm
    · exact normal_materialDerivative_of_particle hT N L (hms.of_le (by simp))
        (fun t _ x => ⟨Y (t,x),(hXY t x).2⟩) hXW
        (fun a t => (hFlow a t).2.2.1)
        (fun a t => by rw [(hFlow a t).2.1,hvEq t])
        (fun a t => (hFlow a t).2.2.2.2)
    · intro B hB hW z hz
      have hOne : ‖axis (0:Fin 3)‖ = 1 := by simp [axis,PiLp.norm_single]
      have hD : ‖G.derivative.field‖ ≤ B := by
        apply (ContinuousMap.norm_le _ hB).mpr
        intro t
        apply (BoundedContinuousFunction.norm_le hB).mpr
        intro x
        change ‖G.derivativeField t x‖ ≤ B
        rw [G.derivativeField_eq]
        have he : (G.field t : Space → Space) = w.v t := by
          funext y
          rw [hGrep]
          exact (hState t y).1.symm
        rw [he]
        exact hW t t.property x
      have hlo := (hPhase z hz).2.1
      rw [hOne,one_mul,neg_mul] at hlo
      refine ⟨(Real.exp_le_exp.mpr ?_).trans hlo,?_⟩
      · apply neg_le_neg
        exact mul_le_mul_of_nonneg_right hD hz.1.1
      · let a := Y z
        let t : I := ⟨z.1,hz.1⟩
        have hJ (s : I) : ‖L a s‖ ≤ B := by
          rw [(hFlow a s).2.1,hvEq s]
          exact hW s s.property _
        have hh := norm_closedParticle_normal_le hT.le (N a) (L a) hJ
          (fun s => (hFlow a s).2.2.2.2) t
        rw [(hInit a).2,hOne,one_mul,(hFlow a t).2.2.1] at hh
        change ‖m (z.1,X (z.1,a))‖ ≤ _ at hh
        simpa only [a,show X (z.1,Y z) = z.2 from (hXY z.1 z.2).2] using hh
    · intro R hOff t ht x hx
      have hBaseOff (s : ℝ) (hs : s ∈ I) (y : Space) (hy : R < ‖y‖) :
          v (s,y) = 0 := (congrFun (hvEq ⟨s,hs⟩) y).trans (hOff s hs y hy)
      have hLabel (s : ℝ) (a : Space) : φ (s,X (s,a)) = ⟪axis 0,a⟫_ℝ := by
        simpa only [sub_zero] using hφ s a
      have hOut := particleFlow_and_normal_eq_outside_support (axis 0)
        (fun s _ => hLip s) hXs (fun a => (hInit a).1) (fun s a => (hXY s a).1)
        (fun s hs a => (hFlow a ⟨s,hs⟩).2.2.2.1) hLabel hBaseOff t ht x hx
      exact ⟨hOut.1,(hGradRep (t,x) ⟨ht,mem_univ x⟩).trans hOut.2.2⟩
  refine ⟨X,Y,φ,m,U,hXs,hYs,hφs,hms,hU,
    fun x => ⟨(hInit x).1,hU₀ x⟩,hXY,?_,?_,?_,hNormal,?_⟩
  · intro t x
    simpa only [sub_zero] using hφ t x
  · intro t ht
    have hx := hXzero ht
    have hp := hφ t (0:Space)
    change X (t,0) = 0 at hx
    rw [hx,sub_zero,inner_zero_right] at hp
    have hD : fderivWithin ℝ φ S (t,0) (1,v (t,0)) = 0 := (hPhase (t,0) ⟨ht,mem_univ _⟩).2.2
    rw [show v (t,0) = 0 from hv₀z ht] at hD
    exact ⟨hx,hp,hD⟩
  · intro z hz
    have he : v z = w.v z.1 z.2 := congrFun (hvEq ⟨z.1,hz.1⟩) z.2
    exact ⟨(hPhase z hz).1,hNe z hz,he ▸ (hPhase z hz).2.2⟩
  · intro χ A E
    have hχ : ContDiff ℝ ∞ χ := by
      let L₀ : Space →L[ℝ] Space := X₀^1000 • ContinuousLinearMap.id ℝ Space
      have hCut : ContDiff ℝ ∞ (SpatialCutoff.χ₀ ∘ L₀) :=
        SpatialCutoff.cutoff_gevrey.smooth.comp L₀.contDiff
      exact (contDiff_const (c := μ*(X₀^10)⁻¹)).mul hCut
    have hYJ : ContDiffOn ℝ ∞ (fun z : SpaceTime => (z.1,Y z)) S :=
      contDiff_fst.contDiffOn.prodMk hYs
    have hMapY : MapsTo (fun z : SpaceTime => (z.1,Y z)) S S := fun z hz =>
      ⟨hz.1,mem_univ _⟩
    have hE : ContDiffOn ℝ ∞ E S := by
      refine ((hχ.comp_contDiffOn hYs).smul (hUJ.comp hYJ hMapY)).congr ?_
      rintro ⟨t,x⟩ hz
      let s := projIcc 0 T hT.le t
      have hs : (s:ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem hT.le hz.1)
      change χ (Y ((s:ℝ),x)) • U (Y ((s:ℝ),x)) s = χ (Y (t,x)) • U (Y (t,x)) s
      rw [hs]
    have hAt (t : I) (a : Space) : A t (X (t,a)) = χ a • U a t := by
      dsimp only [A]
      rw [(hXY t a).1]
    have hRead (t : I) (a : Space) :
        let z : SpaceTime := (t,X (t,a))
        let M := fderiv ℝ (w.v t) z.2
        A t z.2 = χ a • U a t ∧ ⟪m z,A t z.2⟫_ℝ = 0 ∧
        HasDerivWithinAt (fun r => X (r,a)) (w.v t z.2) I t ∧
        HasDerivWithinAt (fun r => A (projIcc 0 T hT.le r) (X (r,a)))
          (amplitudeRhs M (m z) (A t z.2)) I t := by
      intro z Mₓ
      have hNrep : N a t = m z := (hFlow a t).2.2.1
      have hMrep : L a t = Mₓ := by rw [(hFlow a t).2.1,hvEq t]
      have hV := (hFlow a t).2.2.2.1
      have hVel : v z = w.v t z.2 := congrFun (hvEq t) z.2
      refine ⟨hAt t a,?_,hVel ▸ hV,?_⟩
      · rw [hAt t a,real_inner_smul_right,← hNrep,(hRay a t).1,mul_zero]
      · have h := ((hRay a t).2.const_smul (χ a))
        have hRhs : (χ a) • amplitudeRhs (L a t) (N a t) (U a t) =
            amplitudeRhs Mₓ (m z) (A t z.2) := by
          rw [← hMrep,← hNrep,hAt]
          simp only [amplitudeRhs,map_smul,real_inner_smul_right,smul_add,smul_neg,smul_smul]
          congr 2
          ring
        rw [hRhs] at h
        apply h.congr_of_mem _ t.property
        intro s hs
        let u : I := ⟨s,hs⟩
        change A (projIcc 0 T hT.le s) (X (s,a)) = χ a • U a (projIcc 0 T hT.le s)
        rw [show projIcc 0 T hT.le s = u from projIcc_of_mem hT.le hs]
        exact hAt u a
    refine ⟨hE,?_,?_,?_,?_⟩
    · intro x θ
      have he := hAt (leftEndpoint hT.le) x
      change A (leftEndpoint hT.le) (X (0,x)) = χ x • U x (leftEndpoint hT.le) at he
      rw [(hInit x).1,hU₀] at he
      rw [he,smul_smul]
      congr 1
      simp only [χ,initialComponent,component]
      ring
    · intro t
      let K := Metric.closedBall (0:Space) ((X₀^1000)⁻¹/2)
      have hK : IsCompact K := isCompact_closedBall _ _
      have hSlice : Continuous (fun a : Space => X (t,a)) :=
        continuousOn_univ.mp (hXs.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x _ => ⟨t.property,mem_univ x⟩))
      let K' := (fun a : Space => X (t,a)) '' K
      have hK' : IsCompact K' := hK.image hSlice
      suffices hs : tsupport (A t) ⊆ K' from
        ⟨hK'.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
      apply closure_minimal _ hK'.isClosed
      intro x hx
      let y := Y (t,x)
      have hy : X (t,y) = x := (hXY t x).2
      by_contra hn
      have hO : y ∉ K := fun h => hn ⟨y,h,hy⟩
      have hyN : (X₀^1000)⁻¹/2 < ‖y‖ := lt_of_not_ge (by
        simpa only [K,Metric.mem_closedBall,dist_zero_right] using hO)
      have hPow : 0 < X₀^(1000:ℕ) := pow_pos (zero_lt_two.trans_le hX₀) _
      have hCut : SpatialCutoff.χ₀ (X₀^1000 • y) = 0 := by
        by_contra hf
        have hInside := Metric.mem_ball.mp (SpatialCutoff.cutoff_support (subset_closure hf))
        have hLarge : 1/2 < ‖X₀^1000 • y‖ := by
          rw [norm_smul,Real.norm_of_nonneg hPow.le]
          calc
            _ = (X₀^1000)*((X₀^1000)⁻¹/2) := by
              rw [← mul_div_assoc,mul_inv_cancel₀ hPow.ne']
            _ < _ := mul_lt_mul_of_pos_left hyN hPow
        exact hLarge.not_ge (by simpa only [dist_zero_right] using hInside.le)
      apply hx
      rw [← hy,hAt,show χ y = 0 by simp only [χ,hCut,mul_zero],zero_smul]
    · exact hRead
    · refine fderivWithin_material_of_particle_readout hT
        (X := X) (v := Function.uncurry w.v)
        (F := fun z => amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (E z))
        (hE.of_le (by simp)) (fun t _ x => ⟨Y (t,x),(hXY t x).2⟩) ?_ ?_
      · intro t ht a
        exact (hRead ⟨t,ht⟩ a).2.2.1
      · intro t ht a
        have h := (hRead ⟨t,ht⟩ a).2.2.2
        change HasDerivWithinAt (fun r => E (r,X (r,a)))
          (amplitudeRhs (fderiv ℝ (w.v t) (X (t,a))) (m (t,X (t,a)))
            (A ⟨t,ht⟩ (X (t,a)))) I t at h
        change HasDerivWithinAt (fun r => E (r,X (r,a)))
          (amplitudeRhs (fderiv ℝ (w.v t) (X (t,a))) (m (t,X (t,a)))
            (A (projIcc 0 T hT.le t) (X (t,a)))) I t
        rw [show projIcc 0 T hT.le t = (⟨t,ht⟩ : I) from projIcc_of_mem hT.le ht]
        exact h

set_option maxHeartbeats 24600000 in
theorem exists_firstPacketPaths_on_preparedBase {T : ℝ} (hT : 0 < T) {μ X₀ : ℝ}
    (hX₀ : 2 ≤ X₀) (w : Flow) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre)),
      (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
      (∀ (t : I) x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) →
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ F : I → (Space →ᵇ AcousticFibre),
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
      ∃ (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ)
        (m : SpaceTime → Space) (U : Space → Trace T Space),
        ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
        ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiff ℝ ∞ U ∧
        (∀ x, X (0,x) = x ∧ U x (leftEndpoint hT.le) = axis 1) ∧
        (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
        (∀ t x, φ (t,X (t,x)) = ⟪axis 0,x⟫_ℝ) ∧
        (∀ t ∈ I, X (t,0) = 0 ∧ φ (t,0) = 0 ∧
          fderivWithin ℝ φ S (t,0) (1,0) = 0) ∧
        (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
          fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
        let χ (a : Space) := μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • a)
        let A (t : I) (x : Space) := χ (Y (t,x)) • U (Y (t,x)) t
        let E (z : SpaceTime) := A (projIcc 0 T hT.le z.1) z.2
        ContDiffOn ℝ ∞ E S ∧
        (∀ x θ, (Angle.profile (angularWidth X₀) θ) •
          A (leftEndpoint hT.le) x =
          initialComponent μ X₀ x θ • axis 1) ∧
        (∀ t : I, HasCompactSupport (A t) ∧ tsupport (A t) ⊆
          (fun x : Space => X (t,x)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
        (∀ (t : I) (a : Space),
          let z : SpaceTime := (t,X (t,a))
          let M := fderiv ℝ (fun x => w.v t x) z.2
          A t z.2 = χ a • U a t ∧ ⟪m z,A t z.2⟫_ℝ = 0 ∧
          HasDerivWithinAt (fun r => X (r,a)) (w.v t z.2) I t ∧
          HasDerivWithinAt (fun r => A (projIcc 0 T hT.le r) (X (r,a)))
            (amplitudeRhs M (m z) (A t z.2)) I t) ∧
        ∀ z ∈ S, fderivWithin ℝ E S z (1,w.v z.1 z.2) =
          amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (E z) := by
  intro I S Z hSym hState hSpace hTime
  obtain ⟨X,Y,φ,m,U,hXs,hYs,hφs,hms,hU,hInit,hXY,hφX,hCenter,hGeo,_,hA,hData,hSupp,hPaths,hAD⟩ :=
    exists_firstPacketPaths_with_normal_on_preparedBase (μ := μ) hT hX₀ w Z hSym hState hSpace hTime
  exact ⟨X,Y,φ,m,U,hXs,hYs,hφs,hms,hU,hInit,hXY,hφX,hCenter,hGeo,hA,hData,hSupp,hPaths,hAD⟩

set_option maxHeartbeats 6000000 in
theorem exists_exactSeed_firstPacketPaths :
    ∃ τ₀ μ₀ : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧
      ∀ X₀ ≥ 2, ∀ {τ μ : ℝ} (hτ : 0 < τ), τ ≤ τ₀ →
        ∀ hμ : 0 < μ, μ ≤ μ₀ →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∃ (w : Flow) (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ)
          (m : SpaceTime → Space) (U : Space → Trace T Space),
          SolvesOn w T ∧ w.v 0 = μ • seedBaseField X₀ ∧ w.ρ 0 = (fun _ => 1) ∧
          ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
          ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiff ℝ ∞ U ∧
          (∀ x, X (0,x) = x ∧ U x (leftEndpoint (div_nonneg hτ.le hμ.le : 0 ≤ T)) = axis 1) ∧
          (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
          (∀ t x, φ (t,X (t,x)) = ⟪axis 0,x⟫_ℝ) ∧
          (∀ t ∈ I, X (t,0) = 0 ∧ φ (t,0) = 0 ∧
            fderivWithin ℝ φ S (t,0) (1,0) = 0) ∧
          (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
            fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
          let χ (a : Space) := μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • a)
          let A (t : I) (x : Space) := χ (Y (t,x)) • U (Y (t,x)) t
          (∀ x θ, (Angle.profile (angularWidth X₀) θ) •
            A (leftEndpoint (div_nonneg hτ.le hμ.le : 0 ≤ T)) x =
            initialComponent μ X₀ x θ • axis 1) ∧
          (∀ t : I, HasCompactSupport (A t) ∧ tsupport (A t) ⊆
            (fun x : Space => X (t,x)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
          ∀ (t : I) (a : Space),
            let z : SpaceTime := (t,X (t,a))
            let M := fderiv ℝ (fun x => w.v t x) z.2
            A t z.2 = χ a • U a t ∧ ⟪m z,A t z.2⟫_ℝ = 0 ∧
            HasDerivWithinAt (fun r => X (r,a)) (w.v t z.2) I t ∧
            HasDerivWithinAt (fun r => A (projIcc 0 T (div_nonneg hτ.le hμ.le) r) (X (r,a)))
              (amplitudeRhs M (m z) (A t z.2)) I t := by
  obtain ⟨τ₀,μ₀,r,M,A,B,hτ₀,hμ₀,hr,hM,hA,hB,hBase⟩ := exists_seedBasePreparedSlowTimeBounds 5 (by decide)
  refine ⟨τ₀,μ₀,hτ₀,hμ₀,?_⟩
  intro X₀ hX₀ τ μ hτ hτB hμ hμB T I S
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨w,Z,V,D,hw,hv₀,hρ₀,hSym,hOut,hSob,hState,hSize,hV,hD,hVw,hDw,hSpace,hVt,hTime,hG⟩ :=
    hBase X₀ hX₀ τ μ hτ hτB hμ hμB
  obtain ⟨X,Y,φ,m,U,hX,hY,hφ,hm,hU,hInit,hXY,hφX,hZero,hGeo,_,hData,hSupp,hODE,_⟩ :=
    exists_firstPacketPaths_on_preparedBase (μ := μ) hT hX₀ w Z hSym hState hSpace hTime
  exact ⟨w,X,Y,φ,m,U,hw,hv₀,hρ₀,hX,hY,hφ,hm,hU,hInit,hXY,hφX,hZero,hGeo,hData,hSupp,hODE⟩

end ChaplyginBlowup.Seed
