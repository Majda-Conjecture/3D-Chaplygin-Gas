import ChaplyginBlowup.SeedFirstRayPacket
import ChaplyginBlowup.SoundFirstProfileFamily

/-! The first transverse and longitudinal terms are constructed on the
same prepared nonlinear base. Converting the within-slab derivatives to
ordinary derivatives on the interior gives the first two cancellations. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic Ray Angle TimeSobolev

set_option maxHeartbeats 19200000 in
theorem exists_firstAcousticProfiles_with_flow_on_preparedBase {T : ℝ} (hT : 0 < T)
    {μ X₀ : ℝ} (hX₀ : 2 ≤ X₀) {N : ℕ} (hN : 1 < N) (w : Flow) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let f := Angle.profile (angularWidth X₀)
    ∀ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre)),
      (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
      (∀ (t : I) x, 0 < w.ρ t x) →
      (∀ (t : I) x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) →
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ F : I → (Space →ᵇ AcousticFibre),
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
      ∃ (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
        (V : ℕ → SoundProfile),
        ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
        (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
        (∀ t ∈ I, X (t,0) = 0 ∧ φ (t,0) = 0) ∧
        (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
          fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
        (∀ t : I, tsupport (fun x => a (t,x)) ⊆
          (fun y : Space => X (t,y)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
        (∀ z ∈ S, ⟪m z,a z⟫ = 0 ∧
          fderivWithin ℝ a S z (1,w.v z.1 z.2) =
            amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z)) ∧
        V 1 = (fun z => (f z.2 • a z.1,0)) ∧
        (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
        (∀ j ∈ ({1,2}:Set ℕ), ContDiffOn ℝ ∞ (V j) (S ×ˢ univ) ∧
          ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period ∧
            averageOf Angle.period (fun θ => V j (z,θ)) = 0) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), profileAngleDerivative (V 1) z =
          (deriv f z.2 • a z.1,0)) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), (V 2 z).fst =
          (normalizedPrimitive Angle.period f z.2 *
            (fderiv ℝ (fun y => (W y).snd) z.1 (0,a z.1)/(W z.1).snd-
              spatialDivergence a z.1)/‖m z.1‖^2) • m z.1) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), (V 2 z).snd =
          (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫/
            ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
        EqOn (soundProfileCoefficient N 0 W φ V) 0 (O ×ˢ univ) ∧
        EqOn (soundProfileCoefficient N 1 W φ V) 0 (O ×ˢ univ) ∧
        ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧ ContDiffOn ℝ ∞ W S ∧
        SeedNormalGeometry T w X m ∧ (∀ x, X (0,x) = x) ∧
        (∀ z ∈ S, φ z = ⟪axis 0,Y z⟫_ℝ) ∧
        (∀ x, a (0,x) = (μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1) ∧
        (∀ t ∈ I, ∀ y, HasDerivWithinAt (fun s => X (s,y)) (w.v t (X (t,y))) I t) := by
  intro I S O W f Z hSym hρ hState hSpace hTime
  obtain ⟨X,Y,φ,m,U,hX,hY,hφ,hm,hU,hInit,hXY,hφX,hCenter,hGeo,hNormal,hA,hData,hSupp,hPaths,hAD⟩ :=
    exists_firstPacketPaths_with_normal_on_preparedBase (μ := μ) hT hX₀ w Z hSym hState hSpace hTime
  let χ (y : Space) := μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • y)
  let A (t : I) (x : Space) := χ (Y (t,x)) • U (Y (t,x)) t
  let a (z : SpaceTime) := A (projIcc 0 T hT.le z.1) z.2
  have hAZ (t : I) (x : Space) : a (t,x) = A t x := by
    dsimp only [a]
    rw [projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  have hAC (z : SpaceTime) (hz : z ∈ S) : ⟪m z,a z⟫_ℝ = 0 := by
    let t : I := ⟨z.1,hz.1⟩
    have h := (hPaths t (Y z)).2.1
    change ⟪m (z.1,X (z.1,Y z)),A t (X (z.1,Y z))⟫_ℝ = 0 at h
    have he : X (z.1,Y z) = z.2 := (hXY z.1 z.2).2
    rw [he] at h
    exact (hAZ t z.2).symm ▸ h
  have hW : ContDiffOn ℝ ∞ W S := by
    let P := WithLp.fstL 2 ℝ ℝ Space
    let Q := WithLp.sndL 2 ℝ ℝ Space
    let b (z : SpaceTime) := Z [] (projIcc 0 T hT.le z.1) z.2
    have hB : ContDiffOn ℝ ∞ b S := soundPhysical_jet_smoothOn hT.le Z hSpace hTime []
    refine ((Q.contDiff.comp_contDiffOn hB).prodMk
      ((contDiffOn_const (c := (1:ℝ))).add (P.contDiff.comp_contDiffOn hB))).congr ?_
    intro z hz
    let t : I := ⟨z.1,hz.1⟩
    change W z = (Q (b z),1+P (b z))
    have he : b z = Z [] t z.2 := by
      dsimp only [b]
      rw [show projIcc 0 T hT.le z.1 = t from projIcc_of_mem hT.le hz.1]
    rw [he]
    exact Prod.ext (hState t z.2).1 (hState t z.2).2
  have hfν : 0 < angularWidth X₀ := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hX₀) _)
  have hfν₁ : angularWidth X₀ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX₀))
  have hf : ContDiff ℝ ∞ f := Angle.profile_smooth hfν hfν₁
  have hfP : Function.Periodic f Angle.period := Angle.profile_periodic hfν hfν₁
  have hf₀ : averageOf Angle.period f = 0 := by
    have h := hfP.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi+Angle.period = Real.pi by dsimp [Angle.period]; ring] at h
    change (∫ t in 0..Angle.period, f t) = ∫ t in -Real.pi..Real.pi, f t at h
    rw [averageOf,h,show (∫ t in -Real.pi..Real.pi,f t) = 0 from
      Angle.profile_mean_zero (angularWidth X₀),smul_zero]
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hDerivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : SpaceTime → F) {z : SpaceTime} (hz : z ∈ O) :
        fderivWithin ℝ g S z = fderiv ℝ g z :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hz) hOS)
  have hm' : EqOn m (spatialGradient φ) O := by
    rintro ⟨t,x⟩ hz
    exact (hGeo (t,x) (hOS hz)).1.trans
      (spatialGradient_slice ((hφ.mono hOS).contDiffAt (hO.mem_nhds hz) |>.differentiableAt (by simp))).symm
  have hNz (z : SpaceTime) (hz : z ∈ S) : (W z).snd ≠ 0 ∧ m z ≠ 0 :=
    ⟨inv_ne_zero (hρ ⟨z.1,hz.1⟩ z.2).ne', (hGeo z hz).2.1⟩
  have hPhase (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative (fun y => (W y).fst) φ z = 0 ∧ ⟪m z,a z⟫_ℝ = 0 := by
    refine ⟨?_,hAC z (hOS hz)⟩
    have h := (hGeo z (hOS hz)).2.2
    rw [hDerivative φ hz] at h
    exact h
  have hAmp (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative (fun y => (W y).fst) a z =
        amplitudeRhs (velocityJacobian (fun y => (W y).fst) z) (m z) (a z) := by
    have h := hAD z (hOS hz)
    change fderivWithin ℝ a S z (1,w.v z.1 z.2) = _ at h
    rw [hDerivative a hz] at h
    exact h
  obtain ⟨V,hV₁,hV₁s,hV₂s,hPer,hAngle,hVector,hScalar,hZero,hOne⟩ :=
    exists_firstSoundProfileFamily_on_closedSlab (Z := W) (φ := φ) (m := m) (a := a)
      hT Angle.period_pos hN hf hfP hf₀ hW hφ hm hA hm' hNz hPhase hAmp
  refine ⟨X,Y,φ,m,a,V,hφ,hm,hA,hXY,fun t ht => ⟨(hCenter t ht).1,(hCenter t ht).2.1⟩,
    hGeo,?_,fun z hz => ⟨hAC z hz,hAD z hz⟩,hV₁,?_,?_,hAngle,hVector,hScalar,hZero,hOne,hX,hY,hW,hNormal,(fun x => (hInit x).1),?_,?_,?_⟩
  · intro t
    simp_rw [hAZ t]
    exact (hSupp t).2
  · intro x θ
    rw [hV₁]
    have ht : a (0,x) = A (leftEndpoint hT.le) x := hAZ (leftEndpoint hT.le) x
    change (f θ • a (0,x),(0:ℝ)) = _
    rw [ht,hData]
  · intro j hj
    refine ⟨?_,fun z hz => hPer z hz j hj⟩
    rcases show j = 1 ∨ j = 2 by simpa only [mem_insert_iff,mem_singleton_iff] using hj with rfl | rfl
    · exact hV₁s
    · exact hV₂s
  · intro z _
    have h := hφX z.1 (Y z)
    rw [(hXY z.1 z.2).2] at h
    exact h
  · intro x
    have h := hAZ (leftEndpoint hT.le) x
    change a (0,x) = χ (Y (0,x)) • U (Y (0,x)) (leftEndpoint hT.le) at h
    have hY₀ : Y (0,x) = x := by
      have hl := (hXY 0 x).1
      rw [(hInit x).1] at hl
      exact hl
    rw [h,hY₀,(hInit x).2]
  · intro t ht y
    exact (hPaths ⟨t,ht⟩ y).2.2.1

set_option maxHeartbeats 19200000 in
theorem exists_firstAcousticProfiles_with_geometry_on_preparedBase {T : ℝ} (hT : 0 < T)
    {μ X₀ : ℝ} (hX₀ : 2 ≤ X₀) {N : ℕ} (hN : 1 < N) (w : Flow) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let f := Angle.profile (angularWidth X₀)
    ∀ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre)),
      (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
      (∀ (t : I) x, 0 < w.ρ t x) →
      (∀ (t : I) x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) →
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ F : I → (Space →ᵇ AcousticFibre),
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
      ∃ (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
        (V : ℕ → SoundProfile),
        ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
        (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
        (∀ t ∈ I, X (t,0) = 0 ∧ φ (t,0) = 0) ∧
        (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
          fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
        (∀ t : I, tsupport (fun x => a (t,x)) ⊆
          (fun y : Space => X (t,y)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
        (∀ z ∈ S, ⟪m z,a z⟫ = 0 ∧
          fderivWithin ℝ a S z (1,w.v z.1 z.2) =
            amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z)) ∧
        V 1 = (fun z => (f z.2 • a z.1,0)) ∧
        (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
        (∀ j ∈ ({1,2}:Set ℕ), ContDiffOn ℝ ∞ (V j) (S ×ˢ univ) ∧
          ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period ∧
            averageOf Angle.period (fun θ => V j (z,θ)) = 0) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), profileAngleDerivative (V 1) z =
          (deriv f z.2 • a z.1,0)) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), (V 2 z).fst =
          (normalizedPrimitive Angle.period f z.2 *
            (fderiv ℝ (fun y => (W y).snd) z.1 (0,a z.1)/(W z.1).snd-
              spatialDivergence a z.1)/‖m z.1‖^2) • m z.1) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), (V 2 z).snd =
          (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫/
            ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
        EqOn (soundProfileCoefficient N 0 W φ V) 0 (O ×ˢ univ) ∧
        EqOn (soundProfileCoefficient N 1 W φ V) 0 (O ×ˢ univ) ∧
        ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧ ContDiffOn ℝ ∞ W S ∧
        SeedNormalGeometry T w X m ∧ (∀ x, X (0,x) = x) ∧
        (∀ z ∈ S, φ z = ⟪axis 0,Y z⟫_ℝ) ∧
        (∀ x, a (0,x) = (μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1) := by
  intro I S O W f Z hSym hρ hState hSpace hTime
  obtain ⟨X,Y,φ,m,a,V,hφ,hm,ha,hXY,hCenter,hGeo,hSupp,hAmp,hV₁,hData,hPer,hAng,hVec,hSound,
    hZero,hOne,hX,hY,hW,hNormal,hXinit,hφY,hInit,_⟩ :=
    exists_firstAcousticProfiles_with_flow_on_preparedBase (μ := μ) hT hX₀ hN
      w Z hSym hρ hState hSpace hTime
  exact ⟨X,Y,φ,m,a,V,hφ,hm,ha,hXY,hCenter,hGeo,hSupp,hAmp,hV₁,hData,hPer,hAng,hVec,hSound,
    hZero,hOne,hX,hY,hW,hNormal,hXinit,hφY,hInit⟩

set_option maxHeartbeats 19200000 in
theorem exists_firstAcousticProfiles_on_preparedBase {T : ℝ} (hT : 0 < T)
    {μ X₀ : ℝ} (hX₀ : 2 ≤ X₀) {N : ℕ} (hN : 1 < N) (w : Flow) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let f := Angle.profile (angularWidth X₀)
    ∀ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre)),
      (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
      (∀ (t : I) x, 0 < w.ρ t x) →
      (∀ (t : I) x, w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst) →
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ F : I → (Space →ᵇ AcousticFibre),
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
      ∃ (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
        (V : ℕ → SoundProfile),
        ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
        (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
        (∀ t ∈ I, X (t,0) = 0 ∧ φ (t,0) = 0) ∧
        (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
          fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
        (∀ t : I, tsupport (fun x => a (t,x)) ⊆
          (fun y : Space => X (t,y)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
        (∀ z ∈ S, ⟪m z,a z⟫ = 0 ∧
          fderivWithin ℝ a S z (1,w.v z.1 z.2) =
            amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z)) ∧
        V 1 = (fun z => (f z.2 • a z.1,0)) ∧
        (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
        (∀ j ∈ ({1,2}:Set ℕ), ContDiffOn ℝ ∞ (V j) (S ×ˢ univ) ∧
          ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period ∧
            averageOf Angle.period (fun θ => V j (z,θ)) = 0) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), profileAngleDerivative (V 1) z =
          (deriv f z.2 • a z.1,0)) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), (V 2 z).fst =
          (normalizedPrimitive Angle.period f z.2 *
            (fderiv ℝ (fun y => (W y).snd) z.1 (0,a z.1)/(W z.1).snd-
              spatialDivergence a z.1)/‖m z.1‖^2) • m z.1) ∧
        (∀ z ∈ O ×ˢ (univ : Set ℝ), (V 2 z).snd =
          (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫/
            ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
        EqOn (soundProfileCoefficient N 0 W φ V) 0 (O ×ˢ univ) ∧
        EqOn (soundProfileCoefficient N 1 W φ V) 0 (O ×ˢ univ) := by
  intro I S O W f Z hSym hρ hState hSpace hTime
  obtain ⟨X,Y,φ,m,a,V,hφ,hm,ha,hXY,hCenter,hGeo,hSupp,hAmp,hV₁,hData,hPer,hAng,hVec,hSound,hZero,hOne,_⟩ :=
    exists_firstAcousticProfiles_with_geometry_on_preparedBase (μ := μ) hT hX₀ hN
      w Z hSym hρ hState hSpace hTime
  exact ⟨X,Y,φ,m,a,V,hφ,hm,ha,hXY,hCenter,hGeo,hSupp,hAmp,hV₁,hData,hPer,hAng,hVec,hSound,hZero,hOne⟩

end ChaplyginBlowup.Seed
