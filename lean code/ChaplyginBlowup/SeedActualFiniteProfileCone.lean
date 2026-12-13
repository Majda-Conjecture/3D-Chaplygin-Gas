import ChaplyginBlowup.SeedAmplitudeFromPreparedProfiles
import ChaplyginBlowup.SeedParticleFlowDisplacement
import ChaplyginBlowup.SeedFiniteProfileFamilyOnPreparedSlab
import ChaplyginBlowup.SeedFirstProfileSupport
import ChaplyginBlowup.SeedSecondProfileInitialSound
import ChaplyginBlowup.SoundPreparedTraceZeroResidual

/-! The actual finite seed expansion uses the single prepared flow,
phase and first two profiles on the manuscript's slow-time slab. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray TimeSobolev

def PreparedFiniteSeedHistory (X₀ τ μ speed A Q At Qt Bn Rn P rad H Ht : ℝ) (N : ℕ) (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
    (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space) : Prop :=
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let f := Angle.profile (angularWidth X₀)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    (∃ initial : ℕ → SoundProfile, initial 1 = (fun z => (f z.2 • a z.1,0)) ∧ initial 2 = P₂ ∧
      FiniteProfileConstruction T Angle.period W m initial N V) ∧
    (∀ z ∈ Ω, (P₂ z).fst =
      (normalizedPrimitive Angle.period f z.2 *
        (fderiv ℝ (fun y => (W (z.1.1,y)).snd) z.1.2 (a z.1)/(W z.1).snd -
          spatialDivergence a z.1)/‖m z.1‖^2) • m z.1) ∧
    (∃ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre))
        (U D : List (Fin 3) → Trace T (HilbertSpatialL2 AcousticFibre)),
      (∀ (t : I) x, soundFibreEquiv (W (t,x)) = soundRest+Z [] t x) ∧
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
      (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[MeasureTheory.volume] Z l t) ∧
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[MeasureTheory.volume]
        fun x => soundPhysicalRHS l (fun j => Z j t x)) ∧
      (∀ (t : I) x, w.ρ t x ∈ Icc (1/2:ℝ) (3/2)) ∧
      (∀ l, ∃ F : I → Space →ᵇ AcousticFibre,
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ (t : I) (hT₀ : 0 ≤ T), HasDerivWithinAt (traceExtension hT₀ (Z l)) (F t) I t) ∧
      (∀ (t : I) k, gevreyPartialNorm 5 k rad (fun l => U l t) ≤ H*μ ∧
        gevreyPartialNorm 5 k rad (fun l => D l t) ≤ Ht*μ^2)) ∧
    SolvesOn w T ∧ w.v 0 = μ • seedBaseField X₀ ∧ w.ρ 0 = (fun _ => 1) ∧
    ContDiffOn ℝ ∞ W S ∧ ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
    EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S ∧
    (∀ t ∈ I, ∀ x : Space, 2+T < ‖x‖ → W (t,x) = (0,1)) ∧
    (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
      fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
    (∀ x, φ (0,x) = x 0) ∧ (∀ t ∈ I, φ (t,0) = 0) ∧
    ContDiffOn ℝ ∞ P₂ Ω ∧
    (∀ z ∈ Ω, (P₂ z).snd =
      (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫_ℝ/
        ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
    (∀ z θ, (V 2 (z,θ)).snd-(P₂ (z,θ)).snd = (V 2 (z,0)).snd-(P₂ (z,0)).snd) ∧
    V 1 = (fun z => (f z.2 • a z.1,0)) ∧
    (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
    (∀ x θ, (V 2 ((0,x),θ)).snd =
      (2*μ^2*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x))*normalizedPrimitive Angle.period f θ) ∧
    (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) ∧
    (∀ t : I, SpatialGevreySup (fun x => m (t,x)) Bn Rn ∧
      SpatialGevreyL2 (fun x => a (t,x)) (A*μ) (Q*X₀^1000) ∧
      SpatialGevreyL2 (fun x => fderivWithin ℝ a S (t,x) (1,0)) ((At*X₀^1000)*μ^2) (Qt*X₀^1000)) ∧
    K = Metric.closedBall (0:Space) (2+speed*T) ∧
    (∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x, 2+speed*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) ∧
    IsCompact K ∧
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period) ∧
      ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
    ∀ j < N, EqOn (soundProfileCoefficient N j W φ V) 0 (O ×ˢ univ)

/-! Keep the ray equation and both particle maps chosen in the construction, on the same finite history. -/
set_option maxHeartbeats 9500000 in
theorem exists_preparedFiniteSeedHistory_with_ray :
    ∃ τ₀ μ₀ speed A Q At Qt Bn Rn P rad H Ht : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧
      0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ Bn ∧ 0 < Rn ∧ 1 ≤ P ∧ 0 < rad ∧ 0 < H ∧ 0 < Ht ∧
      ∀ X₀ ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
        ∀ (N : ℕ), 2 ≤ N →
        ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
          PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt Bn Rn P rad H Ht N w φ m a P₂ V K ∧
          ∃ X Y : SpaceTime → Space,
            let T := τ/μ
            let I := Icc (0:ℝ) T
            let S := I ×ˢ (univ : Set Space)
            ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
            (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧
            (∀ x, X (0,x) = x) ∧ (∀ t ∈ I, X (t,0) = 0) ∧
            (∀ t ∈ I, ∀ y, HasDerivWithinAt (fun s => X (s,y)) (w.v t (X (t,y))) I t) ∧
            (∀ z ∈ S, φ z = ⟪axis 0,Y z⟫_ℝ) ∧ SeedNormalGeometry T w X m ∧
            (∀ z ∈ S, ⟪m z,a z⟫_ℝ = 0 ∧ fderivWithin ℝ a S z (1,w.v z.1 z.2) =
              amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z)) ∧
            (∀ t : I, tsupport (fun x => a (t,x)) ⊆
              (fun y : Space => X (t,y)) '' Metric.closedBall 0 (((X₀^1000)⁻¹)/2)) ∧
            (∀ x, a (0,x) = (μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1) ∧
            (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) := by
  obtain ⟨τ₀,μ₀,r,M,A,B,hτ₀,hμ₀,hr,hM,hA,hB,hBase⟩ := exists_seedBasePreparedSlowTimeBounds 5 (by decide)
  let speed := B*μ₀+2
  have hs₂ : 2 ≤ speed := le_add_of_nonneg_left (mul_nonneg hB.le hμ₀.le)
  have hs₀ : 0 ≤ speed := (by norm_num : (0:ℝ) ≤ 2).trans hs₂
  obtain ⟨Aa,Qa,At,Qt,Bn,Rn,P,hAa,hQa,hAt,hQt,hBn,hRn,hP,hRay⟩ :=
    exists_seedFirstAmplitude_bounds_of_preparedProfiles 5 hτ₀.le hr hM hA
  refine ⟨τ₀,μ₀,speed,Aa,Qa,At,Qt,Bn,Rn,P,r,M,A,hτ₀,hμ₀,hs₂,hAa,hQa,hAt,hQt,hBn,hRn,hP,hr,hM,hA,?_⟩
  intro X₀ hX₀ τ μ hτ hτB hμ hμB N hN
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let f := Angle.profile (angularWidth X₀)
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨w,Z,G,D,hw,hv₀,hρ₀,hSym,hWout,_,hRead,hSize,hG,hD,_,_,hSpace,_,hTime,hBd⟩ :=
    hBase X₀ hX₀ τ μ hτ hτB hμ hμB
  have hρ (t : I) (x : Space) : 0 < w.ρ t x :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hSize t x).2.1
  obtain ⟨X,Y,φ,m,a,V₀,hφ,hm,ha,hXY,hCenter,hGeo,hSupport,hAmp,hV₀,hInit,hV,
      hAng,hVec,hSc,hZero,hOne,hX,hY,hW,hGeom,hXinit,hφX,ha₀,hXdot⟩ :=
    exists_firstAcousticProfiles_with_flow_on_preparedBase (μ := μ) hT hX₀ (N := N) (by omega)
      w Z hSym hρ hRead hSpace hTime
  let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  have hWoff (t : ℝ) (ht : t ∈ I) (x : Space) (hx : 2+T < ‖x‖) :
      W (t,x) = ((0:Space),(1:ℝ)) := by
    have hWx : ContinuousOn (fun s => W (s,x)) I :=
      hW.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,mem_univ x⟩)
    apply EqOn.of_subset_closure (s := Ico 0 T) (t := I) _ hWx continuousOn_const
      Ico_subset_Icc_self (by rw [closure_Ico hT.ne]) ht
    intro s hs
    obtain ⟨hv,hρ⟩ := hWout s hs x (by linarith [hs.2])
    change (w.v s x,(w.ρ s x)⁻¹) = ((0:Space),(1:ℝ))
    rw [hv,hρ,inv_one]
  have hNotZero (z : SpaceTime) (hz : z ∈ S) : (W z).snd ≠ 0 ∧ m z ≠ 0 :=
    ⟨inv_ne_zero (hρ ⟨z.1,hz.1⟩ z.2).ne',(hGeo z hz).2.1⟩
  have hν : 0 < angularWidth X₀ := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hX₀) _)
  have hν₁ : angularWidth X₀ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX₀))
  have hf : ContDiff ℝ ∞ f := Angle.profile_smooth hν hν₁
  have hP₂ := (hV 2 (by simp)).1
  obtain ⟨hP₂vel,hP₂sound,_⟩ := firstAcoustic_formula_on_closedSlab
    (p := Angle.period) (f := f) (c := fun z => (W z).snd) (v := fun z => (W z).fst)
    (m := m) (a := a) (P₂ := V₀ 2) hT hf.continuous hW.snd hW.fst hm ha hP₂ hNotZero hVec hSc
  let K := X '' (I ×ˢ (Metric.closedBall (0:Space) (((X₀^1000)⁻¹)/2)))
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (hX.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
  have hAOff (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : a (t,x) = 0 := by
    by_contra h
    obtain ⟨y,hy,hxy⟩ := hSupport ⟨t,ht⟩ (subset_tsupport (fun y => a (t,y)) h)
    exact hx ⟨(t,y),⟨ht,hy⟩,hxy⟩
  have hVSupport := seedFirstProfiles_eq_zero_outside_amplitude (T := T) (p := Angle.period)
    (f := f) (a := a) (m := m) (v := fun z => (W z).fst) (c := fun z => (W z).snd)
    (V := V₀) hK.isClosed hAOff hV₀ hP₂vel hP₂sound
  have hSlow : μ*T ≤ τ₀ := by
    change μ*(τ/μ) ≤ τ₀
    rw [show μ*(τ/μ) = τ by field_simp [hμ.ne']]
    exact hτB
  have hVelOff (t : ℝ) (ht : t ∈ I) (x : Space) (hx : 2+T < ‖x‖) : w.v t x = 0 :=
    congrArg Prod.fst (hWoff t ht x hx)
  obtain ⟨hAnnulus,hRayJets⟩ := hRay hT hμ hSlow hX₀ w Z G D
    (fun t x => (hRead t x).1) hSpace hG hD hTime hBd
    (X := X) (m := m) (a := a) (B := 2+T) (K := K) hK hW.fst hm ha hGeom hVelOff hAOff ha₀
    (fun z hz => (hAmp z hz).2)
  have hVel (t : ℝ) (ht : t ∈ I) (x : Space) : ‖w.v t x‖ ≤ B*μ₀ :=
    ((hSize ⟨t,ht⟩ x).1).trans (mul_le_mul_of_nonneg_left hμB hB.le)
  have hSpeed (z : SpaceTime) (hz : z ∈ S) : ‖(W z).fst‖+|(W z).snd| ≤ speed := by
    have hrho := (hSize ⟨z.1,hz.1⟩ z.2).2.1
    have hrho' := hρ ⟨z.1,hz.1⟩ z.2
    change ‖w.v z.1 z.2‖+|(w.ρ z.1 z.2)⁻¹| ≤ B*μ₀+2
    rw [abs_of_pos (inv_pos.mpr hrho')]
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hrho
    norm_num [one_div] at hh
    exact add_le_add (hVel z.1 hz.1 z.2) hh
  let C (t : ℝ) := Metric.closedBall (0:Space) (2+speed*t)
  have hCore : ((X₀^1000)⁻¹)/2 ≤ 2 := by
    have hinv := inv_le_one_of_one_le₀ (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX₀) (n := 1000))
    linarith only [hinv]
  have hAm (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ C t) : a (t,x) = 0 := by
    by_contra he
    obtain ⟨y,hy,hxy⟩ := hSupport ⟨t,ht⟩ (subset_tsupport (fun y => a (t,y)) he)
    have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,hT.le⟩
    have hVelBound (r : ℝ) (hr : r ∈ I) (u : Space) : ‖w.v r u‖ ≤ speed :=
      (hVel r hr u).trans (le_add_of_nonneg_right zero_le_two)
    have hDist : ‖X (t,y)-X (0,y)‖ ≤ speed*|t-0| :=
      particleFlow_displacement_le (v := Function.uncurry w.v) (X := X) (T := T) (B := speed)
        hXdot hVelBound h₀ ht y
    change X (t,y) = x at hxy
    rw [hxy,hXinit y,sub_zero,abs_of_nonneg ht.1] at hDist
    have hy' : ‖y‖ ≤ ((X₀^1000)⁻¹)/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    apply hx
    change dist x 0 ≤ 2+speed*t
    rw [dist_zero_right]
    calc
      ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-y‖+‖y‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hDist,hy'.trans hCore]
  have hStartCone := seedFirstProfiles_zero_outside_amplitude_slices (K := C)
    (p := Angle.period) (f := f) (a := a) (m := m) (v := fun z => (W z).fst) (c := fun z => (W z).snd)
    (V := V₀) (fun _ => Metric.isClosed_closedBall) hAm hV₀ hP₂vel hP₂sound
  have hVProperties (j : ℕ) (hj : j ∈ Finset.Icc 1 2) : ContDiffOn ℝ ∞ (V₀ j) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => V₀ j (z,θ)) Angle.period) ∧
      ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V₀ j ((t,x),θ) = 0 := by
    have hj' : j ∈ ({1,2} : Set ℕ) := by
      have hjBound := Finset.mem_Icc.mp hj
      have h : j = 1 ∨ j = 2 := by omega
      simpa only [mem_insert_iff,mem_singleton_iff] using h
    exact ⟨(hV j hj').1,(fun z hz => ((hV j hj').2 z hz).1),hVSupport j hj⟩
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hGeo₁ (z : SpaceTime) (hz : z ∈ S) : (W z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,(W z).fst) =
        -(velocityJacobian (fun z => (W z).fst) z).adjoint (m z) :=
    ⟨(hNotZero z hz).1,(hNotZero z hz).2,hGeom.material z hz⟩
  have hGeo₂ (z : SpaceTime) (hz : z ∈ O) : materialDerivative (fun z => (W z).fst) φ z = 0 ∧
      m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0 := by
    have hNear : S ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hOS
    have hPh := (hGeo z (hOS hz)).2.2
    rw [fderivWithin_of_mem_nhds hNear] at hPh
    have hMφ := spatialGradient_slice (((hφ.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    exact ⟨hPh,(hGeo z (hOS hz)).1.trans hMφ.symm,(hAmp z (hOS hz)).1⟩
  have hWZ (t : I) (x : Space) : soundFibreEquiv (W (t,x)) = soundRest+Z [] t x := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).injective
    apply Prod.ext
    · exact (hRead t x).2
    · change w.v t x = (0:Space)+(Z [] t x).snd
      rw [zero_add]
      exact (hRead t x).1
  have hLow (j : ℕ) (hj : j < 2) : EqOn (soundProfileCoefficient N j W φ V₀) 0 (O ×ˢ univ) := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact hZero
    · exact hOne
  have hBaseEq := soundJetResidualWithin_zero_of_preparedTrace (W := W) hT Z
    (hW.differentiableOn (by simp)) hWZ hSpace hTime
  obtain ⟨V,K',⟨hK',hFinal,hCancel,_,hOneEq,hTwoEq,hScalar⟩,hHistory,hProp⟩ :=
    exists_seed_finiteProfileFamily_on_preparedSlab_with_equations 5 hr hM hA hT hμ Angle.period_pos hN
      (Z := W) (φ := φ) (X := X) (Y := Y) (m := m) (a := a) (f := f)
      V₀ K hW hφ hm hGeo₁ hGeo₂ hX hY hXY hXdot (fun z hz => ⟨congrFun hV₀ z,hAng z hz⟩)
      Z G D hWZ hSpace hG hD hTime hBd
      ⟨hK,hVProperties,hLow,(fun z hz => ((hV 2 (by simp)).2 z hz).2),rfl,
        (fun _ _ => rfl),fun z θ => by simp only [sub_self]⟩
  have hZ₀ : (0:ℝ) ∈ I := ⟨le_rfl,hT.le⟩
  have hφ₀ (x : Space) : φ (0,x) = x 0 := by
    have hY₀ := (hXY 0 x).1
    rw [hXinit x] at hY₀
    rw [hφX (0,x) ⟨hZ₀,mem_univ x⟩,hY₀,real_inner_comm,Newtonian.inner_axis]
  have hP₂data := seedSecondProfile_initialSound_eq (m := m) (a := a) (P₂ := V₀ 2)
    hX₀ hv₀ hρ₀ hGeom.initial ha₀
    (fun x θ => hP₂sound ((0,x),θ) ⟨⟨hZ₀,mem_univ x⟩,mem_univ θ⟩)
  have hVCone := hProp 2 speed hs₀ hSpeed (fun j hj t ht x hx =>
    hStartCone j hj t ht x (fun hh => hx.not_ge (by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hh)))
  have hTrace (l : List (Fin 3)) : ∃ F : I → Space →ᵇ AcousticFibre,
      (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ (t : I) (hT₀ : 0 ≤ T), HasDerivWithinAt (traceExtension hT₀ (Z l)) (F t) I t := by
    obtain ⟨F,hF,hFt⟩ := hTime l
    exact ⟨F,hF,fun t _ => hFt t⟩
  refine ⟨w,φ,m,a,V₀ 2,V,C T,?_,X,Y,hX,hY,hXY,hXinit,fun t ht => (hCenter t ht).1,
    hXdot,hφX,hGeom,hAmp,hSupport,ha₀,hSym⟩
  refine ⟨⟨V₀,hV₀,rfl,hHistory⟩,hP₂vel,
    ⟨Z,G,D,hWZ,hSpace,hG,hD,(fun t x => (hSize t x).2),hTrace,hBd⟩,hw,hv₀,hρ₀,hW,hφ,hm,ha,hBaseEq,hWoff,hGeo,hφ₀,(fun t ht => (hCenter t ht).2),
    hP₂,hP₂sound,hScalar,hOneEq.trans hV₀,(fun x θ => (congrFun hOneEq ((0,x),θ)).trans (hInit x θ)),
    (fun x θ => (congrArg Prod.snd (hTwoEq x θ)).trans (hP₂data x θ)),hAnnulus,hRayJets,rfl,hVCone,isCompact_closedBall _ _,?_,hCancel⟩
  intro j hj
  refine ⟨(hFinal j hj).1,(hFinal j hj).2.1,?_⟩
  intro t ht x hx
  apply hVCone j hj t ht x
  apply lt_of_not_ge
  intro h
  exact hx (by
    change dist x 0 ≤ 2+speed*T
    rw [dist_zero_right]
    exact h.trans (add_le_add (le_refl (2:ℝ)) (mul_le_mul_of_nonneg_left ht.2 hs₀)))

set_option maxHeartbeats 9500000 in
theorem exists_actualSeed_finiteProfiles_with_construction :
    ∃ τ₀ μ₀ speed A Q At Qt Bn Rn P rad H Ht : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧
      0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ Bn ∧ 0 < Rn ∧ 1 ≤ P ∧ 0 < rad ∧ 0 < H ∧ 0 < Ht ∧
      ∀ X₀ ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
        ∀ (N : ℕ), 2 ≤ N →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        let Ω := S ×ˢ (univ : Set ℝ)
        let f := Angle.profile (angularWidth X₀)
        ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
          let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
          (∃ initial : ℕ → SoundProfile, initial 1 = (fun z => (f z.2 • a z.1,0)) ∧ initial 2 = P₂ ∧
            FiniteProfileConstruction T Angle.period W m initial N V) ∧
          (∀ z ∈ Ω, (P₂ z).fst =
            (normalizedPrimitive Angle.period f z.2 *
              (fderiv ℝ (fun y => (W (z.1.1,y)).snd) z.1.2 (a z.1)/(W z.1).snd -
                spatialDivergence a z.1)/‖m z.1‖^2) • m z.1) ∧
          (∃ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre))
              (U D : List (Fin 3) → Trace T (HilbertSpatialL2 AcousticFibre)),
            (∀ (t : I) x, soundFibreEquiv (W (t,x)) = soundRest+Z [] t x) ∧
            (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
              (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
            (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[MeasureTheory.volume] Z l t) ∧
            (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[MeasureTheory.volume]
              fun x => soundPhysicalRHS l (fun j => Z j t x)) ∧
            (∀ (t : I) x, w.ρ t x ∈ Icc (1/2:ℝ) (3/2)) ∧
            (∀ l, ∃ F : I → Space →ᵇ AcousticFibre,
              (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
              ∀ (t : I) (hT₀ : 0 ≤ T), HasDerivWithinAt (traceExtension hT₀ (Z l)) (F t) I t) ∧
            (∀ (t : I) k, gevreyPartialNorm 5 k rad (fun l => U l t) ≤ H*μ ∧
              gevreyPartialNorm 5 k rad (fun l => D l t) ≤ Ht*μ^2)) ∧
          SolvesOn w T ∧ w.v 0 = μ • seedBaseField X₀ ∧ w.ρ 0 = (fun _ => 1) ∧
          ContDiffOn ℝ ∞ W S ∧ ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
          EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S ∧
          (∀ t ∈ I, ∀ x : Space, 2+T < ‖x‖ → W (t,x) = (0,1)) ∧
          (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
            fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
          (∀ x, φ (0,x) = x 0) ∧ (∀ t ∈ I, φ (t,0) = 0) ∧
          ContDiffOn ℝ ∞ P₂ Ω ∧
          (∀ z ∈ Ω, (P₂ z).snd =
            (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫_ℝ/
              ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
          (∀ z θ, (V 2 (z,θ)).snd-(P₂ (z,θ)).snd = (V 2 (z,0)).snd-(P₂ (z,0)).snd) ∧
          V 1 = (fun z => (f z.2 • a z.1,0)) ∧
          (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
          (∀ x θ, (V 2 ((0,x),θ)).snd =
            (2*μ^2*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x))*normalizedPrimitive Angle.period f θ) ∧
          (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) ∧
          (∀ t : I, SpatialGevreySup (fun x => m (t,x)) Bn Rn ∧
            SpatialGevreyL2 (fun x => a (t,x)) (A*μ) (Q*X₀^1000) ∧
            SpatialGevreyL2 (fun x => fderivWithin ℝ a S (t,x) (1,0)) ((At*X₀^1000)*μ^2) (Qt*X₀^1000)) ∧
          K = Metric.closedBall (0:Space) (2+speed*T) ∧
          (∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x, 2+speed*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) ∧
          IsCompact K ∧
          (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
            (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period) ∧
            ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
          ∀ j < N, EqOn (soundProfileCoefficient N j W φ V) 0 (O ×ˢ univ) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,Bn,Rn,P,rad,H,Ht,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hBn,hRn,hP,hr,hH,hHt,choose⟩ :=
    exists_preparedFiniteSeedHistory_with_ray
  refine ⟨τ₀,μ₀,speed,A,Q,At,Qt,Bn,Rn,P,rad,H,Ht,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hBn,hRn,hP,hr,hH,hHt,?_⟩
  intro X₀ hX₀ τ μ hτ hτB hμ hμB N hN
  obtain ⟨w,φ,m,a,P₂,V,K,data,_⟩ := choose X₀ hX₀ hτ hτB hμ hμB N hN
  exact ⟨w,φ,m,a,P₂,V,K,data⟩

set_option maxHeartbeats 9500000 in
theorem exists_actualSeed_finiteProfiles_in_movingCone_with_ray_bounds :
    ∃ τ₀ μ₀ speed A Q At Qt Bn Rn P : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧
      0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ Bn ∧ 0 < Rn ∧ 1 ≤ P ∧
      ∀ X₀ ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
        ∀ (N : ℕ), 2 ≤ N →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        let Ω := S ×ˢ (univ : Set ℝ)
        let f := Angle.profile (angularWidth X₀)
        ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
          let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
          SolvesOn w T ∧ w.v 0 = μ • seedBaseField X₀ ∧ w.ρ 0 = (fun _ => 1) ∧
          ContDiffOn ℝ ∞ W S ∧ ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
          EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S ∧
          (∀ t ∈ I, ∀ x : Space, 2+T < ‖x‖ → W (t,x) = (0,1)) ∧
          (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
            fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
          (∀ x, φ (0,x) = x 0) ∧ (∀ t ∈ I, φ (t,0) = 0) ∧
          ContDiffOn ℝ ∞ P₂ Ω ∧
          (∀ z ∈ Ω, (P₂ z).snd =
            (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫_ℝ/
              ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
          (∀ z θ, (V 2 (z,θ)).snd-(P₂ (z,θ)).snd = (V 2 (z,0)).snd-(P₂ (z,0)).snd) ∧
          V 1 = (fun z => (f z.2 • a z.1,0)) ∧
          (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
          (∀ x θ, (V 2 ((0,x),θ)).snd =
            (2*μ^2*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x))*normalizedPrimitive Angle.period f θ) ∧
          (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) ∧
          (∀ t : I, SpatialGevreySup (fun x => m (t,x)) Bn Rn ∧
            SpatialGevreyL2 (fun x => a (t,x)) (A*μ) (Q*X₀^1000) ∧
            SpatialGevreyL2 (fun x => fderivWithin ℝ a S (t,x) (1,0)) ((At*X₀^1000)*μ^2) (Qt*X₀^1000)) ∧
          K = Metric.closedBall (0:Space) (2+speed*T) ∧
          (∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x, 2+speed*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) ∧
          IsCompact K ∧
          (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
            (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period) ∧
            ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
          ∀ j < N, EqOn (soundProfileCoefficient N j W φ V) 0 (O ×ˢ univ) := by
  obtain ⟨τ₀,μ₀,v,A,Q,At,Qt,Bn,Rn,P,_,_,_,ht,hμ,hv,hA,hQ,hAt,hQt,hBn,hRn,hP,_,_,_,h⟩ :=
    exists_actualSeed_finiteProfiles_with_construction
  refine ⟨τ₀,μ₀,v,A,Q,At,Qt,Bn,Rn,P,ht,hμ,hv,hA,hQ,hAt,hQt,hBn,hRn,hP,?_⟩
  intro X hX τ μ hτ hτB hμ₁ hμB N hN T I S O Ω f
  obtain ⟨w,φ,m,a,P₂,V,K,_,_,_,hs⟩ := h X hX hτ hτB hμ₁ hμB N hN
  exact ⟨w,φ,m,a,P₂,V,K,hs⟩

set_option maxHeartbeats 9500000 in
theorem exists_actualSeed_finiteProfiles_in_movingCone :
    ∃ τ₀ μ₀ speed : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧
      ∀ X₀ ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
        ∀ (N : ℕ), 2 ≤ N →
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        let Ω := S ×ˢ (univ : Set ℝ)
        let f := Angle.profile (angularWidth X₀)
        ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
          let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
          SolvesOn w T ∧ w.v 0 = μ • seedBaseField X₀ ∧ w.ρ 0 = (fun _ => 1) ∧
          ContDiffOn ℝ ∞ W S ∧ ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧ ContDiffOn ℝ ∞ a S ∧
          EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S ∧
          (∀ t ∈ I, ∀ x : Space, 2+T < ‖x‖ → W (t,x) = (0,1)) ∧
          (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ m z ≠ 0 ∧
            fderivWithin ℝ φ S z (1,w.v z.1 z.2) = 0) ∧
          (∀ x, φ (0,x) = x 0) ∧ (∀ t ∈ I, φ (t,0) = 0) ∧
          ContDiffOn ℝ ∞ P₂ Ω ∧
          (∀ z ∈ Ω, (P₂ z).snd =
            (2*⟪m z.1, fderiv ℝ (w.v z.1.1) z.1.2 (a z.1)⟫_ℝ/
              ((W z.1).snd*‖m z.1‖^2))*normalizedPrimitive Angle.period f z.2) ∧
          (∀ z θ, (V 2 (z,θ)).snd-(P₂ (z,θ)).snd = (V 2 (z,0)).snd-(P₂ (z,0)).snd) ∧
          V 1 = (fun z => (f z.2 • a z.1,0)) ∧
          (∀ x θ, V 1 ((0,x),θ) = (initialComponent μ X₀ x θ • axis 1,0)) ∧
          (∀ x θ, (V 2 ((0,x),θ)).snd =
            (2*μ^2*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x))*normalizedPrimitive Angle.period f θ) ∧
          K = Metric.closedBall (0:Space) (2+speed*T) ∧
          (∀ j ∈ Finset.Icc 1 N, ∀ t ∈ I, ∀ x, 2+speed*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) ∧
          IsCompact K ∧
          (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
            (∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) Angle.period) ∧
            ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) ∧
          ∀ j < N, EqOn (soundProfileCoefficient N j W φ V) 0 (O ×ˢ univ) := by
  obtain ⟨τ₀,μ₀,c,_,_,_,_,_,_,_,ht,hμ,hc,_,_,_,_,_,_,_,h⟩ :=
    exists_actualSeed_finiteProfiles_in_movingCone_with_ray_bounds
  refine ⟨τ₀,μ₀,c,ht,hμ,hc,?_⟩
  intro X hX τ μ hτ₀ hτB hμ₀ hμB N hN T I S O Ω f
  obtain ⟨w,φ,m,a,P,V,K,hw,hv,hρ,hW,hφ,hm,ha,hLaw,hOutside,hGeo,hInit,hCenter,
    hP,hPS,hV₂,hLead,hOne,hTwo,_,_,he,hCone,hK,hV,hCancel⟩ := h X hX hτ₀ hτB hμ₀ hμB N hN
  exact ⟨w,φ,m,a,P,V,K,hw,hv,hρ,hW,hφ,hm,ha,hLaw,hOutside,hGeo,hInit,hCenter,hP,
    hPS,hV₂,hLead,hOne,hTwo,he,hCone,hK,hV,hCancel⟩

end ChaplyginBlowup.Seed
