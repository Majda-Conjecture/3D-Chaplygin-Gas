import ChaplyginBlowup.SeedPreparedParticleMapsForPhase
import ChaplyginBlowup.SeedPhaseNormalTimeGrade
import ChaplyginBlowup.SoundProfileClosedRecursionStep

/-! The transverse correction in a selected recursion step is perpendicular to
the actual phase normal. Their inner product has zero derivative along each
particle path and vanishes initially. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem transported_normal_inner_zero {T : ℝ} (_hT : 0 < T) (X v m : SpaceTime → Space)
    (κ : SpaceTime × ℝ → Space) (F : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    (∀ t ∈ I, ∀ x, ∃ a, X (t,a) = x) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    DifferentiableOn ℝ m S → DifferentiableOn ℝ κ Ω →
    (∀ z ∈ S, m z ≠ 0 ∧ fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
      amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)-phaseTransverse (m e.1) (F e).fst) →
    (∀ x θ, κ ((0,x),θ) = 0) → ∀ e ∈ Ω, ⟪m e.1,κ e⟫_ℝ = 0 := by
  intro I S Ω onto flow sm sk normal transport zero
  rintro ⟨⟨t,x⟩,θ⟩ he
  obtain ⟨a,ha⟩ := onto t he.1.1 x
  let path (s : ℝ) : SpaceTime := (s,X (s,a))
  let k (z : SpaceTime) := κ (z,θ)
  have mk : MapsTo path I S := fun _ hs => ⟨hs,mem_univ _⟩
  have dk : DifferentiableOn ℝ k S := sk.comp
    (differentiable_id.prodMk (differentiable_const θ)).differentiableOn (fun _ hy => ⟨hy,mem_univ _⟩)
  have along (U : SpaceTime → Space) (dU : DifferentiableOn ℝ U S) (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun r => U (path r)) (fderivWithin ℝ U S (path s) (1,v (path s))) I s :=
    ((dU _ (mk hs)).hasFDerivWithinAt).comp_hasDerivWithinAt s
      ((hasDerivWithinAt_id s I).prodMk (flow s hs a)) mk
  let f (s : ℝ) := ⟪m (path s),k (path s)⟫_ℝ
  have df (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt f 0 I s := by
    have dm := along m sm s hs
    have da := along k dk s hs
    have eqK : fderivWithin ℝ k S (path s) (1,v (path s)) =
        amplitudeRhs (velocityJacobian v (path s)) (m (path s)) (k (path s))-
        phaseTransverse (m (path s)) (F (path s,θ)).fst := transport (path s,θ) ⟨mk hs,mem_univ _⟩
    rw [(normal _ (mk hs)).2] at dm
    rw [eqK] at da
    apply (dm.inner ℝ da).congr_deriv
    rw [inner_sub_right,inner_phaseTransverse (normal _ (mk hs)).1,sub_zero]
    exact inner_rate _ _ _ (normal _ (mk hs)).1
  have constancy := constant_of_has_deriv_right_zero (fun s hs => (df s hs).continuousWithinAt)
    (fun s hs => (df s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t he.1.1
  simpa only [f,k,path,ha,zero,inner_zero_right] using constancy

theorem PreparedFiniteSeedHistory.transverse_normal_zero
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N n : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (scale : 2 ≤ X₀) (hτ : 0 < τ) (hμ : 0 < μ) (L : SpaceTime → SoundState)
    (before : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space) (U : SoundProfile) {J J' : Set Space} :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ClosedProfileStepEquations T Angle.period n W L m before κ U J J' →
    (∀ x θ, κ ((0,x),θ) = 0) → ∀ e ∈ S ×ˢ (univ : Set ℝ), ⟪m e.1,κ e⟫_ℝ = 0 := by
  intro T S W step zero
  obtain ⟨X,Y,_,_,inv,_,flow,_⟩ := data.particle_maps_for_its_phase scale hτ hμ
  obtain ⟨_,_,_,_,_,_,sw,sφ,sm,_,_,_,geo,_⟩ := data
  obtain ⟨sk,_,Rt,_,_,_,_,_,_,_,_,_,transport,_⟩ := step
  have hT : 0 < T := div_pos hτ hμ
  let v (z : SpaceTime) := w.v z.1 z.2
  have dm := seedPhaseNormal_closed_material hT (v := v) sφ sw.fst sm
    (fun z hz => ⟨(geo z hz).1,(geo z hz).2.2⟩)
  exact transported_normal_inner_zero hT X v m κ Rt (fun t _ x => ⟨Y (t,x),(inv t x).2⟩) flow
    (sm.differentiableOn (by simp)) (sk.differentiableOn (by simp))
    (fun z hz => ⟨(geo z hz).2.1,dm z hz⟩) transport zero

end ChaplyginBlowup.Seed
