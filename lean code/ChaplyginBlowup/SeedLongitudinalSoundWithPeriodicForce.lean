import ChaplyginBlowup.SeedPeriodicKnownForceOnSlab
import ChaplyginBlowup.SeedSecondLongitudinalSoundIdentity

/-! At a general level the scalar of the raw periodic force need not
vanish. Subtracting it and the mean force from the same longitudinal
remainder leaves the two linearized terms on the incoming field and
on the transverse correction, including at both time faces. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem longitudinal_sound_without_source {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {W L F : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {Rt Rl : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (W z).fst
    let c (z : SpaceTime) := (W z).snd
    let u (θ : ℝ) (z : SpaceTime) := (V n (z,θ)).fst
    let σ (θ : ℝ) (z : SpaceTime) := (V n (z,θ)).snd
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContinuousOn F S → ContDiffOn ℝ ∞ m S →
    (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V k) Ω) → ContinuousOn Rt Ω →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn Rt (fun e => let a (y : SpaceTime × ℝ) := L y.1+V n y
      profileLinearized W a e+profileKnownForce n (m e.1) V e+
        (⟪m e.1,(a e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)) (O ×ˢ (univ : Set ℝ)) →
    (∀ e ∈ Ω, (Rl e).snd = (Rt e).snd+(fderiv ℝ (fun x => c (e.1.1,x)) e.1.2 (κ e)-
      c e.1*∑ i : Fin 3, (velocityJacobian (fun z => κ (z,e.2)) e.1 (axis i)) i)) →
    ∀ e ∈ Ω, (Rl e).snd-((F e.1).snd+(profileKnownForceWithin S n m V e).snd) =
      fderivWithin ℝ (σ e.2) S e.1 (1,v e.1)+
      fderiv ℝ (fun x => c (e.1.1,x)) e.1.2 (u e.2 e.1)-
      c e.1*spatialDivergence (u e.2) e.1-spatialDivergence v e.1*σ e.2 e.1+
      (fderiv ℝ (fun x => c (e.1.1,x)) e.1.2 (κ e)-
        c e.1*spatialDivergence (fun z => κ (z,e.2)) e.1) := by
  intro S O Ω v c u σ sw sl sf sm reg sRt mean raw corrected e he
  have rawSound := raw_sound_after_mean_equation hT hn sw sl sf sm reg sRt mean raw e.2 he.1
  have smooth := reg n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have slice : ContDiffOn ℝ ∞ (fun z : SpaceTime => V n (z,e.2)) S :=
    smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have classicalPart := closed_sound_linearization_scalar hT W (fun z => V n (z,e.2)) sw slice e.1 he.1
  have same : (meanProfileIntegrandWithin S n m V e).snd = (profileKnownForceWithin S n m V e).snd := by
    change (profileKnownForceWithin S n m V e).snd+0 = _
    exact add_zero _
  have restored : (Rl e).snd = (Rt e).snd+
      (fderiv ℝ (fun x => c (e.1.1,x)) e.1.2 (κ e)-c e.1*spatialDivergence (fun z => κ (z,e.2)) e.1) :=
    corrected e he
  change (Rt e).snd = (F e.1).snd+(soundJetLinearizationWithin S W (fun z => V n (z,e.2)) e.1).snd+
    (meanProfileIntegrandWithin S n m V e).snd at rawSound
  rw [restored,rawSound,same,classicalPart]
  dsimp only [v,c,u,σ]
  ring

end ChaplyginBlowup.Seed
