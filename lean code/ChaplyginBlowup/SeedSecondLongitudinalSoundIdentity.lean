import ChaplyginBlowup.SeedSecondRawSoundOnSlab
import ChaplyginBlowup.SeedLongitudinalRemainderComponents
import ChaplyginBlowup.SeedPhysicalVelocityDivergenceMixed

/-! Isolate the scalar part of the longitudinal remainder. The slow sound
derivative acts on the incoming scalar, while both divergence terms use
the physical spatial derivative. These identities hold on both time faces. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem closed_sound_linearization_scalar {T : ℝ} (hT : 0 < T)
    (W P : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let v (z : SpaceTime) := (W z).fst
    let c (z : SpaceTime) := (W z).snd
    let u (z : SpaceTime) := (P z).fst
    let σ (z : SpaceTime) := (P z).snd
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ P S → ∀ z ∈ S,
      (soundJetLinearizationWithin S W P z).snd =
        fderivWithin ℝ σ S z (1,v z) + fderiv ℝ (fun x => c (z.1,x)) z.2 (u z) -
          c z*spatialDivergence u z - σ z*spatialDivergence v z := by
  intro S v c u σ sw sp z hz
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let J (B : SpaceTime → SoundState) := fderivWithin ℝ B S z
  have ps {B : SpaceTime → SoundState} (sb : ContDiffOn ℝ ∞ B S) (d : SpaceTime) :
      (J B d).snd = fderivWithin ℝ (fun y => (B y).snd) S z d := by
    rw [((sb.differentiableOn (by simp) z hz).hasFDerivWithinAt.snd).fderivWithin (hs z hz)]
    rfl
  let trace (L : SoundJet) := ∑ i : Fin 3, (L (0,axis i)).fst i
  have tr {B : SpaceTime → SoundState} (sb : ContDiffOn ℝ ∞ B S) :
      trace (J B) = spatialDivergence (fun y => (B y).fst) z := by
    change (∑ i : Fin 3, (J B (0,axis i)).fst i) =
      ∑ i : Fin 3, (fderiv ℝ (fun x => (B (z.1,x)).fst) z.2 (axis i)) i
    apply Finset.sum_congr rfl
    intro i _
    have eq := congrArg (fun L : Space →L[ℝ] Space => L (axis i))
      (fderiv_spaceSlice (sb.fst.differentiableOn (by simp)) hz.1 z.2)
    change fderiv ℝ (fun x => (B (z.1,x)).fst) z.2 (axis i) =
      fderivWithin ℝ (fun y => (B y).fst) S z (0,axis i) at eq
    rw [((sb.differentiableOn (by simp) z hz).hasFDerivWithinAt.fst).fderivWithin (hs z hz)] at eq
    exact congrArg (fun v : Space => v i) eq.symm
  have cs : fderivWithin ℝ c S z (0,u z) = fderiv ℝ (fun x => c (z.1,x)) z.2 (u z) :=
    (congrArg (fun L : Space →L[ℝ] ℝ => L (u z)) (fderiv_spaceSlice (sw.snd.differentiableOn (by simp)) hz.1 z.2)).symm
  have sum : fderivWithin ℝ σ S z (1,v z) = fderivWithin ℝ σ S z (1,0) + fderivWithin ℝ σ S z (0,v z) := by
    rw [← map_add]
    congr 1
    simp
  change (J P (1,0)).snd+((J P (0,v z)).snd-c z*trace (J P))+
    ((J W (0,u z)).snd-σ z*trace (J W)) = _
  rw [ps sp,ps sp,ps sw,tr sp,tr sw,sum,← cs]
  abel

theorem second_longitudinal_sound_components {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {W L F : SpaceTime → SoundState} {m : SpaceTime → Space} {before : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {Rt Rl : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (W z).fst
    let c (z : SpaceTime) := (W z).snd
    let u (θ : ℝ) (z : SpaceTime) := (before 2 (z,θ)).fst
    let σ (θ : ℝ) (z : SpaceTime) := (before 2 (z,θ)).snd
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContinuousOn F S → ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (before j) Ω) → (∀ e ∈ Ω, (before 1 e).snd = 0) →
    ContinuousOn Rt Ω → EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn F (fun z => -averageOf p (fun θ => profileKnownForce 2 (m z) before (z,θ)+
      (⟪m z,(before 2 (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    EqOn Rt (fun e => let Aₛ (y : SpaceTime × ℝ) := L y.1+before 2 y
      profileLinearized W Aₛ e+profileKnownForce 2 (m e.1) before e+
        (⟪m e.1,(Aₛ e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) (O ×ˢ (univ : Set ℝ)) →
    (∀ e ∈ Ω, (Rl e).snd = (Rt e).snd+(fderiv ℝ (fun x => c (e.1.1,x)) e.1.2 (κ e)-
      c e.1*∑ i : Fin 3, (velocityJacobian (fun z => κ (z,e.2)) e.1 (axis i)) i)) →
    ∀ θ z, z ∈ S → (Rl (z,θ)).snd =
      fderivWithin ℝ (σ θ) S z (1,v z)+fderiv ℝ (fun x => c (z.1,x)) z.2 (u θ z)-
        c z*spatialDivergence (u θ) z-σ θ z*spatialDivergence v z+
        (fderiv ℝ (fun x => c (z.1,x)) z.2 (κ (z,θ))-c z*spatialDivergence (fun y => κ (y,θ)) z) := by
  intro S O Ω v c u σ sw sl cf sm reg silent crt mean src raw add θ z hz
  have initial := second_raw_sound_on_closed_slab hT hp sw sl cf sm reg silent crt mean src raw θ hz
  have s2 := reg 2 (Finset.mem_Icc.mpr ⟨by decide,le_rfl⟩)
  have slice : ContDiffOn ℝ ∞ (fun y : SpaceTime => before 2 (y,θ)) S :=
    s2.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hy => ⟨hy,mem_univ θ⟩)
  have eq := closed_sound_linearization_scalar hT W (fun y => before 2 (y,θ)) sw slice z hz
  exact (add (z,θ) ⟨hz,mem_univ θ⟩).trans (congrArg (fun d : ℝ => d+
    (fderiv ℝ (fun x => c (z.1,x)) z.2 (κ (z,θ))-c z*spatialDivergence (fun y => κ (y,θ)) z))
    (initial.trans eq))

end ChaplyginBlowup.Seed
