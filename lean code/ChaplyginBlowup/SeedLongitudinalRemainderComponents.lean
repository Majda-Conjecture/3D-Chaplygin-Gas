import ChaplyginBlowup.SeedInitialTransverseRemainder
import ChaplyginBlowup.SeedRayCoefficientGevrey

/-! Components of the actual remainder determining the next acoustic profile.
Substitution of the transverse transport equation removes the material
 derivative of κ, including at both time endpoints. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem vectorOnly_closed_linearization {T : ℝ} (hT : 0 < T)
    {Z : SpaceTime → SoundState} {q : SpaceTime → Space} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ q S → ∀ z ∈ S,
    soundJetLinearizationWithin S Z (fun y => (q y,(0:ℝ))) z =
      (fderivWithin ℝ q S z (1,(Z z).fst)+velocityJacobian (fun y => (Z y).fst) z (q z),
       fderiv ℝ (fun x => (Z (z.1,x)).snd) z.2 (q z)-(Z z).snd*
         ∑ i : Fin 3, (velocityJacobian q z (axis i)) i) := by
  intro S hZ hq z hz
  let DZ := fderivWithin ℝ Z S z
  let D := fderivWithin ℝ q S z
  let E := fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z
  have ud := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ (E := Space) (𝕜 := ℝ))
  have hE (d : SpaceTime) : E d = (D d,0) := by
    have deriv := ((hq.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
      (hasFDerivWithinAt_const (0:ℝ) z S)).fderivWithin (ud z hz)
    dsimp only [E,D]; rw [deriv]; rfl
  have hD (d : Space) : D (0,d) = velocityJacobian q z d :=
    (congrArg (fun A : Space →L[ℝ] Space => A d)
      (fderiv_spaceSlice (hq.differentiableOn (by simp)) hz.1 z.2)).symm
  have hZf (d : SpaceTime) : fderivWithin ℝ (fun y => (Z y).fst) S z d = (DZ d).fst := by
    dsimp only [DZ]
    rw [((hZ.differentiableOn (by simp) z hz).hasFDerivWithinAt.fst).fderivWithin (ud z hz)]; rfl
  have hZs (d : SpaceTime) : fderivWithin ℝ (fun y => (Z y).snd) S z d = (DZ d).snd := by
    dsimp only [DZ]
    rw [((hZ.differentiableOn (by simp) z hz).hasFDerivWithinAt.snd).fderivWithin (ud z hz)]; rfl
  have vel (d : Space) : (DZ (0,d)).fst = velocityJacobian (fun y => (Z y).fst) z d :=
    (hZf _).symm.trans (congrArg (fun A : Space →L[ℝ] Space => A d)
      (fderiv_spaceSlice (hZ.fst.differentiableOn (by simp)) hz.1 z.2)).symm
  have snd (d : Space) : (DZ (0,d)).snd = fderiv ℝ (fun x => (Z (z.1,x)).snd) z.2 d :=
    (hZs _).symm.trans (congrArg (fun A : Space →L[ℝ] ℝ => A d)
      (fderiv_spaceSlice (hZ.snd.differentiableOn (by simp)) hz.1 z.2)).symm
  have material : D (1,0)+D (0,(Z z).fst) = D (1,(Z z).fst) := by
    rw [← map_add]; congr 1 <;> simp
  apply Prod.ext
  · change (E (1,0)).fst+((E (0,(Z z).fst)).fst-(Z z).snd •
        (∑ i : Fin 3, (E (0,axis i)).snd • axis i))+((DZ (0,q z)).fst-(0:ℝ) • _) = _
    simp only [hE,zero_smul,Finset.sum_const_zero,smul_zero,sub_zero,vel,material] <;> rfl
  · change (E (1,0)).snd+((E (0,(Z z).fst)).snd-(Z z).snd*
        (∑ i : Fin 3, (E (0,axis i)).fst i))+((DZ (0,q z)).snd-(0:ℝ)*_) = _
    simp only [hE,zero_add,zero_sub,zero_mul,sub_zero,snd,hD]
    abel

/-- The velocity component contains only the longitudinal projection of
`Rt` and the background Jacobian applied to the same κ. The scalar component
contains only a spatial derivative of κ. Both are read from the very
remainder whose angle primitive defines the next profile `P`. -/
theorem ClosedProfileStepEquations.longitudinal_remainder_components {T p : ℝ} {n : ℕ}
    {Z M : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {K K' : Set Space}
    (step : ClosedProfileStepEquations T p n Z M m V κ P K K') (hT : 0 < T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ (V n) Ω →
    ∃ Rt Rl : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧ ContDiffOn ℝ ∞ Rl Ω ∧
      EqOn Rt (fun e => let A (w : SpaceTime × ℝ) := M w.1 + V n w
        profileLinearized Z A e + profileKnownForce n (m e.1) V e +
          (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0))
        ((Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ∧
      (∀ e ∈ Ω, P e = -phaseAcousticInverse (Z e.1).snd (m e.1)
        (Angle.normalizedPrimitive p (fun θ => Rl (e.1,θ)) e.2)) ∧
      (∀ z ∈ S, Function.Periodic (fun θ => Rl (z,θ)) p ∧ Angle.averageOf p (fun θ => Rl (z,θ)) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∉ K', ∀ θ, Rl ((t,x),θ) = 0) ∧
      ∀ e ∈ Ω,
        (Rl e).fst = phaseLongitudinal (m e.1) (Rt e).fst+
          (2:ℝ) • phaseLongitudinal (m e.1) (velocityJacobian v e.1 (κ e)) ∧
        (Rl e).snd = (Rt e).snd+(fderiv ℝ (fun x => (Z (e.1.1,x)).snd) e.1.2 (κ e)-
          (Z e.1).snd*∑ i : Fin 3, (velocityJacobian (fun z => κ (z,e.2)) e.1 (axis i)) i) := by
  intro S Ω v hZ hM hV
  obtain ⟨Rt,Rl,sRt,sRl,raw,rate,primitive,per,off,diff⟩ :=
    ClosedProfileStepEquations.remainder_difference_on_slab step hT hZ hM hV
  refine ⟨Rt,Rl,sRt,sRl,raw,primitive,per,off,?_⟩
  intro e he
  have hκ : ContDiffOn ℝ ∞ (fun z => κ (z,e.2)) S :=
    step.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have both := (diff e.2 he.1).trans (congrArg (fun w : SoundState => Rt e+w)
    (vectorOnly_closed_linearization hT hZ hκ e.1 he.1))
  constructor
  · have h := congrArg Prod.fst both
    change (Rl e).fst = (Rt e).fst+(fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1)+
      velocityJacobian v e.1 (κ e)) at h
    rw [h,rate e he,← rayAmplitudeCoefficient_apply,rayAmplitudeCoefficient,
      sub_apply,smul_apply,comp_apply,phaseTransverse,sub_apply,one_apply_eq_self]
    abel
  · exact congrArg Prod.snd both

end ChaplyginBlowup.Seed
