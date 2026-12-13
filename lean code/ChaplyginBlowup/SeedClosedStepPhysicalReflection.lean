import ChaplyginBlowup.SeedPositiveProfileRemainderReflection
import ChaplyginBlowup.SeedZeroDataTransverseReflection
import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.SoundProfileClosedRecursionStep

/-! Reflection of both remainders of one actual step. The transverse field
has zero Cauchy data. Its parity, inserted back into the longitudinal
remainder, supplies the parity of the next primitive. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray Angle

private theorem closed_remainder_reflect {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n)
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {W U R : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let parity (g : SoundProfile) := ∀ e ∈ Ω, g (soundProfileInputReflect e) = soundStateReflect (g e)
    ContDiffOn ℝ ∞ Z S → (∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z)) →
    (∀ z ∈ S, m (soundSpaceReflect z) = m z) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧ parity (V j)) →
    ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ W Ω → parity W → parity U →
    EqOn R (fun e => profileLinearized Z W e+profileKnownForce n (m e.1) V e+
      (⟪m e.1,(U e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)) (O ×ˢ univ) →
    parity R := by
  intro S O Ω parity sZ pZ pm previous sR sW pW pU raw
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have inc : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono os Subset.rfl
  have dense : Ω ⊆ closure (O ×ˢ (univ : Set ℝ)) := by
    simp only [Ω,O,S,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have reflectO : MapsTo soundSpaceReflect O O := fun _ he => ⟨he.1,mem_univ _⟩
  have reflectΩ : MapsTo soundProfileInputReflect Ω Ω := fun _ he => ⟨⟨he.1.1,mem_univ _⟩,mem_univ _⟩
  change EqOn (R ∘ soundProfileInputReflect) (soundStateReflect ∘ R) Ω
  refine EqOn.of_subset_closure ?_
    (sR.continuousOn.comp soundProfileInputReflect.continuous.continuousOn reflectΩ)
    (soundStateReflect.continuous.comp_continuousOn sR.continuousOn) inc dense
  intro e he
  have he' : soundProfileInputReflect e ∈ O ×ˢ (univ : Set ℝ) := ⟨reflectO he.1,mem_univ _⟩
  change R (soundProfileInputReflect e) = soundStateReflect (R e)
  rw [raw he',raw he]
  exact soundProfileRemainder_reflect_positive (isOpen_Ioo.prod isOpen_univ) reflectO hn
    ((sZ.mono os).differentiableOn (by simp))
    (fun j lo hi => ((previous j (Finset.mem_Icc.mpr ⟨lo,hi.le⟩)).1.mono inc).differentiableOn (by simp))
    ((sW.mono inc).differentiableOn (by simp))
    (fun z hz => pZ z (os hz)) (fun z hz => pm z (os hz))
    (fun j lo hi y hy => (previous j (Finset.mem_Icc.mpr ⟨lo,hi.le⟩)).2 y (inc hy))
    (fun y hy => pW y (inc hy)) (fun y hy => pU y (inc hy)) e he

theorem ClosedProfileStepEquations.reflection_from_actual_mean {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) {Z L : SpaceTime → SoundState} {m X : SpaceTime → Space}
    {V : ℕ → SoundProfile} {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {J K : Set Space}
    (step : ClosedProfileStepEquations T p n Z L m V κ P J K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
    let parity (g : SoundProfile) := ∀ e ∈ Ω, g (soundProfileInputReflect e) = soundStateReflect (g e)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z)) →
    (∀ z ∈ S, L (soundSpaceReflect z) = soundStateReflect (L z)) →
    (∀ z ∈ S, m (soundSpaceReflect z) = m z) → (∀ z ∈ S, m z ≠ 0) →
    ContDiffOn ℝ 1 X S → (∀ t ∈ I, ∀ x, ∃ y, X (t,y) = x) →
    (∀ t ∈ I, ∀ y, HasDerivWithinAt (fun s => X (s,y)) (v (t,X (t,y))) I t) →
    ContinuousOn B S → (∀ z ∈ S, B (soundSpaceReflect z) = B z) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧ parity (V j)) →
    (∀ x θ, κ ((0,x),θ) = 0) →
    parity (fun e => V n e+L e.1+(κ e,0)) ∧ parity P := by
  intro I S Ω v B parity sZ sL sm pZ pL pm hm sX onto flow sB pB previous initial
  obtain ⟨sκ,_,Rt,Rl,sRt,sRl,rawT,rawL,_,perL,_,_,transport,primitive⟩ := step
  have last := previous n (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  let W (e : SpaceTime × ℝ) := L e.1+V n e
  let U (e : SpaceTime × ℝ) := V n e+L e.1+(κ e,0)
  have lift : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => L e.1) Ω :=
    sL.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  have ps (e : SpaceTime × ℝ) (he : e ∈ Ω) : L (soundProfileInputReflect e).1 = soundStateReflect (L e.1) :=
    pL e.1 he.1
  have pW : parity W := by
    intro e he
    change L (soundProfileInputReflect e).1+V n (soundProfileInputReflect e) = soundStateReflect (L e.1+V n e)
    rw [ps e he,last.2 e he,map_add]
  have pRt := closed_remainder_reflect hT hn (m := m) (V := V) sZ pZ pm previous sRt
    (lift.add last.1) pW pW rawT
  let G (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (Rt e).fst)
  have sG : ContinuousOn G Ω := ((((phaseTransverse_contDiffOn sm hm).comp
    contDiff_fst.contDiffOn (fun _ he => he.1)).clm_apply sRt.fst).neg).continuousOn
  have pG (e : SpaceTime × ℝ) (he : e ∈ Ω) : G (soundProfileInputReflect e) = -G e := by
    have vec : (Rt (soundProfileInputReflect e)).fst = -(Rt e).fst := congrArg Prod.fst (pRt e he)
    change -(phaseTransverse (m (soundSpaceReflect e.1)) (Rt (soundProfileInputReflect e)).fst) =
      -(-(phaseTransverse (m e.1) (Rt e).fst))
    rw [pm e.1 he.1,vec,map_neg]
  have pk := transverse_reflect_of_zero_data hT X v B G κ sX onto flow
    (fun z hz => congrArg Prod.fst (pZ z hz)) sB pB sG pG (sκ.differentiableOn (by simp)) initial
    (fun e he => by simpa only [B,G,rayAmplitudeCoefficient_apply,sub_eq_add_neg] using transport e he)
  have pU : parity U := by
    intro e he
    change V n (soundProfileInputReflect e)+L (soundProfileInputReflect e).1+(κ (soundProfileInputReflect e),0) =
      soundStateReflect (V n e+L e.1+(κ e,0))
    rw [last.2 e he,ps e he,pk e he,map_add,map_add]
    rfl
  have pRl := closed_remainder_reflect hT hn (m := m) (V := V) sZ pZ pm previous sRl
    ((last.1.add lift).add (sκ.prodMk contDiffOn_const)) pU pW rawL
  refine ⟨pU,?_⟩
  intro e he
  have ca : (Z (soundSpaceReflect e.1)).snd = (Z e.1).snd := by
    rw [pZ e.1 he.1]
    rfl
  have smoothAngle : Continuous (fun θ => Rl (e.1,θ)) := continuousOn_univ.mp
    (sRl.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨he.1,h⟩))
  have reflected := longitudinalPrimitive_reflect hp (c := fun z => (Z z).snd) (m := m) (F := Rl) (z := e.1) ca
    (pm e.1 he.1) smoothAngle (perL e.1 he.1).1 (perL e.1 he.1).2
    (fun θ => pRl (e.1,θ) ⟨he.1,mem_univ _⟩) e.2
  have he' : soundProfileInputReflect e ∈ Ω := ⟨⟨he.1.1,mem_univ _⟩,mem_univ _⟩
  exact (primitive _ he').trans (reflected.trans (congrArg soundStateReflect (primitive e he).symm))

end ChaplyginBlowup.Seed
