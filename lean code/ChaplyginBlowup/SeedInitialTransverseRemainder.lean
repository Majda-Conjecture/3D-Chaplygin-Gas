import ChaplyginBlowup.SoundProfileClosedRecursionStep
import ChaplyginBlowup.CylindricalJets

/-! At the initial time the selected transverse correction has zero values
and zero spatial derivatives. Only its projected transport force contributes
to the difference of the two actual remainders. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem slice_linearization {S : Set SpaceTime} {Z : SpaceTime → SoundState}
    {A : SoundProfile} {z : SpaceTime} {θ : ℝ} (hz : S ∈ 𝓝 z)
    (hA : DifferentiableAt ℝ A (z,θ)) :
    profileLinearized Z A (z,θ) = soundJetLinearizationWithin S Z (fun y => A (y,θ)) z := by
  have h : HasFDerivAt (fun y => A (y,θ)) (profileSlowJet A (z,θ)) z :=
    hA.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z θ)
  unfold profileLinearized soundJetLinearizationWithin
  rw [fderivWithin_of_mem_nhds hz,fderivWithin_of_mem_nhds hz]
  rw [h.fderiv]

private theorem initial_slice_jet {T : ℝ} (hT : 0 < T) {q : SpaceTime → Space}
    {Z : SpaceTime → SoundState} {x : Space} {r : Space} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let z : SpaceTime := (0,x)
    ContDiffOn ℝ ∞ q S → (∀ y, q (0,y) = 0) →
    fderivWithin ℝ q S z (1,(Z z).fst) = r →
    soundJetLinearizationWithin S Z (fun y => (q y,0)) z = (r,0) := by
  intro S z hq hZero hRate
  let D := fderivWithin ℝ q S z
  have hz : z ∈ S := ⟨⟨le_rfl,hT.le⟩,mem_univ x⟩
  have hU := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ (E := Space) (𝕜 := ℝ))
  have hD (d : SpaceTime) : fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z d = (D d,0) := by
    have hj := ((hq.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
      (hasFDerivWithinAt_const (0:ℝ) z S)).fderivWithin (hU z hz)
    rw [hj]; rfl
  have hx (e : Space) : D (0,e) = 0 := by
    have h := congrArg (fun A : Space →L[ℝ] Space => A e)
      (fderiv_spaceSlice (hq.differentiableOn (by simp)) hz.1 x)
    change fderiv ℝ (fun y => q (0,y)) x e = D (0,e) at h
    rw [show (fun y => q (0,y)) = (fun _ => (0:Space)) from funext hZero,(hasFDerivAt_const (𝕜 := ℝ) (0:Space) x).fderiv] at h
    exact h.symm
  have htm : D (1,0) = r := by
    change D (1,(Z z).fst) = r at hRate
    rw [show ((1:ℝ),(Z z).fst) = (1,0)+(0,(Z z).fst) by simp,map_add,hx,add_zero] at hRate
    exact hRate
  unfold soundJetLinearizationWithin soundJetResidual
  dsimp only
  rw [show (q z,(0:ℝ)) = (0:SoundState) from Prod.ext (hZero x) rfl,map_zero,LinearMap.zero_apply,add_zero,hD,htm]
  suffices soundSpaceOperator (Z z) (fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z) = 0 by rw [this,add_zero]
  apply Prod.ext
  · change (fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z (0,(Z z).fst)).fst - (Z z).snd •
        (∑ i : Fin 3, (fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z (0,axis i)).snd • axis i) = 0
    simp only [hD,hx,zero_smul,Finset.sum_const_zero,smul_zero,sub_zero]
  · change (fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z (0,(Z z).fst)).snd - (Z z).snd *
        (∑ i : Fin 3, (fderivWithin ℝ (fun y => (q y,(0:ℝ))) S z (0,axis i)).fst i) = 0
    simp [hD,hx]

/-- Across the closed cylinder, the difference of the two actual remainders
is the linearization of the transverse field in the same step. -/
theorem ClosedProfileStepEquations.remainder_difference_on_slab {T p : ℝ} {n : ℕ}
    {Z M : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {K K' : Set Space}
    (step : ClosedProfileStepEquations T p n Z M m V κ P K K') (hT : 0 < T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ (V n) Ω →
    ∃ Rt Rl : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧ ContDiffOn ℝ ∞ Rl Ω ∧
      EqOn Rt (fun e =>
        let A (w : SpaceTime × ℝ) := M w.1 + V n w
        profileLinearized Z A e + profileKnownForce n (m e.1) V e +
          (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0))
        ((Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ∧
      (∀ e ∈ Ω, fderivWithin ℝ (fun y => κ (y,e.2)) S e.1 (1,(Z e.1).fst) =
        Ray.amplitudeRhs (velocityJacobian (fun y => (Z y).fst) e.1) (m e.1) (κ e) -
          phaseTransverse (m e.1) (Rt e).fst) ∧
      (∀ e ∈ Ω, P e = -phaseAcousticInverse (Z e.1).snd (m e.1)
        (Angle.normalizedPrimitive p (fun θ => Rl (e.1,θ)) e.2)) ∧
      (∀ z ∈ S, Function.Periodic (fun θ => Rl (z,θ)) p ∧
        Angle.averageOf p (fun θ => Rl (z,θ)) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∉ K', ∀ θ, Rl ((t,x),θ) = 0) ∧
      ∀ θ, EqOn (fun z => Rl (z,θ)) (fun z => Rt (z,θ)+
        soundJetLinearizationWithin S Z (fun y => (κ (y,θ),(0:ℝ))) z) S := by
  intro S Ω hZ hM hV
  obtain ⟨hκ,_,Rt,Rl,hRt,hRl,hrt,hrl,_,hper,_,hoff,hRate,hP⟩ := step
  refine ⟨Rt,Rl,hRt,hRl,hrt,hRate,hP,hper,hoff,?_⟩
  intro θ
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let A (e : SpaceTime × ℝ) := M e.1 + V n e
  let B (e : SpaceTime × ℝ) : SoundState := (κ e,0)
  let Bθ (y : SpaceTime) := B (y,θ)
  have hA : ContDiffOn ℝ ∞ A Ω :=
    (hM.comp contDiff_fst.contDiffOn (fun _ he => he.1)).add hV
  have hB : ContDiffOn ℝ ∞ B Ω := hκ.prodMk contDiffOn_const
  have hEmb : MapsTo (fun y : SpaceTime => (y,θ)) S Ω := fun _ hy => ⟨hy,mem_univ θ⟩
  have hSlice (f : SoundProfile) (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun y => f (y,θ)) S :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn hEmb
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hCl : S = closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ]
  have hOp : EqOn (fun y => Rl (y,θ))
      (fun y => Rt (y,θ)+soundJetLinearizationWithin S Z Bθ y) O := by
    intro y hy
    let e := (y,θ)
    have he : e ∈ O ×ˢ (univ : Set ℝ) := ⟨hy,mem_univ θ⟩
    have hNear : Ω ∈ 𝓝 e := mem_of_superset ((hO.prod isOpen_univ).mem_nhds he) (prod_mono hOS Subset.rfl)
    have hdA := hA.differentiableOn (by simp) e ⟨hOS hy,mem_univ θ⟩ |>.differentiableAt hNear
    have hdB := hB.differentiableOn (by simp) e ⟨hOS hy,mem_univ θ⟩ |>.differentiableAt hNear
    have hSplit : profileLinearized Z (fun w => A w+B w) e =
        profileLinearized Z A e+profileLinearized Z B e := by
      simp only [profileLinearized,profileSlowJet,soundJetResidual,fderiv_fun_add hdA hdB,
        add_comp,add_apply,map_add,LinearMap.add_apply]
      abel
    have hAB : (fun w : SpaceTime × ℝ => V n w+M w.1+(κ w,0)) = (fun w => A w+B w) := by
      funext w
      rw [add_comm (V n w)]
    have hJ := slice_linearization (Filter.mem_of_superset (hO.mem_nhds hy) hOS) hdB (Z := Z)
    change Rl e = Rt e + soundJetLinearizationWithin S Z Bθ y
    rw [hrl he,hrt he]
    dsimp only
    rw [hAB,hSplit]
    change profileLinearized Z A e + profileLinearized Z B e + _ + _ = profileLinearized Z A e + _ + _ + _
    rw [hJ]
    abel
  exact Set.EqOn.of_subset_closure hOp (hSlice Rl hRl).continuousOn
    ((hSlice Rt hRt).continuousOn.add (soundJetLinearizationWithin_continuousOn
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hZ (hSlice B hB))) hOS hCl.subset

/-- At the initial face, form the longitudinal remainder from the actual
transverse forcing before solving for any higher derivative of κ. Both
remainders below are the witnesses inside the given closed recursion step. -/
theorem ClosedProfileStepEquations.initial_remainders {T p : ℝ} {n : ℕ}
    {Z M : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {K K' : Set Space}
    (step : ClosedProfileStepEquations T p n Z M m V κ P K K') (hT : 0 < T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ (V n) Ω →
    (∀ x θ, κ ((0,x),θ) = 0) →
    ∃ Rt Rl : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧ ContDiffOn ℝ ∞ Rl Ω ∧
      EqOn Rt (fun e =>
        let A (w : SpaceTime × ℝ) := M w.1 + V n w
        profileLinearized Z A e + profileKnownForce n (m e.1) V e +
          (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0))
        ((Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) ∧
      (∀ e ∈ Ω, fderivWithin ℝ (fun y => κ (y,e.2)) S e.1 (1,(Z e.1).fst) =
        Ray.amplitudeRhs (velocityJacobian (fun y => (Z y).fst) e.1) (m e.1) (κ e) -
          phaseTransverse (m e.1) (Rt e).fst) ∧
      (∀ e ∈ Ω, P e = -phaseAcousticInverse (Z e.1).snd (m e.1)
        (Angle.normalizedPrimitive p (fun θ => Rl (e.1,θ)) e.2)) ∧
      ∀ x θ, let z : SpaceTime := (0,x)
        Rl (z,θ) = Rt (z,θ) + (-(phaseTransverse (m z) (Rt (z,θ)).fst),0) := by
  intro S Ω hZ hM hV hκ₀
  obtain ⟨Rt,Rl,hRt,hRl,hrt,hRate,hP,_,_,difference⟩ :=
    ClosedProfileStepEquations.remainder_difference_on_slab step hT hZ hM hV
  refine ⟨Rt,Rl,hRt,hRl,hrt,hRate,hP,?_⟩
  intro x θ z
  have hz : z ∈ S := ⟨⟨le_rfl,hT.le⟩,mem_univ x⟩
  have hClosed := difference θ hz
  have hEmb : MapsTo (fun y : SpaceTime => (y,θ)) S Ω := fun _ hy => ⟨hy,mem_univ θ⟩
  have hκ : ContDiffOn ℝ ∞ κ Ω := step.1
  have hRate₀ := hRate (z,θ) ⟨hz,mem_univ θ⟩
  have h0 := hκ₀ x θ
  change κ (z,θ) = 0 at h0
  simp only [h0,Ray.amplitudeRhs,map_zero,neg_zero,inner_zero_right,mul_zero,zero_div,zero_smul,
    add_zero,zero_sub] at hRate₀
  have hq := hκ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hEmb
  exact hClosed.trans (congrArg (Rt (z,θ)+·)
    (initial_slice_jet hT (Z := Z) hq (fun y => hκ₀ y θ) hRate₀))

end ChaplyginBlowup.Seed
