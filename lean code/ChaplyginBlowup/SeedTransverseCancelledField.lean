import ChaplyginBlowup.SeedTransverseClosedReadout
import ChaplyginBlowup.SeedFiniteTransverseSpatialBudget

/-! The transverse source after the parallel velocity has been cancelled.
The formula holds on the closed cylinder for the same zero-Cauchy mean
and the same transverse transport. All slow and angular derivatives may
therefore be taken after the cancellation. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem profile_spatial_fderiv_within {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : SpaceTime × ℝ → E} :
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    DifferentiableOn ℝ f Ω → ∀ e ∈ Ω,
      fderiv ℝ (fun x => f ((e.1.1,x),e.2)) e.1.2 =
        (fderivWithin ℝ f Ω e).comp ((inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)) := by
  intro Ω sf e he
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have embed : HasFDerivAt (fun x : Space => ((e.1.1,x),e.2)) inc e.1.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) e.1.1 e.1.2).prodMk (hasFDerivAt_const (𝕜 := ℝ) e.2 e.1.2)
  have maps : ∀ᶠ x : Space in nhds e.1.2, ((e.1.1,x),e.2) ∈ Ω :=
    Eventually.of_forall fun x => ⟨⟨he.1.1,mem_univ x⟩,mem_univ _⟩
  exact ((sf e he).hasFDerivWithinAt.comp_hasFDerivAt e.1.2 embed maps).fderiv

theorem profile_slice_gradient_contDiffOn {T : ℝ} (hT : 0 < T) {f : SpaceTime × ℝ → ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ f Ω →
      ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => gradient (fun x => f ((e.1.1,x),e.2)) e.1.2) Ω := by
  intro S Ω sf
  let inc : Space →L[ℝ] SpaceTime × ℝ := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have hs : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have slices : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => fderiv ℝ (fun x => f ((e.1.1,x),e.2)) e.1.2) Ω := by
    apply ((sf.fderivWithin hs (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
    intro e he
    exact profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (sf.differentiableOn (by simp)) e he
  exact (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn slices

def cancelledTransverseInput (S : Set SpaceTime) (k : ℕ) (Z F L : SpaceTime → SoundState)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (e : SpaceTime × ℝ) : Space :=
  let v (z : SpaceTime) := (Z z).fst
  let J := velocityJacobian v e.1
  let σ (x : Space) := (Z (e.1.1,x)).snd*(V k ((e.1.1,x),e.2)).snd
  let Ω := S ×ˢ (univ : Set ℝ)
  (J-J.adjoint) (V k e).fst - gradient σ e.1.2 +
    ((meanProfileIntegrandWithin S k m V e).fst+(F e.1).fst+
      ⟪m e.1,(L e.1).fst⟫_ℝ • ((fderivWithin ℝ (V 1) Ω e) (0,1)).fst)

theorem ClosedProfileStepEquations.cancelled_transverse_source {T p : ℝ} (hT : 0 < T)
    {k : ℕ} (hk : 1 ≤ k) {Z F L : SpaceTime → SoundState} {m : SpaceTime → Space}
    {before : ℕ → SoundProfile} {κ : SpaceTime × ℝ → Space} {U : SoundProfile} {J J' : Set Space}
    (step : ClosedProfileStepEquations T p k Z L m before κ U J J') :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let f := cancelledTransverseInput S k Z F L m before
    let G (e : SpaceTime × ℝ) := -(phaseTransverse (m e.1) (f e))
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S →
    (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before j) Ω) →
    (∀ e ∈ Ω, ∃ c : ℝ, (before k e).fst = c • m e.1) →
    EqOn (soundJetLinearizationWithin S Z L) F S →
    EqOn F (fun z => -averageOf p (fun θ => profileKnownForce k (m z) before (z,θ)+
      (⟪m z,(before k (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    ContDiffOn ℝ ∞ f Ω ∧ ContDiffOn ℝ ∞ G Ω ∧
    (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
      Ray.amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)+G e) ∧
    ∃ Rt : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧
      (∀ t ∈ Icc 0 T, ∀ x ∉ J, ∀ θ, Rt ((t,x),θ) = 0) ∧
      EqOn Rt (fun e => let A (q : SpaceTime × ℝ) := L q.1+before k q
        profileLinearized Z A e+profileKnownForce k (m e.1) before e+
          (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) (O ×ˢ (univ : Set ℝ)) ∧
      EqOn (fun e => -(phaseTransverse (m e.1) (Rt e).fst)) G Ω := by
  intro S O Ω v f G sZ sm hn move sF sL reg par eq form
  have sj := reg k (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩)
  have s1 := reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,hk⟩)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : SpaceTime → E}
      (sw : ContDiffOn ℝ ∞ w S) : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => w e.1) Ω :=
    sw.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  let A := velocityJacobian v
  let ad := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have sA : ContDiffOn ℝ ∞ A S := (closedSlab_spatialJacobian_time_derivative hT sZ.fst).1
  have sSk := (lift (sA.sub (ad.contDiff.comp_contDiffOn sA))).clm_apply sj.fst
  have sGrad := profile_slice_gradient_contDiffOn hT ((lift sZ.snd).mul sj.snd)
  have sSrc := (meanProfileIntegrandWithin_contDiffOn hs hk sm reg).fst
  have sFast := (lift (sm.inner ℝ sL.fst)).smul
    (((s1.fderivWithin (hs.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst)
  have sf : ContDiffOn ℝ ∞ f Ω := (sSk.sub sGrad).add ((sSrc.add (lift sF.fst)).add sFast)
  obtain ⟨Rt',_,rate',read⟩ :=
    ClosedProfileStepEquations.transverse_from_actual_mean step sZ sm hn move sL sj par eq form
  obtain ⟨_,_,Rt,_,sRt,_,raw,_,_,_,off,_,rate,_⟩ := step
  have same (e : SpaceTime × ℝ) (he : e ∈ Ω) :
      phaseTransverse (m e.1) (Rt e).fst = phaseTransverse (m e.1) (Rt' e).fst := by
    simpa only [sub_right_inj] using (rate e he).symm.trans (rate' e he)
  have fixed : EqOn (fun e => -(phaseTransverse (m e.1) (Rt e).fst)) G Ω := by
    intro e he
    have h := transverse_forcing_on_closed_slab hT k hk m Z F L before Rt e.2 sZ sm hn sL sF sRt reg
      (fun z hz => (same (z,e.2) ⟨⟨Ioo_subset_Icc_self hz.1,hz.2⟩,mem_univ _⟩).trans
        (read (z,e.2) ⟨hz,mem_univ _⟩)) he.1
    dsimp only at h
    rw [parallel_skew_apply (hn e.1 he.1) (par e he)] at h
    exact congrArg Neg.neg h
  refine ⟨sf,((lift (phaseTransverse_contDiffOn sm hn)).clm_apply sf).neg,?_,Rt,sRt,off,raw,fixed⟩
  intro e he
  rw [← fixed he]
  exact (rate e he).trans (sub_eq_add_neg _ _)

end ChaplyginBlowup.Seed
