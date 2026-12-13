import ChaplyginBlowup.SeedTransverseCancelledField
import ChaplyginBlowup.SeedProjectedMeanCancellation

/-! Recover the unprojected velocity remainder from the same physical
force as the transverse equation. The two restored terms involve only
the incoming profile and the background, on the full closed slab. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem raw_velocity_from_cancelled_input {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {Z L F : SpaceTime → SoundState} {m : SpaceTime → Space} {before : ℕ → SoundProfile} {Rt : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let f := cancelledTransverseInput S n Z F L m before
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ m S →
    (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (before k) Ω) → ContDiffOn ℝ ∞ Rt Ω →
    EqOn (soundJetLinearizationWithin S Z L) F S →
    EqOn Rt (fun e => let A (y : SpaceTime × ℝ) := L y.1+before n y
      profileLinearized Z A e+profileKnownForce n (m e.1) before e+
        (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0))
      (O ×ˢ (univ : Set ℝ)) →
    EqOn (fun e => (Rt e).fst) (fun e => f e+
      (((fderivWithin ℝ (before n) Ω e) ((1,v e.1),0)).fst+
        (velocityJacobian v e.1).adjoint (before n e).fst)) Ω := by
  intro S O Ω v f sZ sL sF sm reg sRt mean raw
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have sub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono os Subset.rfl
  have dense : Ω ⊆ closure (O ×ˢ (univ : Set ℝ)) := by
    simp only [Ω,O,S,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have liftSpatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : SpaceTime → E}
      (sg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => g e.1) Ω :=
    sg.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  have sn := reg n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have s1 := reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  let J := velocityJacobian v
  let ad := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have sj : ContDiffOn ℝ ∞ J S := (closedSlab_spatialJacobian_time_derivative hT sZ.fst).1
  have sa : ContDiffOn ℝ ∞ (fun z => (J z).adjoint) S := ad.contDiff.comp_contDiffOn sj
  have sk := (liftSpatial (sj.sub sa)).clm_apply sn.fst
  have sg := profile_slice_gradient_contDiffOn hT ((liftSpatial sZ.snd).mul sn.snd)
  have si := (meanProfileIntegrandWithin_contDiffOn hs hn sm reg).fst
  have sfst := (liftSpatial (sm.inner ℝ sL.fst)).smul
    (((s1.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst)
  have sf : ContDiffOn ℝ ∞ f Ω := (sk.sub sg).add ((si.add (liftSpatial sF.fst)).add sfst)
  have sv : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => (((1,v e.1):SpaceTime),(0:ℝ))) Ω :=
    (contDiffOn_const.prodMk (liftSpatial sZ.fst)).prodMk contDiffOn_const
  have sD := ((sn.fderivWithin ho (m := ∞) (by simp)).clm_apply sv).fst
  refine Set.EqOn.of_subset_closure ?_ sRt.fst.continuousOn
    (sf.add (sD.add ((liftSpatial sa).clm_apply sn.fst))).continuousOn sub dense
  intro e he
  have op := (isOpen_Ioo.prod isOpen_univ).mem_nhds he.1
  have near : S ∈ 𝓝 e.1 := mem_of_superset op os
  have near' : Ω ∈ 𝓝 e := prod_mem_nhds near Filter.univ_mem
  have dn := (sn.differentiableOn (by simp) e (sub he)).differentiableAt near'
  have dZ := (sZ.differentiableOn (by simp) e.1 (os he.1)).differentiableAt near
  have dL := (sL.differentiableOn (by simp) e.1 (os he.1)).differentiableAt near
  have split' := profileLinearized_mean_add_on_interior (θ := e.2) near Z L (before n) dL dn
  have linear : profileLinearized Z (before n) e = soundLinearization v (fun z => (Z z).snd)
      (fun z => (before n (z,e.2)).fst) (fun z => (before n (z,e.2)).snd) e.1 :=
    profileLinearized_eq_slice dZ.fst dZ.snd dn
  have dn' : DifferentiableAt ℝ (before n) (e.1,e.2) := dn
  have dslow : HasFDerivAt (fun z : SpaceTime => before n (z,e.2))
      ((fderiv ℝ (before n) e).comp (inl ℝ SpaceTime ℝ)) e.1 :=
    dn'.hasFDerivAt.comp e.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) e.1 e.2)
  have material : materialDerivative v (fun z => (before n (z,e.2)).fst) e.1 =
      ((fderiv ℝ (before n) e) ((1,v e.1),0)).fst :=
    congrArg (fun B : SpaceTime →L[ℝ] Space => B (1,v e.1)) dslow.fst.fderiv
  have grad : spatialGradient (fun y => (Z y).snd*(before n (y,e.2)).snd) e.1 =
      gradient (fun x => (Z (e.1.1,x)).snd*(before n ((e.1.1,x),e.2)).snd) e.1.2 :=
    spatialGradient_slice (u := fun y => (Z y).snd*(before n (y,e.2)).snd)
      (dZ.snd.mul dslow.snd.differentiableAt)
  have actual := raw he
  change Rt e = profileLinearized Z (fun y => L y.1+before n y) e+
    profileKnownForce n (m e.1) before e+
    (⟪m e.1,(L e.1+before n e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0) at actual
  rw [split',mean (os he.1),linear] at actual
  change (Rt e).fst = f e+(((fderivWithin ℝ (before n) Ω e) ((1,v e.1),0)).fst+
    (velocityJacobian v e.1).adjoint (before n e).fst)
  rw [actual]
  dsimp only [f,cancelledTransverseInput,soundLinearization,Prod.fst_add]
  rw [material,grad,fderivWithin_of_mem_nhds near',meanProfileIntegrandWithin_eq_open near]
  simp only [Prod.fst_add,sub_apply,profileAngleDerivative,
    fderivWithin_of_mem_nhds near',Prod.mk.eta,v]
  have splitInner := inner_add_right (𝕜 := ℝ) (m e.1) (L e.1).fst (before n e).fst
  rw [splitInner,add_smul]
  abel

end ChaplyginBlowup.Seed
