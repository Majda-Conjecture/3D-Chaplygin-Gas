import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.ProjectedSoundProfiles

/-! General-layer readout of the remainder furnished by the closed-slab
transverse step. Follow the actual labels to extend the two physical
component identities to the end faces. The transverse material equation
removes the extra time derivative of its unknown. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

private theorem spatialSliceJacobian_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {u : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ (fun z : SpaceTime => fderiv ℝ (fun x => u (z.1,x)) z.2) S := by
  intro S hu
  refine ((hu.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inr ℝ ℝ Space))).congr ?_
  exact fun z hz => fderiv_spaceSlice (hu.differentiableOn (by simp)) hz.1 z.2

theorem longitudinalRemainder_components_on_closedLabels {T : ℝ} (hT : 0 < T)
    (v m X : SpaceTime → Space) (c : SpaceTime → ℝ) (κ : SpaceTime × ℝ → Space)
    (R R' : SoundProfile) {K : Set Space} :
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) := (v z,c z)
    let B (e : SpaceTime × ℝ) : SoundState := (κ e,0)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ κ Ω →
    ContinuousOn m S → ContinuousOn X S → ContinuousOn R Ω → ContinuousOn R' Ω →
    (∀ t ∈ I, ∀ y ∈ K, m (t,X (t,y)) ≠ 0) →
    EqOn R' (fun e => R e+profileLinearized Z B e) (O ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun a => κ (a,θ)) z =
        Ray.amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))-phaseTransverse (m z) (R (z,θ)).fst) →
    ∀ t ∈ I, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      (R' (z,θ)).fst = phaseLongitudinal (m z) (R (z,θ)).fst+
        (2:ℝ) • phaseLongitudinal (m z) (velocityJacobian v z (κ (z,θ))) ∧
      (R' (z,θ)).snd = (R (z,θ)).snd+
        (fderiv ℝ (fun a => c (t,a)) z.2 (κ (z,θ))-c z*spatialDivergence (fun a => κ (a,θ)) z) := by
  intro I O S Ω Z B sv sc sk cm cX cR cR' nz read rate t ht y hy θ z
  let path (s : ℝ) : SpaceTime := (s,X (s,y))
  let k (a : SpaceTime) := κ (a,θ)
  let U (s : ℝ) := R (path s,θ)
  let V (s : ℝ) := R' (path s,θ)
  let a (s : ℝ) := m (path s)
  let J (s : ℝ) := velocityJacobian v (path s) (k (path s))
  let C (s : ℝ) := fderiv ℝ (fun x => c (s,x)) (path s).2 (k (path s))
  let divK (s : ℝ) := spatialDivergence k (path s)
  have cp : ContinuousOn path I := continuous_id.continuousOn.prodMk (cX.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,mem_univ _⟩))
  have pm : MapsTo path I S := fun _ hs => ⟨hs,mem_univ _⟩
  have pm' : MapsTo (fun s => (path s,θ)) I Ω := fun s hs => ⟨pm hs,mem_univ θ⟩
  have cU : ContinuousOn U I := cR.comp (cp.prodMk continuousOn_const) pm'
  have cV : ContinuousOn V I := cR'.comp (cp.prodMk continuousOn_const) pm'
  have ca : ContinuousOn a I := cm.comp cp pm
  have skθ : ContDiffOn ℝ ∞ k S := sk.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hs => ⟨hs,mem_univ θ⟩)
  have ck := skθ.continuousOn.comp cp pm
  have cJ : ContinuousOn J I := ((spatialSliceJacobian_contDiffOn hT sv).continuousOn.comp cp pm).clm_apply ck
  have cC : ContinuousOn C I := ((spatialSliceJacobian_contDiffOn hT sc).continuousOn.comp cp pm).clm_apply ck
  have cK : ContinuousOn divK I := by
    change ContinuousOn (fun s : ℝ => ∑ i : Fin 3,
      (fderiv ℝ (fun x => k ((path s).1,x)) (path s).2 (axis i)) i) I
    apply continuousOn_finsetSum Finset.univ
    intro i _
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      (((spatialSliceJacobian_contDiffOn hT skθ).continuousOn.comp cp pm).clm_apply (continuousOn_const (c := axis i)))
  have clong (f : ℝ → Space) (hf : ContinuousOn f I) :
      ContinuousOn (fun s => phaseLongitudinal (a s) (f s)) I := by
    refine (((ca.inner (𝕜 := ℝ) hf).div (ca.norm.pow 2)
      (fun s hs => pow_ne_zero _ (norm_ne_zero_iff.mpr (nz s hs y hy)))).smul ca).congr ?_
    exact fun s _ => phaseLongitudinal_apply (a s) (f s)
  let rhs (s : ℝ) : SoundState := (phaseLongitudinal (a s) (U s).fst+(2:ℝ) • phaseLongitudinal (a s) (J s),
    (U s).snd+(C s-c (path s)*divK s))
  have crhs : ContinuousOn rhs I := ((clong _ cU.fst).add ((clong J cJ).const_smul (2:ℝ))).prodMk
    (cU.snd.add (cC.sub ((sc.continuousOn.comp cp pm).mul cK)))
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have op : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have eqInterior : EqOn V rhs (Ioo 0 T) := by
    intro s hs
    let q := path s
    have hq : q ∈ O := ⟨hs,mem_univ _⟩
    have he : (q,θ) ∈ O ×ˢ (univ : Set ℝ) := ⟨hq,mem_univ θ⟩
    have vd := ((sv.mono os).differentiableOn (by simp) q hq).differentiableAt (op.mem_nhds hq)
    have cd := ((sc.mono os).differentiableOn (by simp) q hq).differentiableAt (op.mem_nhds hq)
    have bd : DifferentiableAt ℝ B (q,θ) :=
      (((sk.prodMk contDiffOn_const).mono (prod_mono os Subset.rfl)).differentiableOn (by simp) (q,θ) he)
        |>.differentiableAt ((op.prod isOpen_univ).mem_nhds he)
    have hlin : profileLinearized Z B (q,θ) = soundLinearization v c k 0 q :=
      profileLinearized_eq_slice vd cd bd
    have hG : spatialGradient (fun x => c x*(0:SpaceTime → ℝ) x) q = 0 := by simp [spatialGradient]
    have dC : fderiv ℝ c q (0,k q)= C s := by
      have der := (cd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
      exact (congrArg (fun L : Space →L[ℝ] ℝ => L (k q)) der).symm
    have both := (read he).trans (congrArg (fun H : SoundState => R (q,θ)+H) hlin)
    apply Prod.ext
    · change (R' (q,θ)).fst = _
      rw [both]
      change (U s).fst+(materialDerivative v k q+J s-spatialGradient (fun x => c x*(0:SpaceTime → ℝ) x) q)=_
      have hAmp : Ray.amplitudeRhs (velocityJacobian v q) (m q) (k q) =
          -(J s)+(2:ℝ) • phaseLongitudinal (a s) (J s) := by
        rw [Ray.amplitudeRhs,phaseLongitudinal_apply,smul_smul]
        dsimp only [J,k,a,q]
        congr 1
        rw [mul_div_assoc]
      rw [hG,sub_zero,show materialDerivative v k q = _ from rate s hs y hy θ,hAmp,
        phaseTransverse,sub_apply,one_apply_eq_self]
      change _ = phaseLongitudinal (a s) (U s).fst+(2:ℝ) • phaseLongitudinal (a s) (J s)
      dsimp only [a,U,J,k,q]
      abel
    · change (R' (q,θ)).snd = _
      rw [both]
      change (U s).snd+(materialDerivative v (0:SpaceTime → ℝ) q+fderiv ℝ c q (0,k q)-
        c q*spatialDivergence k q-(0:ℝ)*spatialDivergence v q) = _
      have zeroRate : materialDerivative v (0:SpaceTime → ℝ) q = 0 := by simp [materialDerivative]
      simp only [zeroRate,zero_add,dC,zero_mul,sub_zero,rhs,divK,q]
  have eq := EqOn.of_subset_closure (s := Ioo (0:ℝ) T) (t := I) eqInterior cV crhs
    Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end ChaplyginBlowup.Acoustic
