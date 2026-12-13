import ChaplyginBlowup.SoundProfileHigherPhaseGraphFirstJets
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! The fast derivative of the first wave is the exact leading center
matrix; the higher profiles pay only the inverse-frequency remainder. -/

noncomputable section
open Set Filter Finset ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

set_option maxRecDepth 13000 in
set_option maxHeartbeats 24000000 in
theorem ClosedSoundProfilePrefix.closed_center_spatial_velocity_error
    {T aw R Peak freq Dphase : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T aw R N N X normal K (fun w => (v w,c w)) φ amp
      (fun w => (f w.2 • a w.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
    let Z (w : SpaceTime) := (v w,c w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let C := ((Finset.Icc 2 N).card:ℝ)*(‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r)
    let fast (t : ℝ) :=
      (fderiv ℝ (fun y => φ (t,y)) 0).smulRight (deriv f (freq*φ (t,0)) • a (t,0))
    ContDiffOn ℝ ∞ (fun w => (v w,c w)) S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ a S →
    ContDiff ℝ ∞ f → f 0 = 0 → (∀ t ∈ I, φ (t,0) = 0) →
    (∀ t ∈ Ioo (0:ℝ) T, ‖fderiv ℝ φ (t,0)‖ ≤ Dphase) →
    ContDiffOn ℝ ∞ Z S ∧ ∀ t ∈ I,
      ‖fderiv ℝ (fun x => (Z (t,x)).fst) 0-fderiv ℝ (fun x => v (t,x)) 0-fast t‖ ≤
        (5*C)*(1+Dphase)*freq⁻¹ := by
  intro I S V Z Bword C fast hOld hφ ha hF hF₀ origin phaseBound
  let phase (w : SpaceTime) := (w,freq*φ w)
  let H (w : SpaceTime) := ∑ i ∈ Finset.Icc 2 N, (freq⁻¹)^i • V i (phase w)
  let A (w : SpaceTime) : Space := freq⁻¹ • (f (freq*φ w) • a w)
  let J := inr ℝ ℝ Space
  have hsPhase : ContDiffOn ℝ ∞ phase S := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hZ : ContDiffOn ℝ ∞ Z S := hOld.add (ContDiffOn.sum fun i hi =>
    (((P.completedStateWords hT hAmp i hi).1.comp hsPhase
      (fun _ hw => ⟨hw,mem_univ _⟩)).const_smul ((freq⁻¹)^i)))
  have decomp (w : SpaceTime) : (Z w).fst = v w+A w+(H w).fst := by
    have cover : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    unfold Z H
    rw [cover,Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp [V,phase,phaseGraph,P.mean_first_zero,P.first_eq,A,add_assoc]
  have hf₀ := zero_lt_one.trans_le hf
  let e (t : ℝ) := ‖fderiv ℝ (fun x => (Z (t,x)).fst) 0-fderiv ℝ (fun x => v (t,x)) 0-fast t‖
  have eInside (t : ℝ) (ht : t ∈ Ioo 0 T) : e t ≤ (5*C)*(1+Dphase)*freq⁻¹ := by
    let w : SpaceTime := (t,0)
    let y (x : Space) : SpaceTime := (t,x)
    have hti : t ∈ I := Ioo_subset_Icc_self ht
    have near : S ∈ 𝓝 w := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show w ∈ Ioo 0 T ×ˢ (univ : Set Space) from ⟨ht,mem_univ _⟩)) (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have lift : HasFDerivAt y J 0 := by
      have eq : (fun x : Space => (t,0)+J x) = y := by
        funext x
        change (t+0,0+x) = (t,x)
        rw [add_zero,zero_add]
      rw [← eq]
      exact (J.hasFDerivAt (x := 0)).const_add (t,0)
    let φs (x : Space) := φ (y x)
    let aslice (x : Space) := a (y x)
    let vs (x : Space) := v (y x)
    have pa : HasFDerivAt φs ((fderiv ℝ φ w).comp J) 0 :=
      ((hφ.contDiffAt near).differentiableAt (by simp)).hasFDerivAt.comp 0 lift
    have aa : HasFDerivAt aslice ((fderiv ℝ a w).comp J) 0 :=
      ((ha.contDiffAt near).differentiableAt (by simp)).hasFDerivAt.comp 0 lift
    have pv : HasFDerivAt vs ((fderiv ℝ v w).comp J) 0 :=
      ((hOld.fst.contDiffAt near).differentiableAt (by simp)).hasFDerivAt.comp 0 lift
    have aFirst : HasFDerivAt (A ∘ y) (fast t) 0 := by
      let p (x : Space) := freq*φs x
      let Lφ : Space →L[ℝ] ℝ := (fderiv ℝ φ w).comp J
      let La : Space →L[ℝ] Space := (fderiv ℝ a w).comp J
      let L := (deriv f (p 0)) • (freq • Lφ)
      have hp : HasFDerivAt p (freq • Lφ) 0 := pa.const_smul freq
      have hAngle : HasDerivAt f (deriv f (p 0)) (p 0) :=
        (hF.differentiable (by simp) _).hasDerivAt
      have fc : HasFDerivAt (f ∘ p) L 0 := hAngle.comp_hasFDerivAt 0 hp
      have hDeriv : HasFDerivAt (A ∘ y) (freq⁻¹ • (f (p 0) • La+L.smulRight (a w))) 0 :=
        (fc.smul aa).const_smul freq⁻¹
      have zero : p 0 = 0 := by dsimp only [p,φs,y]; rw [origin t hti,mul_zero]
      have zLa : f (p 0) • La = 0 := by rw [zero,hF₀]; exact zero_smul ℝ La
      have he : freq⁻¹ • (f (p 0) • La+L.smulRight (a w)) = fast t := by
        rw [zLa,zero_add]
        apply ContinuousLinearMap.ext
        intro u
        have hx : fderiv ℝ (fun x => φ (t,x)) 0 = Lφ := pa.fderiv
        simp only [fast,hx,L,p,φs,y,w,smulRight_apply,smul_apply,smul_eq_mul,smul_smul]
        congr 1
        field_simp [hf₀.ne']
      rwa [he] at hDeriv
    obtain ⟨hH,_,hGradH⟩ := P.higherPhaseGraph_firstJets hT hf hPeak hAmp t ht (0:Space)
      ((hφ.contDiffAt near).differentiableAt (by simp)) (phaseBound t ht)
    have hH' : HasFDerivAt (fun x => (H (y x)).fst)
        ((fst ℝ Space ℝ).comp ((fderiv ℝ H w).comp J)) 0 :=
      ((fst ℝ Space ℝ).hasFDerivAt.comp w hH.hasFDerivAt).comp 0 lift
    have bound : ‖(fst ℝ Space ℝ).comp ((fderiv ℝ H w).comp J)‖ ≤ (5*C)*(1+Dphase)*freq⁻¹ :=
      (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_fst_le _ _ _)).trans
        ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space)).trans hGradH)))
    have sumDeriv : HasFDerivAt (fun x => v (y x)+A (y x)+(H (y x)).fst)
        ((fderiv ℝ v w).comp J+fast t+(fst ℝ Space ℝ).comp ((fderiv ℝ H w).comp J)) 0 :=
      (pv.add aFirst).add hH'
    have oldDeriv : fderiv ℝ (fun x => v (y x)) 0 = (fderiv ℝ v w).comp J := pv.fderiv
    unfold e
    rw [show (fun x => (Z (t,x)).fst) = fun x => v (y x)+A (y x)+(H (y x)).fst from
      funext fun x => decomp (t,x)]
    change ‖fderiv ℝ (fun x => v (y x)+A (y x)+(H (y x)).fst) 0-
      fderiv ℝ (fun x => v (y x)) 0-fast t‖ ≤ _
    rw [sumDeriv.fderiv,oldDeriv]
    have eq : ((fderiv ℝ v w).comp J+fast t+(fst ℝ Space ℝ).comp ((fderiv ℝ H w).comp J))-
        (fderiv ℝ v w).comp J-fast t = (fst ℝ Space ℝ).comp ((fderiv ℝ H w).comp J) := by abel
    rwa [eq]
  have sJv := (closedSlab_spatialJacobian_time_derivative hT hOld.fst).1
  have sJZ := (closedSlab_spatialJacobian_time_derivative hT hZ.fst).1
  have sJφ := (closedSlab_spatialJacobian_time_derivative hT hφ).1
  have hLine : MapsTo (fun t : ℝ => (t,(0:Space))) I S := fun t ht => ⟨ht,mem_univ _⟩
  have line : Continuous (fun t : ℝ => (t,(0:Space))) := continuous_id.prodMk continuous_const
  have cf : ContinuousOn fast I := by
    have hF' : ContinuousOn (fun t : ℝ => deriv f (freq*φ (t,0))) I :=
      (continuousOn_const (c := deriv f 0)).congr (fun t ht => by rw [origin t ht,mul_zero])
    exact (smulRightL ℝ Space Space).continuous₂.comp_continuousOn
      ((sJφ.continuousOn.comp line.continuousOn hLine).prodMk
        (hF'.smul (ha.continuousOn.comp line.continuousOn hLine)))
  have ce : ContinuousOn e I :=
    ((((sJZ.continuousOn.comp line.continuousOn hLine).sub
      (sJv.continuousOn.comp line.continuousOn hLine)).sub cf).norm)
  refine ⟨hZ,fun t ht => ?_⟩
  have hCl : closure (Ioo (0:ℝ) T) = I := closure_Ioo hT.ne
  exact le_on_closure eInside (hCl.symm ▸ ce) continuousOn_const (hCl.symm ▸ ht)

end ChaplyginBlowup.Acoustic
