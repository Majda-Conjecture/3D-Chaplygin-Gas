import ChaplyginBlowup.CompactSlabPhysicalL2Jets
import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.SoundProfileResidualJets
import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.SpatialOperatorEntries
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Construct all background and residual traces used in (3.74) from one
physical pair which is smooth up to the time faces and is at rest off a
common compact set. No solution equation is imposed on this pair. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem closedSobolevPath_of_compact_perturbation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (ht : 0 < T) {K : Set Space} (hK : IsCompact K)
    (f : SpaceTime → E) (a : E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ f S → (∀ t ∈ I, ∀ x ∉ K, f (t,x) = a) → Nonempty (ClosedBackgroundSobolevPath ht f a) := by
  intro I S smooth off
  have jets := Seed.exists_compactSlab_physicalL2Jets ht hK (smooth.sub contDiffOn_const)
    (fun t h x away => sub_eq_zero.mpr (off t h x away))
  rcases jets with ⟨Y,rep,space,time⟩
  exact ⟨⟨Y 0,Y 1,Y 2,space 0,space 1,space 2,time 0,time 1,rep 0 []⟩⟩

private theorem compact_rest_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set SpaceTime} {K : Set Space} (closed : IsClosed K) {F : SpaceTime → E} {a : E}
    (off : ∀ z ∈ S, z.2 ∉ K → F z = a) {z : SpaceTime} (hz : z ∈ S) (away : z.2 ∉ K) :
    fderivWithin ℝ F S z = 0 := by
  have nearby : ∀ᶠ y : SpaceTime in 𝓝[S] z, y.2 ∉ K :=
    ((continuous_snd.tendsto z).eventually (closed.isOpen_compl.mem_nhds away)).filter_mono nhdsWithin_le_nhds
  have eq : F =ᶠ[𝓝[S] z] (fun _ => a) := by
    filter_upwards [self_mem_nhdsWithin,nearby] with y hy hKy
    exact off y hy hKy
  rw [eq.fderivWithin_eq_of_mem hz,fderivWithin_const_apply]

set_option maxHeartbeats 5000000 in
theorem exists_compact_closed_background_traces {T : ℝ} (ht : 0 < T)
    {K : Set Space} (hK : IsCompact K) (c : SpaceTime → ℝ) (v : SpaceTime → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (v z,c z)
    let residual (z : SpaceTime) := soundJetResidual (W z) (fderivWithin ℝ W S z)
    let mass (z : SpaceTime) := -(residual z).snd / c z
    let matrix (z : SpaceTime) := spatialOperatorEntries ((fderivWithin ℝ (fun y => (residual y).fst) S z).comp
      (inr ℝ ℝ Space))
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ v S → (∀ z ∈ S, 0 < c z) →
    (∀ t ∈ I, ∀ x ∉ K, W (t,x) = (0,1)) →
    Nonempty (ClosedBackgroundSobolevPath ht c 1) ∧ Nonempty (ClosedBackgroundSobolevPath ht v 0) ∧
    ∃ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) ∧
      (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) ∧
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) ∧
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) ∧
      (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => mass (t,x)) ∧
      (∀ t, (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x => matrix (t,x)) ∧
      (∀ (t : I) (_ : (t:ℝ) ∈ Ioo 0 T), (Γ [] t : Space → ℝ) =ᵐ[volume]
        fun x => relativeMassResidual (fun y => (c y)⁻¹) v (t,x)) ∧
      (∀ (t : I) (_ : (t:ℝ) ∈ Ioo 0 T), (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
        fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun y => (c y)⁻¹) v) (t,x))) := by
  intro I S W residual mass matrix sc sv pos outside
  have sC := closedSobolevPath_of_compact_perturbation ht hK c 1 sc
    (fun t h x away => congrArg Prod.snd (outside t h x away))
  have sV := closedSobolevPath_of_compact_perturbation ht hK v 0 sv
    (fun t h x away => congrArg Prod.fst (outside t h x away))
  have uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have sW : ContDiffOn ℝ ∞ W S := sv.prodMk sc
  have sD := sW.fderivWithin uniq (m := ∞) (by simp)
  have sj : ContDiffOn ℝ ∞ residual S := (sD.clm_apply contDiffOn_const).add (soundSpace_contDiffOn sW sD)
  have sm : ContDiffOn ℝ ∞ mass S := sj.snd.neg.div sc fun z hz => (pos z hz).ne'
  have se : ContDiffOn ℝ ∞ matrix S := spatialOperatorEntries.contDiff.comp_contDiffOn
    ((sj.fst.fderivWithin uniq (m := ∞) (by simp)).clm_comp contDiffOn_const)
  have offJ (z : SpaceTime) (hz : z ∈ S) (away : z.2 ∉ K) : residual z = 0 := by
    have d := compact_rest_derivative hK.isClosed (fun y hy h => outside y.1 hy.1 y.2 h) hz away
    simp only [residual,soundJetResidual,d,zero_apply,map_zero,add_zero]
  have offM (t : ℝ) (hit : t ∈ I) (x : Space) (away : x ∉ K) : mass (t,x) = 0 := by
    simp [mass,offJ (t,x) ⟨hit,mem_univ x⟩ away]
  have offE (t : ℝ) (hit : t ∈ I) (x : Space) (away : x ∉ K) : matrix (t,x) = 0 := by
    have vanish (y : SpaceTime) (hy : y ∈ S) (h : y.2 ∉ K) : (residual y).fst = 0 :=
      congrArg Prod.fst (offJ y hy h)
    have d := compact_rest_derivative hK.isClosed vanish (z := (t,x)) ⟨hit,mem_univ x⟩ away
    simp [matrix,d]
  let raw (z : SpaceTime) := energyPairMap (c z-1,v z)
  have sr : ContDiffOn ℝ ∞ raw S := energyPairMap.contDiff.comp_contDiffOn ((sc.sub contDiffOn_const).prodMk sv)
  have offRaw (t : ℝ) (hi : t ∈ I) (x : Space) (h : x ∉ K) : raw (t,x) = 0 := by
    have a := congrArg Prod.snd (outside t hi x h)
    have b := congrArg Prod.fst (outside t hi x h)
    change c (t,x) = 1 at a
    change v (t,x) = 0 at b
    dsimp only [raw]
    rw [a,b,sub_self]
    rfl
  obtain ⟨Y,ry,sy,_⟩ := Seed.exists_compactSlab_physicalL2Jets ht hK sr offRaw
  obtain ⟨G,rg,sg,_⟩ := Seed.exists_compactSlab_physicalL2Jets ht hK sm offM
  obtain ⟨E,re,se',_⟩ := Seed.exists_compactSlab_physicalL2Jets ht hK se offE
  refine ⟨sC,sV,Y 0,G 0,E 0,sy 0,ry 0 [],sg 0,se' 0,rg 0 [],re 0 [],?_⟩
  have near {t : ℝ} (h : t ∈ Ioo 0 T) (x : Space) : S ∈ 𝓝 (t,x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨h,mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have jread {t : ℝ} (h : t ∈ Ioo 0 T) (x : Space) : residual (t,x) = soundResidual v c (t,x) := by
    have n := near h x
    dsimp only [residual]
    rw [fderivWithin_of_mem_nhds n]
    exact soundJetResidual_eq_soundResidual ((sv.contDiffAt n).differentiableAt (by simp))
      ((sc.contDiffAt n).differentiableAt (by simp))
  constructor
  · intro t h
    apply (rg 0 [] t).trans (Filter.Eventually.of_forall fun x => ?_)
    change mass (t,x) = _
    rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div (pos (t,x) ⟨t.property,mem_univ x⟩).ne']
    exact congrArg (fun a : SoundState => -a.snd/c (t,x)) (jread h x)
  · intro t h
    apply (re 0 [] t).trans (Filter.Eventually.of_forall fun x => ?_)
    change matrix (t,x) = _
    have n := near h x
    have dif := (sj.fst.contDiffAt n).differentiableAt (by simp)
    have eq : (fun y : Space => (residual (t,y)).fst) = fun y => (soundResidual v c (t,y)).fst :=
      funext fun y => congrArg Prod.fst (jread h y)
    apply congrArg spatialOperatorEntries
    rw [velocityJacobian_momentumResidual_inv_sound_eq_soundResidual t
      (fun y => (sc.contDiffAt (near h y)).differentiableAt (by simp)),← eq]
    rw [fderivWithin_of_mem_nhds n]
    exact (dif.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (t:ℝ) x)).fderiv.symm

end ChaplyginBlowup.Acoustic
