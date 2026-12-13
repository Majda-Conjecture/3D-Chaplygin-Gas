import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! First physical derivatives of the actual completed profiles. The
single phase-graph derivative pays one power of the chosen frequency. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem norm_labelAngle_op_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (Space × ℝ) →L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (ha : ‖D (0,1)‖ ≤ B) (hx : ∀ k : Fin 3, ‖D (axis k,0)‖ ≤ B) : ‖D‖ ≤ 4*B := by
  let J := D.comp (inl ℝ Space ℝ)
  have hJ : ‖J‖ ≤ 3*B := (opNorm_le_sum_axis J).trans (by
    have hAxis (k : Fin 3) : ‖J (axis k)‖ ≤ B := hx k
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k (_ : k ∈ Finset.univ) => hAxis k)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h)
  apply opNorm_le_bound _ (mul_nonneg (by norm_num) hB)
  intro y
  have hD : D y = J y.1+y.2 • D (0,1) := by
    have e : y = (y.1,0)+y.2 • ((0:Space),(1:ℝ)) := by ext <;> simp
    calc
      D y = D ((y.1,0)+y.2 • ((0:Space),(1:ℝ))) := congrArg D e
      _ = _ := by rw [map_add,map_smul]; rfl
  rw [hD]
  calc
    _ ≤ ‖J y.1‖+‖y.2‖*‖D (0,1)‖ := by rw [← norm_smul]; exact norm_add_le _ _
    _ ≤ (3*B)*‖y‖+‖y‖*B := add_le_add ((J.le_opNorm _).trans
      (mul_le_mul hJ (norm_fst_le y) (norm_nonneg _) (by positivity)))
      (mul_le_mul (norm_snd_le y) ha (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 12500000 in
theorem ClosedSoundProfilePrefix.completedPhaseGraph_firstJets
    {T w R Peak freq Dφ : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp leading)
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
    let z : SpaceTime := (t,x)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let V (i : ℕ) (q : SpaceTime × ℝ) := P.mean i q.1+P.oscillation i q
    DifferentiableAt ℝ φ z → ‖fderiv ℝ φ z‖ ≤ Dφ →
    ∀ i ∈ Finset.Icc 1 N,
      DifferentiableAt ℝ (V i ∘ phaseGraph freq φ) z ∧
      ‖V i (phaseGraph freq φ z)‖ ≤ Bflow ∧
      ‖fderiv ℝ (V i ∘ phaseGraph freq φ) z‖ ≤ (5*Bflow)*(1+Dφ)*freq := by
  intro z Bword Bflow V hφ hDφ i hi
  let I := Icc (0:ℝ) T
  let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
  let S := I ×ˢ (univ : Set (Space × ℝ))
  let y : Space × ℝ := (x,freq*φ z)
  let F := cylinderProfile (V i)
  have hF : ContDiffOn ℝ ∞ F S := cylinderProfile_contDiffOn (P.completedStateWords hT hAmp i hi).1
  have hzS : (t,y) ∈ S := ⟨t'.property,mem_univ y⟩
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hOpen : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hNear : S ∈ nhds (t,y) := Filter.mem_of_superset (hOpen.mem_nhds (show (t,y) ∈ _ from ⟨ht,mem_univ y⟩))
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hFd := (hF.contDiffAt hNear).differentiableAt (by simp)
  let G (q : SpaceTime) := (q.1,q.2,freq*φ q)
  let J := (fst ℝ ℝ Space).prod ((snd ℝ ℝ Space).prod (freq • fderiv ℝ φ z))
  have hG : HasFDerivAt G J z := (fst ℝ ℝ Space).hasFDerivAt.prodMk
    ((snd ℝ ℝ Space).hasFDerivAt.prodMk (hφ.hasFDerivAt.const_smul freq))
  have hSame : V i ∘ phaseGraph freq φ = F ∘ G := rfl
  have hComp := hFd.hasFDerivAt.comp z hG
  have hRead := P.preparedLevelReadouts hT hPeak hAmp
  obtain ⟨hVal,hTime,hAngle,hSpace⟩ := hRead.2.2.2 i hi t' y
  have hB := hRead.2.1
  have hZero : profileSlabTimeSlice T F 0 t' = fun u => F (t,u) := by
    funext u
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
    rfl
  let D := fderiv ℝ (fun u : Space × ℝ => F (t,u)) y
  have hAngle' : ‖D (0,1)‖ ≤ Bflow := by
    change ‖orderedDerivative [(0,1)] (profileSlabTimeSlice T F 0 t') y‖ ≤ Bflow at hAngle
    simpa only [D,hZero,orderedDerivative,directional] using hAngle
  have hSpace' (k : Fin 3) : ‖D (axis k,0)‖ ≤ Bflow := by
    have h : ‖orderedDerivative [(axis k,0)] (profileSlabTimeSlice T F 0 t') y‖ ≤ Bflow := hSpace k
    simpa only [D,hZero,orderedDerivative,directional] using h
  have hTime' : ‖derivWithin (fun τ => F (τ,y)) I t'‖ ≤ Bflow := by
    simpa only [profileSlabTimeSlice,iteratedDerivWithin_one] using hTime
  have hBound : ‖fderiv ℝ F (t,y)‖ ≤ 5*Bflow := by
    rw [← hFd.fderivWithin (hS _ hzS)]
    exact (norm_fderivWithin_closedSlab_le_time_add_space hT isOpen_univ (hF.differentiableOn (by simp))
      t' y (mem_univ y)).trans ((add_le_add hTime' (norm_labelAngle_op_le D hB hAngle' hSpace')).trans_eq (by ring))
  have hDφ₀ := (norm_nonneg _).trans hDφ
  have hJ : ‖J‖ ≤ (1+Dφ)*freq := by
    have hCoeff : 1 ≤ (1+Dφ)*freq := hf.trans (le_mul_of_one_le_left (zero_le_one.trans hf) (by linarith only [hDφ₀]))
    apply opNorm_le_bound _ (zero_le_one.trans hCoeff)
    intro q
    change ‖(q.1,q.2,freq*(fderiv ℝ φ z q))‖ ≤ ((1+Dφ)*freq)*‖q‖
    have hLower : ‖q‖ ≤ ((1+Dφ)*freq)*‖q‖ := le_mul_of_one_le_left (norm_nonneg q) hCoeff
    refine norm_prod_le_iff.mpr ⟨(norm_fst_le q).trans hLower,norm_prod_le_iff.mpr ⟨(norm_snd_le q).trans hLower,?_⟩⟩
    rw [norm_mul,Real.norm_of_nonneg (zero_le_one.trans hf)]
    have hTerm := mul_le_mul_of_nonneg_left ((fderiv ℝ φ z).le_of_opNorm_le hDφ q) (zero_le_one.trans hf)
    exact hTerm.trans (by nlinarith only [mul_nonneg (zero_le_one.trans hf) (norm_nonneg q)])
  rw [hSame]
  refine ⟨hComp.differentiableAt,?_,?_⟩
  · change ‖profileSlabTimeSlice T F 0 t' y‖ ≤ Bflow at hVal
    rw [hZero] at hVal
    exact hVal
  · rw [hComp.fderiv]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul hBound hJ (norm_nonneg _) (by positivity)).trans_eq (by ring))

end ChaplyginBlowup.Acoustic
