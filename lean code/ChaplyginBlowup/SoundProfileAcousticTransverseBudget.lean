import ChaplyginBlowup.SoundProfileSpatialProductMeasuredLeft
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! The longitudinal contribution of the actual transverse profile is
estimated through two spatial products. Only its velocity row is left
for the longitudinal projection. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem profileWord_map_memLp_le {T : ℝ} (hT : 0 < T)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : ℝ × (Space × ℝ) → E}
    (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (t : Icc (0:ℝ) T) (k m : ℕ) (q : ℝ) {p : ℝ≥0∞} {ν : Measure (Space × ℝ)} :
    let d := transverseLabelAngleAxis
    let J := profileSlabTimeWordJet d q u k t m
    let K := profileSlabTimeWordJet d q (L ∘ u) k t m
    MemLp J p ν → MemLp K p ν ∧ lpNorm K p ν ≤ ‖L‖*lpNorm J p ν := by
  intro d J K hJ
  have hSlice := profileSlabTimeSlice_map hT L hu k t
  have hCont : Continuous K := continuous_orderedWordJet_smul d q
    (profileSlabTimeSlice_contDiff hT (L.contDiff.comp_contDiffOn hu) k t) m
  apply memLp_and_lpNorm_le_of_pointwise_norm_le_mul hCont.aestronglyMeasurable hJ (norm_nonneg _)
  intro x
  change ‖q • orderedWordJet d (profileSlabTimeSlice T (L ∘ u) k t) x m‖ ≤
    ‖L‖*‖q • orderedWordJet d (profileSlabTimeSlice T u k t) x m‖
  rw [hSlice,norm_smul,norm_smul,mul_left_comm ‖L‖]
  exact mul_le_mul_of_nonneg_left (norm_orderedWordJet_map_le d L (profileSlabTimeSlice_contDiff hT hu k t) m x)
    (norm_nonneg _)

/-- The actual transverse correction before projecting its velocity row. -/
def closedProfileAcousticTransverseInput (T : ℝ) (Z : SpaceTime → SoundState)
    (κ : SpaceTime × ℝ → Space) (z : SpaceTime × ℝ) : SoundState :=
  let K (w : SpaceTime × ℝ) : SoundState := (κ w,0)
  let A := closedProfileSpatialProduct T K (Z ∘ Prod.fst) z
  let B := closedProfileSpatialProduct T (Z ∘ Prod.fst) K z
  ((2:ℝ) • A.fst,A.snd+B.snd)

private theorem closedProfile_spatialSlice_derivative {T : ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : SpaceTime × ℝ → E}
    (hP : DifferentiableOn ℝ P ((Icc 0 T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (t : Icc (0:ℝ) T) (x : Space) (θ : ℝ) :
    let Ω := (Icc 0 T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ∀ d : Space, fderivWithin ℝ P Ω ((t,x),θ) ((0,d),0) =
      fderiv ℝ (fun y => P ((t,y),θ)) x d := by
  intro Ω d
  let L : Space →L[ℝ] (SpaceTime × ℝ) := (inr ℝ ℝ Space).prod 0
  have hPath : HasFDerivAt (fun y => (((t:ℝ),y),θ)) L x :=
    (hasFDerivAt_prodMk_right (t:ℝ) x).prodMk (hasFDerivAt_const θ x)
  have hNear : ∀ᶠ y in 𝓝 x, (((t:ℝ),y),θ) ∈ Ω :=
    Filter.Eventually.of_forall fun y => ⟨⟨t.property,mem_univ y⟩,mem_univ θ⟩
  have h := (hP ((t,x),θ) ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩).hasFDerivWithinAt.comp_hasFDerivAt x hPath hNear
  exact (congrArg (fun A : Space →L[ℝ] E => A d) h.fderiv).symm

set_option maxHeartbeats 9500000 in
theorem closedProfileAcousticTransverseInput_eq_closedSlice {T : ℝ}
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (κ : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ κ Ω →
    ∀ (t : Icc (0:ℝ) T) x θ, let z : SpaceTime := (t,x)
      closedProfileAcousticTransverseInput T Z κ (z,θ) =
        ((2:ℝ) • velocityJacobian v z (κ (z,θ)),
          fderiv ℝ (fun y => c (t,y)) x (κ (z,θ))-c z*spatialDivergence (fun a => κ (a,θ)) z) := by
  intro S Ω Z hv hc hκ t x θ z
  let K (w : SpaceTime × ℝ) : SoundState := (κ w,0)
  let W := Z ∘ (Prod.fst : SpaceTime × ℝ → SpaceTime)
  have hK : ContDiffOn ℝ ∞ K Ω := hκ.prodMk contDiffOn_const
  have hW : ContDiffOn ℝ ∞ W Ω := (hv.prodMk hc).comp contDiff_fst.contDiffOn (fun _ h => h.1)
  let A := closedProfileSpatialProduct T K W (z,θ)
  let B := closedProfileSpatialProduct T W K (z,θ)
  have hBase : ContDiff ℝ ∞ (fun y : Space => ((t:ℝ),y)) := contDiff_const.prodMk contDiff_id
  have hLift : ContDiff ℝ ∞ (fun y : Space => (((t:ℝ),y),θ)) := hBase.prodMk contDiff_const
  have hV : Differentiable ℝ (fun y => v (t,y)) := differentiableOn_univ.mp
    ((hv.differentiableOn (by simp)).comp (hBase.differentiable (by simp)).differentiableOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hC : Differentiable ℝ (fun y => c (t,y)) := differentiableOn_univ.mp
    ((hc.differentiableOn (by simp)).comp (hBase.differentiable (by simp)).differentiableOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hκx : Differentiable ℝ (fun y => κ ((t,y),θ)) := differentiableOn_univ.mp
    ((hκ.differentiableOn (by simp)).comp (hLift.differentiable (by simp)).differentiableOn
      (fun _ _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩))
  have hDW (d : Space) : fderivWithin ℝ W Ω (z,θ) ((0,d),0) =
      (velocityJacobian v z d, fderiv ℝ (fun y => c (t,y)) x d) := by
    rw [closedProfile_spatialSlice_derivative (hW.differentiableOn (by simp)) t x θ d]
    rw [show (fun y => W ((t,y),θ)) = (fun y => (v (t,y),c (t,y))) from rfl,
      (((hV x).hasFDerivAt).prodMk (hC x).hasFDerivAt).fderiv]
    rfl
  have hDK (d : Space) : fderivWithin ℝ K Ω (z,θ) ((0,d),0) =
      (fderiv ℝ (fun y => κ ((t,y),θ)) x d,0) := by
    rw [closedProfile_spatialSlice_derivative (hK.differentiableOn (by simp)) t x θ d]
    rw [show (fun y => K ((t,y),θ)) = (fun y => (κ ((t,y),θ),(0:ℝ))) from rfl,
      ((hκx x).hasFDerivAt.prodMk (hasFDerivAt_const (0:ℝ) x)).fderiv]
    rfl
  have hA : A = (velocityJacobian v z (κ (z,θ)), fderiv ℝ (fun y => c (t,y)) x (κ (z,θ))) := by
    let D := (fderivWithin ℝ W Ω (z,θ)).comp (inl ℝ SpaceTime ℝ)
    change ((D (0,κ (z,θ))).fst-(0:ℝ) • (∑ i : Fin 3, (D (0,axis i)).snd • axis i),
      (D (0,κ (z,θ))).snd-(0:ℝ)*(∑ i : Fin 3, (D (0,axis i)).fst i)) = _
    simp only [zero_smul,zero_mul,sub_zero,D,comp_apply,inl_apply,hDW]
  have hB : B.snd = -(c z*spatialDivergence (fun a => κ (a,θ)) z) := by
    change (fderivWithin ℝ K Ω (z,θ) ((0,v z),0)).snd - c z *
      (∑ i : Fin 3, (fderivWithin ℝ K Ω (z,θ) ((0,axis i),0)).fst i) = _
    simp only [hDK,zero_sub,spatialDivergence,divergence,z]
  change ((2:ℝ) • A.fst,A.snd+B.snd) = _
  rw [hA,hB]
  simp only [sub_eq_add_neg]

set_option maxHeartbeats 15000000 in
theorem closedProfileAcousticTransverseInput_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (Z : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space) (t : Icc (0:ℝ) T)
    (m k o : ℕ) (q : ℝ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let W : SoundProfile := Z ∘ Prod.fst
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ κ Ω →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre W) j t) x l‖ ≤ C j*weight (l+j) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (fun z => κ ((z.1,z.2.1),z.2.2)) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j*weight (l+j+o) a r) →
    let F := profileSoundFibre (closedProfileAcousticTransverseInput T Z κ)
    let J := profileSlabTimeWordJet d q F k t m
    ContDiffOn ℝ ∞ F Λ ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (54*∑ j ∈ range (k+1), C j*H (k-j))*weight (m+k+o+1) a r := by
  intro S Ω Λ d W hZ hκ hC hH hZjet hκjet F J
  let K (z : SpaceTime × ℝ) : SoundState := (κ z,0)
  let L := soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖energyPairMap (0,x)‖ ≤ 1*‖x‖
    rw [one_mul,WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:ℝ)‖^2+‖x‖^2) ≤ ‖x‖
    simp
  have hκf : ContDiffOn ℝ ∞ (fun z : ℝ × (Space × ℝ) => κ ((z.1,z.2.1),z.2.2)) Λ := by
    have hLift : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => ((z.1,z.2.1),z.2.2)) :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
    exact hκ.comp hLift.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  have hKjet (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m+1) :
      let J := profileSlabTimeWordJet d q (profileSoundFibre K) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j*weight (l+j+o) a r := by
    intro J
    have h₁ := hκjet j hj l hl
    have h₂ := profileWord_map_memLp_le hT L hκf t j l q h₁.1
    exact ⟨h₂.1,(h₂.2.trans (mul_le_of_le_one_left lpNorm_nonneg hL)).trans h₁.2⟩
  have hW : ContDiffOn ℝ ∞ W Ω := hZ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hK : ContDiffOn ℝ ∞ K Ω := hκ.prodMk contDiffOn_const
  obtain ⟨hA,hmA,hbA⟩ := closedProfileSpatialProduct_measuredLeft_mixedWord_le_totalWeight hT hp K W t m k o 0
    q ha hr H C hK hW hH hC (fun j hj l hl => hKjet j hj l (hl.trans (Nat.le_succ m)))
    (fun j hj l hl => by simpa only [add_zero] using hZjet j hj l hl)
  obtain ⟨hB,hmB,hbB⟩ := closedProfileSpatialProduct_mixedWord_le_totalWeight hT hp W K t m k 0 o
    q ha hr C H hW hK hC hH (fun j hj l hl => by simpa only [add_zero] using hZjet j hj l (hl.trans (Nat.le_succ m))) hKjet
  let A := profileSoundFibre (closedProfileSpatialProduct T K W)
  let B := profileSoundFibre (closedProfileSpatialProduct T W K)
  let V := WithLp.sndL 2 ℝ ℝ Space
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Jc := soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)
  have hJc : ‖Jc‖ ≤ 1 := Jc.opNorm_le_bound zero_le_one fun x => by
    change ‖energyPairMap (x,0)‖ ≤ 1*‖x‖
    rw [one_mul,WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖x‖^2+‖(0:Space)‖^2) ≤ ‖x‖
    simp [Real.sqrt_sq_eq_abs]
  have hV : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun x => by
    change ‖x.snd‖ ≤ 1*‖x‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x => by
    change ‖x.fst‖ ≤ 1*‖x‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) x
  let P₁ := ContinuousLinearMap.id ℝ AcousticFibre + L.comp V
  let P₂ := Jc.comp P
  have hP₁ : ‖P₁‖ ≤ 2 := by
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ AcousticFibre‖+‖L.comp V‖ := norm_add_le _ _
      _ ≤ 1+1 := add_le_add norm_id_le
        ((L.opNorm_comp_le V).trans ((mul_le_of_le_one_left (norm_nonneg V) hL).trans hV))
      _ = _ := by norm_num
  have hP₂ : ‖P₂‖ ≤ 1 :=
    (Jc.opNorm_comp_le P).trans ((mul_le_of_le_one_left (norm_nonneg P) hJc).trans hP)
  have hF : F = fun z => P₁ (A z)+P₂ (B z) := by
    funext z
    let a := closedProfileSpatialProduct T K W ((z.1,z.2.1),z.2.2)
    let b := closedProfileSpatialProduct T W K ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv ((2:ℝ) • a.fst,a.snd+b.snd) =
      soundFibreEquiv a+soundFibreEquiv (a.fst,0)+soundFibreEquiv (0,b.snd)
    rw [← map_add,← map_add]
    congr 1
    apply Prod.ext <;> simp [two_smul]
  let parts : Fin 2 → ℝ × (Space × ℝ) → AcousticFibre := ![P₁ ∘ A,P₂ ∘ B]
  have hParts (i : Fin 2) : ContDiffOn ℝ ∞ (parts i) Λ := by
    fin_cases i
    · exact P₁.contDiff.comp_contDiffOn hA
    · exact P₂.contDiff.comp_contDiffOn hB
  have hsum : (fun z => ∑ i : Fin 2, parts i z) = F := by
    rw [hF]
    funext z
    simp [Fin.sum_univ_two,parts,Function.comp_apply]
  have hJets := profileSlabTimeWordJet_fun_sum hT (univ : Finset (Fin 2)) d q parts (fun i _ => hParts i) k t m
  rw [hsum] at hJets
  obtain ⟨hm₁,hb₁⟩ := profileWord_map_memLp_le hT P₁ hA t k m q hmA
  obtain ⟨hm₂,hb₂⟩ := profileWord_map_memLp_le hT P₂ hB t k m q hmB
  refine ⟨by rw [hF]; exact (hParts 0).add (hParts 1),?_⟩
  change MemLp (profileSlabTimeWordJet d q F k t m) p ν ∧
    lpNorm (profileSlabTimeWordJet d q F k t m) p ν ≤ _
  rw [hJets,Fin.sum_univ_two]
  refine ⟨hm₁.add hm₂,(lpNorm_add_le hm₁ hp).trans ?_⟩
  have h₁ := hb₁.trans ((mul_le_mul_of_nonneg_right hP₁ lpNorm_nonneg).trans
    (mul_le_mul_of_nonneg_left hbA (by norm_num : (0:ℝ) ≤ 2)))
  have h₂ := hb₂.trans ((mul_le_of_le_one_left lpNorm_nonneg hP₂).trans hbB)
  refine (add_le_add h₁ h₂).trans_eq ?_
  simp only [add_zero]
  ring

end ChaplyginBlowup.Acoustic
