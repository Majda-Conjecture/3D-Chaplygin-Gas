import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.SoundSpeed
import ChaplyginBlowup.OuterSeedParentPhysicalRadius

/-! Read the physical mass and differentiated momentum residuals from
the general finite packet on both faces of the closed time slab.
The angular mean may have a spatial tail. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

/-- Restrict the actual parent solution to the packet's closed slab,
and extend the equation to both time faces by continuity of its jet. -/
theorem soundJetResidualWithin_zero_of_exact_parent {T Tparent : ℝ} (hT : 0 < T)
    (hParent : T ≤ Tparent) {u : Flow} (sol : SolvesOn u Tparent) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    ContDiffOn ℝ ∞ W S →
    EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S := by
  intro S W hW
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hCl : S ⊆ closure O := by
    simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have path := hW.fderivWithin hS (m := ∞) (by simp)
  have continuity : ContinuousOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) S := by
    exact ((path.clm_apply contDiffOn_const).add (soundSpace_contDiffOn hW path)).continuousOn
  refine EqOn.of_subset_closure ?_ continuity continuousOn_const hOS hCl
  intro z hz
  let v (y : SpaceTime) := (W y).fst
  let c (y : SpaceTime) := (W y).snd
  have dz := ((hW.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have timeIn : z.1 ∈ Ico 0 Tparent := ⟨hz.1.1.le,hz.1.2.trans_le hParent⟩
  obtain ⟨mass,momentum⟩ :=
    ((solves_iff_sound_equations sol.positiveTime sol.smoothV sol.smoothRho sol.positiveRho).mp sol)
      z.1 timeIn z.2
  have hDv : derivWithin (fun t => v (t,z.2)) (Ici 0) z.1 = directional (1,0) v z :=
    (slice_derivative dz.fst).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ timeIn.1)
  have hDc : derivWithin (fun t => c (t,z.2)) (Ici 0) z.1 = directional (1,0) c z :=
    (slice_derivative dz.snd).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ timeIn.1)
  change soundJetResidual (W z) (fderivWithin ℝ W S z) = 0
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hz) hOS),
    soundJetResidual_eq_soundResidual dz.fst dz.snd]
  apply Prod.ext
  · change materialDerivative v v z-c z • spatialGradient c z = 0
    rw [materialDerivative_eq_time_add_spatial_of_differentiableAt dz.fst,← hDv,
      spatialGradient_slice dz.snd]
    exact sub_eq_zero.mpr momentum
  · change materialDerivative v c z-c z*spatialDivergence v z = 0
    rw [materialDerivative_eq_time_add_spatial_of_differentiableAt dz.snd,← hDc]
    exact sub_eq_zero.mpr mass

set_option maxHeartbeats 12500000 in
/-- On the exact parent's closed slab the physical residual is the
normalized polynomial remainder of the actual finite phase sum. -/
theorem preparedPacket_soundResidual_of_closed_phase_sum {T freq p : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (N : ℕ)
    (W : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ k < N, EqOn (soundProfileCoefficient N k W φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    (∀ z ∈ S, soundJetResidual (W z) (fderivWithin ℝ W S z) = 0) →
    ∀ G : SpaceTime → SoundState, ContDiff ℝ 2 G → EqOn G U S →
    ContDiffOn ℝ ∞ Q Ω ∧
    EqOn (soundResidual (fun z => (G z).fst) (fun z => (G z).snd))
      (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S := by
  intro S O Ω U Q hW hφ hV hCancel hOld G hG hEq
  obtain ⟨_,hQ,_,_,hResidual⟩ := closedSoundProfileResidual_eq_normalized
    (p := p) hT N (Z := W) (φ := φ) (V := V) (K := univ) isClosed_univ hW hφ
    (fun j hj => ⟨(hV j hj).1,(hV j hj).2,fun _ _ _ hx _ => (hx (mem_univ _)).elim⟩)
    hCancel hf.ne'
  refine ⟨hQ,?_⟩
  intro z hz
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hDiff := hG.differentiable (by norm_num) z
  have hDerivative : fderivWithin ℝ U S z = fderiv ℝ G z :=
    (fderivWithin_congr' hEq.symm hz).trans
      (hDiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hS z hz))
  have hActual := hResidual hz
  change soundJetResidual (U z) (fderivWithin ℝ U S z) -
    soundJetResidual (W z) (fderivWithin ℝ W S z) = _ at hActual
  rw [← hEq hz,hDerivative,hOld z hz,sub_zero,
    soundJetResidual_eq_soundResidual hDiff.fst hDiff.snd] at hActual
  exact hActual

set_option maxHeartbeats 8500000 in
/-- The scalar mass residual takes the zeroth-order power. The spatial
momentum derivative loses one frequency through the same moving angle. -/
theorem preparedPacket_physical_residual_caps {T freq d B Cmass Cmom : ℝ}
    (hf : 1 ≤ freq) (hd : 0 < d) (hmass : 0 ≤ Cmass) (hmom : 0 ≤ Cmom)
    (N : ℕ) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile)
    (hc : ContDiff ℝ 1 c) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (c z)⁻¹
    (∀ z ∈ S, d ≤ c z) →
    ContDiffOn ℝ ∞ φ S →
    ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) →
    (∀ (t : I) (y : Space × ℝ),
      ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) →
    ∀ (t : I) x,
      |relativeMassResidual ρ v (t,x)| ≤ (freq⁻¹)^N*(Cmass/d) ∧
      ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤
        (freq⁻¹)^N*(freq*(max 1 B*Cmom)) := by
  intro I S ρ hcLower hφ hQ identity phaseCap massCap momCap t x
  have hp := zero_lt_one.trans_le hf
  have hN : 0 ≤ (freq⁻¹)^N := pow_nonneg (inv_nonneg.mpr hp.le) _
  have slice (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
  let θ (y : Space) : Space × ℝ := (y,freq*φ (t,y))
  let E (y : Space × ℝ) : Space := (Q ((t,y.1),y.2)).fst
  constructor
  · have cpos := hd.trans_le (hcLower (t,x) (slice x))
    rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div cpos.ne',
      identity (slice x)]
    change |-((freq⁻¹)^N*(Q ((t,x),freq*φ (t,x))).snd) / c (t,x)| ≤ _
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg hN,abs_of_pos cpos]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ hmass (massCap t (θ x)) hd (hcLower (t,x) (slice x))) hN
  · have mom (y : Space) : momentumResidual ρ v (t,y) = (freq⁻¹)^N • E (θ y) := by
      rw [momentumResidual_inv_sound_eq_soundResidual_fst (hc.differentiable one_ne_zero (t,y))]
      exact congrArg Prod.fst (identity (slice y))
    have phiSmooth : ContDiff ℝ ∞ (fun y : Space => φ (t,y)) :=
      contDiffOn_univ.mp (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y _ => slice y))
    have eSmooth : ContDiff ℝ ∞ E :=
      contDiffOn_univ.mp (hQ.fst.comp
        (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
        (fun y _ => ⟨slice y.1,mem_univ _⟩))
    let J := (ContinuousLinearMap.id ℝ Space).prod
      (freq • fderiv ℝ (fun y : Space => φ (t,y)) x)
    have hθ : HasFDerivAt θ J x :=
      (hasFDerivAt_id x).prodMk ((phiSmooth.differentiable (by simp) x).hasFDerivAt.const_smul freq)
    have hJ : ‖J‖ ≤ freq*max 1 B := by
      rw [show ‖J‖ = _ from opNorm_prod ..]
      apply max_le
      · exact norm_id_le.trans (one_le_mul_of_one_le_of_one_le hf (le_max_left _ _))
      · rw [norm_smul,Real.norm_of_nonneg hp.le]
        exact mul_le_mul_of_nonneg_left ((phaseCap t x).trans (le_max_right _ _)) hp.le
    have der := (((eSmooth.differentiable (by simp) (θ x)).hasFDerivAt.comp x hθ).const_smul ((freq⁻¹)^N))
    change ‖fderiv ℝ (fun y => momentumResidual ρ v (t,y)) x‖ ≤ _
    rw [funext mom]
    change ‖fderiv ℝ (((freq⁻¹)^N) • (E ∘ θ)) x‖ ≤ _
    rw [der.fderiv,norm_smul,Real.norm_of_nonneg hN]
    apply mul_le_mul_of_nonneg_left _ hN
    exact (((fderiv ℝ E (θ x)).opNorm_comp_le J).trans
      (mul_le_mul (momCap t (θ x)) hJ (norm_nonneg _) hmom)).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
