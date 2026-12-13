import ChaplyginBlowup.SeedTransverseActualMeanSource
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! Extension of the projected transport forcing to both time faces,
using physical spatial slices and relative derivatives of the profiles. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem transverse_forcing_on_closed_slab {T : ℝ} (hT : 0 < T) (k : ℕ) (hk : 1 ≤ k)
    (m : SpaceTime → Space) (Z F L : SpaceTime → SoundState) (V : ℕ → SoundProfile)
    (Rt : SoundProfile) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let l (z : SpaceTime) := ⟪m z,(V k (z,θ)).fst⟫_ℝ/‖m z‖^2
    let J := velocityJacobian v
    let Q (z : SpaceTime) := phaseTransverse (m z)
    let b (z : SpaceTime) := (Z z).snd*(V k (z,θ)).snd
    let G (z : SpaceTime) := (meanProfileIntegrandWithin S k m V (z,θ)).fst+(F z).fst
    let α (z : SpaceTime) := ⟪m z,(L z).fst⟫_ℝ
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ Rt Ω →
    (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ z ∈ O, Q z (Rt (z,θ)).fst = Q z (l z • (J z-(J z).adjoint) (m z)-spatialGradient b z)+
      Q z ((meanProfileIntegrandWithin S k m V (z,θ)).fst+
        α z • (profileAngleDerivative (V 1) (z,θ)).fst+(F z).fst)) →
    EqOn (fun z => Q z (Rt (z,θ)).fst) (fun z => Q z
      (l z • (J z-(J z).adjoint) (m z)-gradient (fun x => b (z.1,x)) z.2+
        (G z+α z • ((fderivWithin ℝ (V 1) Ω (z,θ)) (0,1)).fst))) S := by
  intro S O Ω v l J Q b G α hZ hm hn hL hF hRt hV eq
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have os : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have op : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have sl {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : SpaceTime × ℝ → Y} (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun z => f (z,θ)) S := hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun z hz => ⟨hz,mem_univ θ⟩)
  have hQ : ContDiffOn ℝ ∞ Q S := phaseTransverse_contDiffOn hm hn
  have hb : ContDiffOn ℝ ∞ b S := hZ.snd.mul (sl (hV k (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩))).snd
  have hGr : ContDiffOn ℝ ∞ (fun z : SpaceTime => gradient (fun x => b (z.1,x)) z.2) S :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (closedSlab_spatialJacobian_time_derivative hT hb).1
  have hJ : ContDiffOn ℝ ∞ J S := (closedSlab_spatialJacobian_time_derivative hT hZ.fst).1
  let ad := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have skew := (hJ.sub (ad.contDiff.comp_contDiffOn hJ)).clm_apply hm
  have hl := (hm.inner ℝ (sl (hV k (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩))).fst).div (hm.norm_sq (𝕜 := ℝ))
    (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn z hz)))
  have hG := (sl (meanProfileIntegrandWithin_contDiffOn hs hk hm hV)).fst.add hF.fst
  have diff := ((hV 1 (Finset.mem_Icc.mpr ⟨le_rfl,hk⟩)).fderivWithin (hs.prod uniqueDiffOn_univ) (m := ∞) (by simp))
  have hd : ContDiffOn ℝ ∞ (fun z => ((fderivWithin ℝ (V 1) Ω (z,θ)) (0,1)).fst) S :=
    ((sl diff).clm_apply contDiffOn_const).fst
  have ha := hm.inner ℝ hL.fst
  have dense : S ⊆ closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  apply Set.EqOn.of_subset_closure (s := O) (t := S) _ (hQ.clm_apply (sl hRt).fst).continuousOn
    (hQ.clm_apply (((hl.smul skew).sub hGr).add (hG.add (ha.smul hd)))).continuousOn os dense
  intro z hz
  change Q z (Rt (z,θ)).fst = Q z (l z • (J z-(J z).adjoint) (m z)-
    gradient (fun x => b (z.1,x)) z.2+(G z+α z • ((fderivWithin ℝ (V 1) Ω (z,θ)) (0,1)).fst))
  have near := op.mem_nhds hz
  have prodNear : Ω ∈ 𝓝 (z,θ) := prod_mem_nhds (mem_of_superset near os) Filter.univ_mem
  rw [eq z hz,spatialGradient_slice (((hb.mono os).contDiffAt near).differentiableAt (by simp)),
    fderivWithin_of_mem_nhds prodNear]
  simp only [G,map_add,profileAngleDerivative]
  abel

end ChaplyginBlowup.Seed
