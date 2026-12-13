import ChaplyginBlowup.CorrectedFlowTraceEstimate
import ChaplyginBlowup.JacobiFiniteSpatialCoefficientWords
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.CylindricalJets

/-! The velocity derivatives needed in the fixed corrected transport
commutator are bounded by actual closed-time Sobolev background data. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- A continuous spacetime spatial tensor gives the same ordered spatial
word when evaluated on a fixed list of directions. -/
theorem contDiffOn_one_transportSpatialWords_of_spatialTensors
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpen I)
    {f : SpaceTime → E} (hf : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => f (t,x)))
    (h : ∀ n : ℕ, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => f (z.1,x)) z.2)
      (I ×ˢ (univ : Set Space))) (l : List Space) :
    ContDiffOn ℝ 1 (orderedDerivative (l.map fun x => ((0,x) : SpaceTime)) f)
      (I ×ˢ (univ : Set Space)) := by
  let S := I ×ˢ (univ : Set Space)
  let W (l : List Space) := orderedDerivative (l.map fun x => ((0,x) : SpaceTime)) f
  let J (l : List Space) (z : SpaceTime) :=
    iteratedFDeriv ℝ l.length (fun x => f (z.1,x)) z.2 l.get
  have hJ (l : List Space) : ContDiffOn ℝ 1 (J l) S :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => Space) E l.get).contDiff.comp_contDiffOn (h l.length)
  have hSlice (l : List Space) {t : ℝ} (ht : t ∈ I) :
      (fun x : Space => J l (t,x)) = orderedDerivative l (fun x => f (t,x)) := by
    funext x
    simpa only [J,List.ofFn_get] using iteratedFDeriv_apply_directionWord l.length l.get (hf t ht) x
  have hEq (l : List Space) : EqOn (W l) (J l) S := by
    induction l with
    | nil =>
      intro z hz
      exact (congrFun (hSlice [] hz.1) z.2).symm
    | cons e l ih =>
      intro z hz
      have hZ := (hI.prod isOpen_univ).mem_nhds hz
      have hNear : W l =ᶠ[𝓝 z] J l := Filter.mem_of_superset hZ ih
      have hd := fderiv_spaceSlice ((hJ l).differentiableOn one_ne_zero) hz.1 z.2
      change fderiv ℝ (W l) z (0,e) = J (e::l) z
      rw [hNear.fderiv_eq]
      rw [fderivWithin_of_mem_nhds hZ, hSlice l hz.1] at hd
      have he := congrArg (fun L : Space →L[ℝ] E => L e) hd
      change orderedDerivative (e::l) (fun x => f (z.1,x)) z.2 = fderiv ℝ (J l) z (0,e) at he
      exact he.symm.trans (congrFun (hSlice (e::l) hz.1) z.2).symm
  exact (hJ l).congr (hEq l)

private theorem fixed_projected_spatialWord {T : ℝ} (v : SpaceTime → Space)
    (hV : ∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T))
    (L : Space →L[ℝ] ℝ) (l : List Space) :
    EqOn (orderedDerivative (spacetimeSpatialWord l) (L ∘ v))
      (L ∘ orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons e l ih =>
    intro z hz
    let F := orderedDerivative (spacetimeSpatialWord l) v
    let G := orderedDerivative (spacetimeSpatialWord l) (L ∘ v)
    have hO := (slabInterior T).isOpen.mem_nhds hz
    have hEq : G =ᶠ[𝓝 z] L ∘ F := Filter.mem_of_superset hO ih
    have hDiff := ((hV l).contDiffAt hO).differentiableAt one_ne_zero
    have hLin := (L.hasFDerivAt.comp z hDiff.hasFDerivAt).fderiv
    change fderiv ℝ G z (0,e) = L (fderiv ℝ F z (0,e))
    rw [hEq.fderiv_eq,hLin]
    rfl

set_option maxHeartbeats 9000000 in
theorem exists_fixed_velocity_transport_word_caps :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {b : ℕ}
      (c : SpaceTime → ℝ) (v : SpaceTime → Space) (ρ : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+2) (fun l => Bg l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (k : Fin 3) (w : List (Fin 3)), w.length ≤ b →
    let g := orderedDerivative (spacetimeSpatialWord (w.map axis)) (fun y => v y k)
    MemLp g ∞ (slabMassMeasure T ρ) ∧
      ∀ᵐ y ∂slabMassMeasure T ρ, ‖g y‖ ≤ C*‖spatialSobolevTraceSize Bg (b+2)‖ := by
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := AcousticFibre)
  refine ⟨12*C,by positivity,?_⟩
  intro T b c v ρ I hc hv hWords Bg hBg hBg₀ k w hw g
  let L := (EuclideanSpace.proj k : Space →L[ℝ] ℝ)
  have hL : ‖L‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by
    simpa only [L,PiLp.proj_apply,one_mul] using PiLp.norm_apply_le u k
  let M := L.comp (WithLp.sndL 2 ℝ ℝ Space)
  have hM : ‖M‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by
    change ‖L u.snd‖ ≤ 1*‖u‖
    rw [one_mul]
    exact (L.le_of_opNorm_le hL u.snd).trans (by
      simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u)
  have hEq := fixed_projected_spatialWord v hWords L (w.map axis)
  have hg : AEStronglyMeasurable g (slabMassMeasure T ρ) := by
    have hm : AEStronglyMeasurable (L ∘ orderedDerivative (spacetimeSpatialWord (w.map axis)) v) (slabVolume T) :=
      (L.continuous.comp_continuousOn (hWords _).continuousOn).aestronglyMeasurable
        (slabInterior T).isOpen.measurableSet
    apply (hm.mono_ac (withDensity_absolutelyContinuous _ _)).congr
    apply (withDensity_absolutelyContinuous (slabVolume T) _).ae_le
    exact (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => (hEq hy).symm
  have hCap : ∀ᵐ y ∂slabMassMeasure T ρ, ‖g y‖ ≤ 12*C*‖spatialSobolevTraceSize Bg (b+2)‖ := by
    apply (withDensity_absolutelyContinuous (slabVolume T) _).ae_le
    filter_upwards [ae_restrict_mem (slabInterior T).isOpen.measurableSet] with y hy
    let t : I := ⟨y.1,Ioo_subset_Icc_self hy.1⟩
    let F (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
    let a (l : List Space) := orderedDerivative l F
    have hSmooth : ContDiff ℝ ∞ F := energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
    have ha (l : List Space) : ContDiff ℝ ∞ (a l) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hSmooth.contDiffOn)
    have hRep (l : List Space) (hl : l.length ≤ b+2) : (Bg l t : Space → AcousticFibre) =ᵐ[volume] a l := by
      induction l with
      | nil => exact hBg₀ t
      | cons e l ih =>
        have h := Nat.lt_of_succ_le hl
        exact (hBg t l e h).ae_eq_fderiv_of_contDiff (ha l) (ih h.le)
    let N := ‖spatialSobolevTraceSize Bg (b+2)‖
    have hN (I : List (Fin 3)) (hI : I.length ≤ b+2) : ‖Bg (I.map axis) t‖ ≤ N := by
      refine ((Bg _).norm_coe_le_norm t).trans ?_
      simpa only [N,List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize Bg hI I.get
    have hBound := hSup a (fun l => Bg l t) (b+2) ha (fun _ _ _ => rfl) hRep
      (w.map axis) (by simpa only [List.length_map] using Nat.add_le_add_right hw 2) y.2
    have hSum : ∑ i : Fin 3,
        (‖Bg (w.map axis) t‖+2*‖Bg (axis i::w.map axis) t‖+‖Bg (axis i::axis i::w.map axis) t‖) ≤ 12*N := calc
      _ ≤ ∑ _i : Fin 3, (N+2*N+N) := Finset.sum_le_sum fun i _ => add_le_add
        (add_le_add (hN w (by omega))
          (mul_le_mul_of_nonneg_left (hN (i::w) (by simp only [List.length_cons]; omega)) (by norm_num)))
        (hN (i::i::w) (by simp only [List.length_cons]; omega))
      _ = _ := by simp; ring
    have he : g y = M (a (w.map axis) y.2) := by
      have he' := hEq hy
      change g y = L (orderedDerivative (spacetimeSpatialWord (w.map axis)) v y) at he'
      have hs : orderedDerivative (spacetimeSpatialWord (w.map axis)) v y =
          orderedDerivative (w.map axis) (fun x => v (t,x)) y.2 :=
        congrFun (orderedSpatialWord_slice_of_C1 isOpen_Ioo hWords (w.map axis) y.1 hy.1) y.2
      rw [he',hs]
      change L (orderedDerivative (w.map axis) (fun x => v (t,x)) y.2) =
        (M ∘ orderedDerivative (w.map axis) F) y.2
      rw [← orderedDerivative_map isOpen_univ (w.map axis) M hSmooth.contDiffOn (mem_univ y.2)]
      have hMF : (M ∘ F) = (L ∘ fun x : Space => v (t,x)) := rfl
      rw [hMF]
      exact (orderedDerivative_map isOpen_univ (w.map axis) L (hv t).contDiffOn (mem_univ y.2)).symm
    rw [he]
    exact ((M.le_of_opNorm_le hM _).trans_eq (one_mul _)).trans
      (hBound.trans ((mul_le_mul_of_nonneg_left hSum hC.le).trans_eq (by dsimp only [N]; ring)))
  exact ⟨memLp_top_of_bound hg _ hCap,hCap⟩

end ChaplyginBlowup.Acoustic
