import ChaplyginBlowup.ScaledSoundTrialCommonPhysicalCaps
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! Read the coefficient bounds of the physical prepared field from its
own weighted Newton graph, using the rest state as the reference. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxHeartbeats 6500000 in
theorem seed_low_physical_caps_of_weighted_graph
    {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) {b : ℕ} (hb : 6 ≤ b) :
    let p := zero_lt_one.trans_le hf
    let E := ScaledSoundCorrectionSpace hT.le p b
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : E),
    (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = base) →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContDiff ℝ 2 c → ContDiff ℝ 2 v →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
    (∀ t : Icc (0:ℝ) T, (Z base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    let K := exists_scaledSoundTrial_commonPhysicalCaps.choose*(freq^6*‖base‖)
    (∀ (t : Icc (0:ℝ) T) x,
      let z : SpaceTime := (t,x)
      ‖v z‖ ≤ K ∧ ‖velocityJacobian v z‖ ≤ K ∧ ‖fderiv ℝ c z‖ ≤ K ∧
        ‖fderiv ℝ v z‖ ≤ K ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K) ∧
    (∀ t ∈ Icc (0:ℝ) T, LipschitzWith (Real.toNNReal K) (fun x => velocityJacobian v (t,x))) := by
  intro p E Z base lifts c v hc hv smooth trace K
  let rest : SpaceTime → ℝ := fun _ => 1
  let zeroV : SpaceTime → Space := 0
  let diff : SpaceTime → ℝ := fun z => c z-1
  have hrest : ContDiff ℝ 2 rest := contDiff_const
  have hzero : ContDiff ℝ 2 zeroV := contDiff_const
  have hdiff : ContDiff ℝ 2 diff := hc.sub contDiff_const
  have state : rest+diff = c := by
    funext z
    change 1+(c z-1) = c z
    ring
  have vel : zeroV+v = v := zero_add v
  have restPerturbation : soundPerturbation zeroV rest = 0 := by
    funext z
    change energyPairMap (1-1,0) = 0
    rw [sub_self]
    exact map_zero energyPairMap
  have original (t : Icc (0:ℝ) T) :
      ContDiff ℝ ∞ (fun x => soundPerturbation zeroV rest (t,x)) := by
    rw [restPerturbation]
    exact contDiff_const
  have origin (t : Icc (0:ℝ) T) : (Z (0:E) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation zeroV rest (t,x) := by
    simp only [map_zero,ContinuousMap.zero_apply,restPerturbation,Pi.zero_apply,smul_zero]
    filter_upwards [Lp.coeFn_zero AcousticFibre 2 (volume : Measure Space)] with x hx
    exact hx
  obtain ⟨positive,gain⟩ := exists_scaledSoundTrial_commonPhysicalCaps.choose_spec
  have read := @gain T freq a R hT hf ha ha' hR b hb (0:E) base lifts rest diff zeroV v
    hrest hdiff hzero hv original (by simpa only [state,vel] using smooth) origin
    (by simpa only [state,vel,zero_add] using trace)
  have hK : 0 ≤ K := mul_nonneg positive.le (mul_nonneg (pow_nonneg (zero_le_one.trans hf) _) (norm_nonneg _))
  have jets (t : Icc (0:ℝ) T) (x : Space) :
      ‖v (t,x)‖ ≤ K ∧ ‖velocityJacobian v (t,x)‖ ≤ K ∧
      ‖fderiv ℝ c (t,x)‖ ≤ K ∧ ‖fderiv ℝ v (t,x)‖ ≤ K ∧
        ‖fderiv ℝ (velocityJacobian v) (t,x)‖ ≤ K := by
    have χ : 1 ≤ conjugatingWeight a R x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    obtain ⟨_,hV,hDc,hDv,hDJ⟩ := read t x
    have dc : conjugatingWeight a R x*‖fderiv ℝ c (t,x)‖ ≤ K := by
      simpa only [diff,fderiv_sub_const] using hDc
    have dv : ‖fderiv ℝ v (t,x)‖ ≤ K := (le_mul_of_one_le_left (norm_nonneg _) χ).trans hDv
    have space : ‖velocityJacobian v (t,x)‖ ≤ K := by
      apply opNorm_le_bound _ hK
      intro y
      rw [velocityJacobian_apply (hv.differentiable (by norm_num) _)]
      exact ((fderiv ℝ v (t,x)).le_opNorm (0,y)).trans (by
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg y)] using
          mul_le_mul_of_nonneg_right dv (norm_nonneg ((0,y):SpaceTime)))
    exact ⟨(le_mul_of_one_le_left (norm_nonneg _) χ).trans hV,space,
      (le_mul_of_one_le_left (norm_nonneg _) χ).trans dc,dv,
      (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ (velocityJacobian v) (t,x))) χ).trans hDJ⟩
  refine ⟨jets,?_⟩
  intro t ht
  have jac : Differentiable ℝ (velocityJacobian v) := differentiableOn_univ.mp
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn).differentiableOn (by simp))
  have derive (x : Space) := (jac (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (derive x).differentiableAt)
  intro x
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm,Real.coe_toNNReal _ hK,(derive x).fderiv]
  exact (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ Space)).trans (jets ⟨t,ht⟩ x).2.2.2.2)

end ChaplyginBlowup.Seed
