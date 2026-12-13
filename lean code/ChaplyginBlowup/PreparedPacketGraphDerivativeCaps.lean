import ChaplyginBlowup.ScaledSoundTrialCommonPhysicalCaps
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! The graph of the actual packet gives its closed first derivatives
and a spatial Lipschitz constant for its velocity Jacobian. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 17000000 in
theorem exists_preparedPacket_graphDerivativeCaps :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, 6 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E := ScaledSoundCorrectionSpace hT.le p b
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base : E),
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = base) →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
      (∀ t : Icc (0:ℝ) T, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      let K := C*(freq^6*‖base‖)
      (∀ (t : Icc (0:ℝ) T) x, let z : SpaceTime := (t,x)
        ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K) ∧
      ∀ t ∈ Icc (0:ℝ) T, LipschitzWith (Real.toNNReal K) (fun x => velocityJacobian v (t,x)) := by
  obtain ⟨C,hC,hCaps⟩ := exists_scaledSoundTrial_commonPhysicalCaps
  refine ⟨C,hC,?_⟩
  intro T freq a R hT hf ha ha' hR b hb p E Z base hLift c v hc hv hSmooth hRep K
  let c₀ : SpaceTime → ℝ := fun _ => 1
  let v₀ : SpaceTime → Space := 0
  let s := c-c₀
  have hc₀ : ContDiff ℝ 2 c₀ := contDiff_const
  have hv₀ : ContDiff ℝ 2 v₀ := contDiff_const
  have hRest : soundPerturbation v₀ c₀ = 0 := by
    funext q
    unfold soundPerturbation
    change energyPairMap ((1:ℝ)-1,0) = 0
    rw [sub_self]
    exact energyPairMap.map_zero
  have hSound : c₀+s = c := by dsimp only [s]; abel
  have hVel : v₀+v = v := zero_add v
  have h₀ (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => soundPerturbation v₀ c₀ (t,x)) := by
    rw [hRest]
    exact contDiff_const
  have hRep₀ (t : Icc (0:ℝ) T) : (Z 0 t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v₀ c₀ (t,x) := by
    rw [map_zero,hRest]
    filter_upwards [Lp.coeFn_zero (μ := (volume : Measure Space)) (E := AcousticFibre) (p := 2)] with x hx
    simpa only [ContinuousMap.zero_apply,Pi.zero_apply,smul_zero] using hx
  have hSmooth' : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => soundPerturbation (v₀+v) (c₀+s) (t,x)) := by
    simpa only [hVel,hSound] using hSmooth
  have hRep' : ∀ (t : Icc (0:ℝ) T), (Z ((0:E)+base) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation (v₀+v) (c₀+s) (t,x) := by
    simpa only [hVel,hSound,zero_add] using hRep
  have hGraph := hCaps hT hf ha ha' hR hb (0:E) base hLift c₀ s v₀ v hc₀ (hc.sub hc₀) hv₀ hv h₀ hSmooth' hRep₀ hRep'
  have hcDeriv (z : SpaceTime) : fderiv ℝ s z = fderiv ℝ c z := by
    rw [show s = fun q => c q-1 from rfl, fderiv_sub_const]
  have hDeriv (t : Icc (0:ℝ) T) (x : Space) : let z : SpaceTime := (t,x)
      ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K := by
    intro z
    have hW : 1 ≤ conjugatingWeight a R x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    obtain ⟨_,_,hs',hv',hJ⟩ := hGraph t x
    rw [hcDeriv] at hs'
    exact ⟨(le_mul_of_one_le_left (norm_nonneg _) hW).trans hs',
      (le_mul_of_one_le_left (norm_nonneg _) hW).trans hv',
      (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ (velocityJacobian v) z)) hW).trans hJ⟩
  refine ⟨hDeriv,?_⟩
  intro t ht
  let J := velocityJacobian v
  have hJ : Differentiable ℝ J := (contDiffOn_univ.mp
    (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn)).differentiable (by decide)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (hJ (t,x)).comp x (hasFDerivAt_prodMk_right t x).differentiableAt)
  intro x
  change ‖fderiv ℝ (fun y => J (t,y)) x‖ ≤ Real.toNNReal K
  rw [Real.coe_toNNReal _ hK,show fderiv ℝ (fun y => J (t,y)) x = (fderiv ℝ J (t,x)).comp (inr ℝ ℝ Space) from
    ((hJ (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv]
  exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ Space))).trans
    (hDeriv ⟨t,ht⟩ x).2.2

end ChaplyginBlowup.Acoustic
