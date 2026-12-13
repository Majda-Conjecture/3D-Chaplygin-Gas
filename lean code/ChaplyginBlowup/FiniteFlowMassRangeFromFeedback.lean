import ChaplyginBlowup.JacobiMassBound
import ChaplyginBlowup.ClosedSlabResidualEnvelope

/-! The numerical range of the Lagrangian density comes from the
original mass evolution and the low-order feedback on the same flow. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal Interval
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- Transport the original density range with the actual spatial
supremum of the mass residual. The two constants are independent of
the time interval and every spatial estimate order. -/
theorem lagrangianMass_bounds_of_finite_flow_feedback
    {T d D Cinv : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hInv : 0 < Cinv)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ z ∈ U, 0 < ρ z) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hRange : ∀ x, ρ (0,x) ∈ Icc d D)
    (hγ : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : Icc (0:ℝ) T) x => relativeMassResidual ρ v (t,x)))
    (hFeedback : (∫ t in 0..T, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ⊤
      (volume : Measure Space)) ≤ 2*Real.log (Real.pi*Cinv)) :
    ∀ (t : Icc (0:ℝ) T) x, lagrangianMass X ρ (t,x) ∈
      Icc (d/(Real.pi*Cinv)^2) (D*(Real.pi*Cinv)^2) := by
  let A := Real.pi*Cinv
  have hA : 0 < A := mul_pos Real.pi_pos hInv
  have hExp : Real.exp (2*Real.log A) = A^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hA,pow_two]
  let B (s : ℝ) := lpNorm (fun x => relativeMassResidual ρ v (s,x)) ⊤ (volume : Measure Space)
  obtain ⟨_,hB,hBound,_⟩ := massResidual_envelope_of_boundedSpatialPath hT hγ
  intro t x
  let g (s : ℝ) := relativeMassResidual ρ v (flowLift X (s,x))
  have hIn (s : ℝ) (hs : s ∈ Icc 0 T) : (s,x) ∈ O := hSlab ⟨hs,mem_univ x⟩
  have hne (z : SpaceTime) (hz : z ∈ U) := (hρpos z hz).ne'
  have hg : ContinuousOn g (Icc 0 T) :=
    ((relativeMassResidual_contDiffOn_one_of_two hU hρ hv hne).continuousOn.comp
      (continuous_fst.continuousOn.prodMk hX.continuousOn) hmap).comp
        (continuous_id.prodMk continuous_const).continuousOn hIn
  have hOsc := accumulatedMassResidual_oscillation hT (hg.intervalIntegrable_of_Icc hT) hB
    (fun s hs => hBound s hs (X (s,x))) t.property (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)
  have hPrim : |accumulatedMassResidual g t| ≤ ∫ s in 0..T, B s := by
    simpa only [accumulatedMassResidual,intervalIntegral.integral_same,zero_sub,abs_neg] using hOsc
  have hAbs : |accumulatedMassResidual g t| ≤ 2*Real.log A := hPrim.trans hFeedback
  have hLower : (A^2)⁻¹ ≤ Real.exp (accumulatedMassResidual g t) := by
    rw [← hExp,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (abs_le.mp hAbs).1
  have hUpper : Real.exp (accumulatedMassResidual g t) ≤ A^2 := by
    rw [← hExp]
    exact Real.exp_le_exp.mpr (abs_le.mp hAbs).2
  rw [lagrangianMass_eq_initial_mul_exp_of_contDiffTwo hO hU hX hv hρ hne hmap hflow hinit hIn t.property]
  constructor
  · exact (div_eq_mul_inv d (A^2)) ▸ mul_le_mul (hRange x).1 hLower
      (inv_nonneg.mpr (sq_nonneg A)) (hd.le.trans (hRange x).1)
  · exact mul_le_mul (hRange x).2 hUpper (Real.exp_pos _).le (le_trans hd.le (le_trans (hRange x).1 (hRange x).2))

/-- One power chosen before the slab, the forcing and the estimate order
contains the sound range and the two original transported mass bounds. -/
theorem exists_state_mass_power_of_feedback {d D Cinv : ℝ}
    (hd : 0 < d) (hdD : d ≤ D) (hInv : 0 < Cinv) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {P c w : ℝ}, 2 ≤ P → c ∈ Icc d D →
      w ∈ Icc (D⁻¹/(Real.pi*Cinv)^2) (d⁻¹*(Real.pi*Cinv)^2) →
      c ∈ Icc (P^k)⁻¹ (P^k) ∧ w ∈ Icc (P^k)⁻¹ (P^k) := by
  let A := (Real.pi*Cinv)^2
  have hA : 0 < A := sq_pos_of_pos (mul_pos Real.pi_pos hInv)
  let M := max (max D d⁻¹) (max (D*A) (d⁻¹*A))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  let k := max 1 n
  refine ⟨k,le_max_left _ _,?_⟩
  intro P c w hP hc hw
  have hPk : 0 < P^k := pow_pos (zero_lt_two.trans_le hP) _
  have hM : M ≤ P^k := (le_of_lt hn).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right 1 n)).trans
      (pow_le_pow_left₀ zero_le_two hP k))
  have hD := ((le_max_left D d⁻¹).trans (le_max_left _ _)).trans hM
  have hd' := ((le_max_right D d⁻¹).trans (le_max_left _ _)).trans hM
  have hDA := ((le_max_left (D*A) (d⁻¹*A)).trans (le_max_right _ _)).trans hM
  have hiA := ((le_max_right (D*A) (d⁻¹*A)).trans (le_max_right _ _)).trans hM
  have hcLo : (P^k)⁻¹ ≤ d := by
    simpa only [inv_inv] using (inv_le_inv₀ hPk (inv_pos.mpr hd)).mpr hd'
  have hwLo : (P^k)⁻¹ ≤ D⁻¹/A := by
    simpa only [mul_inv_rev,div_eq_mul_inv,mul_comm] using
      (inv_le_inv₀ hPk (mul_pos (hd.trans_le hdD) hA)).mpr hDA
  exact ⟨⟨hcLo.trans hc.1,hc.2.trans hD⟩,⟨hwLo.trans hw.1,hw.2.trans hiA⟩⟩

end ChaplyginBlowup.Acoustic
