import ChaplyginBlowup.AcousticSoundEnergyTraceReadout
import Mathlib.Analysis.Real.Pi.Bounds

/-! The explicit order-zero cost of the actual weighted trace is a fixed
power of the original low-order physical controls. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 6500000 in
/-- Bound the constant in the order-zero weighted readout. The exponent is
chosen before the slab, the solution, and the source are specified. -/
theorem exists_weightedInverseZeroOrderCost_le_pow (a₀ : ℕ) :
    ∃ d : ℕ, ∀ {P T I M K a A α κ cMax Cρ q : ℝ}, 2 ≤ P →
      0 < T → 0 < a → 0 < κ → 0 ≤ I → 0 ≤ M → 0 ≤ K → 0 ≤ A →
      0 ≤ α → 0 ≤ cMax → 0 ≤ q →
      T⁻¹ ≤ P^a₀ → a⁻¹ ≤ P^a₀ → κ⁻¹ ≤ P^a₀ →
      I ≤ P^a₀ → M ≤ P^a₀ → K ≤ P^a₀ → A ≤ P^a₀ →
      α ≤ P^a₀ → cMax ≤ P^a₀ → |Cρ| ≤ P^a₀ → q ≤ P^a₀ →
      let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
        (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
      let Csound := 1+(cMax^2+1)*‖P₀‖
      let Ctrace := 1+2*((A/a)*‖acousticVectorL2‖)
      let Ckin := Real.sqrt M*(1+K*α+(Real.pi/T)*α)*(α/κ)
      Csound*(Ctrace*(2*I)+2*Ckin*q)*(Cρ^2+1) ≤ P^d := by
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (‖P₀‖+‖acousticVectorL2‖+Real.pi)
    (show (1:ℝ) < 2 by norm_num)
  let k := max 1 (max a₀ e)
  refine ⟨k*19,?_⟩
  intro P T I M K a A α κ cMax Cρ q hP hT ha hκ hI hM hK hA hα hc hq
    hT₀ ha₀ hκ₀ hI₀ hM₀ hK₀ hA₀ hα₀ hc₀ hρ₀ hq₀ _ Csound Ctrace Ckin
  let U := P^k
  have hp : 1 ≤ P := one_le_two.trans hP
  have hU : 2 ≤ U := hP.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hp (le_max_left 1 (max a₀ e)))
  have hU₁ := one_le_two.trans hU
  have hU₀ := zero_le_two.trans hU
  have hCtrl : P^a₀ ≤ U := pow_le_pow_right₀ hp ((le_max_left a₀ e).trans (le_max_right 1 _))
  have hC : ‖P₀‖+‖acousticVectorL2‖+Real.pi ≤ U :=
    he.le.trans ((pow_le_pow_left₀ zero_le_two hP _).trans
      (pow_le_pow_right₀ hp ((le_max_right a₀ e).trans (le_max_right 1 _))))
  have hP₀ : ‖P₀‖ ≤ U := by linarith only [hC,Real.pi_pos,norm_nonneg acousticVectorL2]
  have hV₀ : ‖acousticVectorL2‖ ≤ U := by linarith only [hC,Real.pi_pos,norm_nonneg P₀]
  have hπ : Real.pi ≤ U := by linarith only [hC,norm_nonneg P₀,norm_nonneg acousticVectorL2]
  have hpw {i j : ℕ} (hij : i ≤ j) : U^i ≤ U^j := pow_le_pow_right₀ hU₁ hij
  have hone (i : ℕ) : 1 ≤ U^i := one_le_pow₀ hU₁
  have hSound : Csound ≤ 3*U^3 := calc
    _ ≤ 1+(U^2+1)*U := by
      dsimp only [Csound]
      exact add_le_add le_rfl (mul_le_mul
        (add_le_add (pow_le_pow_left₀ hc (hc₀.trans hCtrl) 2) le_rfl) hP₀ (norm_nonneg _) (by positivity))
    _ = 1+U^3+U := by ring
    _ ≤ U^3+U^3+U^3 := add_le_add (add_le_add (hone 3) le_rfl)
      (by simpa only [pow_one] using hpw (show (1:ℕ) ≤ 3 by decide))
    _ = _ := by ring
  have hTrace : Ctrace ≤ 3*U^3 := calc
    _ ≤ 1+2*((U*U)*U) := by
      dsimp only [Ctrace]
      rw [div_eq_mul_inv]
      gcongr <;> first
        | exact hA₀.trans hCtrl
        | exact ha₀.trans hCtrl
    _ = 1+2*U^3 := by ring
    _ ≤ U^3+2*U^3 := add_le_add (hone 3) le_rfl
    _ = _ := by ring
  have hsqrt : Real.sqrt M ≤ U :=
    (Real.sqrt_le_iff.mpr ⟨hU₀,(hM₀.trans hCtrl).trans
      (by simpa only [pow_one] using hpw (show (1:ℕ) ≤ 2 by decide))⟩)
  have hKin : Ckin ≤ 3*U^6 := calc
    _ ≤ U*(1+U*U+(U*U)*U)*(U*U) := by
      dsimp only [Ckin]
      rw [div_eq_mul_inv Real.pi T,div_eq_mul_inv α κ]
      gcongr <;> first
        | exact hsqrt
        | exact hK₀.trans hCtrl
        | exact hα₀.trans hCtrl
        | exact hπ
        | exact hT₀.trans hCtrl
        | exact hκ₀.trans hCtrl
    _ = U^3+U^5+U^6 := by ring
    _ ≤ U^6+U^6+U^6 := add_le_add (add_le_add (hpw (by decide)) (hpw (by decide))) le_rfl
    _ = _ := by ring
  have hρ : Cρ^2+1 ≤ 2*U^2 := calc
    _ ≤ U^2+1 := by
      rw [← sq_abs Cρ]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hρ₀.trans hCtrl) 2) le_rfl
    _ ≤ U^2+U^2 := add_le_add le_rfl (hone 2)
    _ = _ := by ring
  calc
    _ ≤ (3*U^3)*((3*U^3)*(2*U)+2*(3*U^6)*U)*(2*U^2) := by
      have hSpos : 0 ≤ Csound := by dsimp only [Csound]; positivity
      have hTrpos : 0 ≤ Ctrace := by dsimp only [Ctrace]; positivity
      have hKpos : 0 ≤ Ckin := by dsimp only [Ckin]; positivity
      gcongr <;> first
        | exact hSound
        | exact hTrace
        | exact hI₀.trans hCtrl
        | exact hKin
        | exact hq₀.trans hCtrl
    _ = 36*(U^9+U^12) := by ring
    _ ≤ 36*(U^12+U^12) := mul_le_mul_of_nonneg_left (add_le_add (hpw (by decide)) le_rfl) (by norm_num)
    _ = 72*U^12 := by ring
    _ ≤ U^7*U^12 := mul_le_mul_of_nonneg_right
      ((by norm_num : (72:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ zero_le_two hU _)) (pow_nonneg hU₀ _)
    _ = P^(k*19) := by rw [← pow_add,show 7+12 = 19 by decide,pow_mul]

end ChaplyginBlowup.Acoustic
