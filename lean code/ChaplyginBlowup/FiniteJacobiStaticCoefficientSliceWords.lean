import ChaplyginBlowup.JacobiBesselValueFiniteRegularity
import ChaplyginBlowup.FiniteJacobiStaticCoefficientBudget
import ChaplyginBlowup.AcousticBesselInputTimeBounds

/-! The two spatial estimates for the static coefficient use the same
actual velocity. Only the finite spatial data through the chosen order
and the fixed lower order enter. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev
local notation "μ" => (volume : Measure Space)

set_option maxHeartbeats 12000000 in
theorem exists_finiteJacobiStaticCoefficient_weakWords_of_slices {ι : Type*}
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) (b a₀ : ℕ) :
    ∃ low high : ℕ, ∀ {T P a R : ℝ}, 0 < T → 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, b ≤ n → ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (J : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[μ] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[μ] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ J
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    let f (i j : Fin 3) (t : I) (x : Space) :=
      (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    ∃ U : Fin 3 → Fin 3 → I → List Space → HilbertSpatialL2 ℂ,
      ∀ i j t,
        (∀ l : List Space, l.length ≤ n+1 → (U i j t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (f i j t)) ∧
        HasSpatialWeakDerivativesTo (n+1) (U i j t) ∧
        (∀ k ≤ b+1, spatialWordMaximum (U i j t) k ≤ P^low) ∧
        (∀ k ≤ n+1, spatialWordMaximum (U i j t) k ≤
          P^(high*(n+2))*Real.exp ((high:ℝ)*((n:ℝ)+2)^3)*B (n+1)) := by
  obtain ⟨K,hK,hCoeff⟩ := exists_finiteJacobiStaticCoefficient_wordLp basis
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*K) (by norm_num : (1:ℝ)<2)
  obtain ⟨s₀,hs₀⟩ := pow_unbounded_of_one_lt (Real.exp (11*((b:ℝ)+2)^3)) (by norm_num : (1:ℝ)<2)
  let d := k+11
  refine ⟨k+4*(b+2)+s₀+a₀,d,?_⟩
  intro T P a R hT hP hR ha n hbn c γ v I hRange hv hc hγ G Γ J hG hΓ hG₀ hΓ₀ B hBase f
  have hP₁ := one_le_two.trans hP
  have hR₀ := zero_lt_one.trans_le hR
  have hInv : R⁻¹ ≤ (1:ℝ)⁻¹ := (inv_le_inv₀ hR₀ zero_lt_one).2 hR
  have hRi : max 1 (R⁻¹) = 1 := max_eq_left (by simpa only [inv_one] using hInv)
  have hB (j : ℕ) : 0 ≤ B j := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  let N (j : ℕ) := (3:ℝ)^(j+1)*B j
  have hFb (j : ℕ) : acousticFeedbackDerivativeFactor a P j ≤
      (3*(1+|a|))*P^(4*(j+1))*Real.exp (11*((j:ℝ)+1)^3) := by
    have h₀ : 0 ≤ acousticFeedbackDerivativeFactor a P j := by
      dsimp only [acousticFeedbackDerivativeFactor]
      positivity
    exact (le_mul_of_one_le_left h₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans
      (acousticFeedbackDerivativeFactor_le hP j)
  let A (i j : Fin 3) (t : I) (x : Space) := jacobiBesselValueCoefficient a R v i (true,j) (t,x)
  have hSmooth (i j : Fin 3) (t : I) : ContDiff ℝ ∞ (A i j t) :=
    jacobiBesselValueCoefficient_contDiff_slice (hv t) a hR₀ i (true,j)
  have hvS (t : I) : ContDiff ℝ ∞ (fun x => v (t,x)) := hv t
  have hWords (i j : Fin 3) (t : I) (l : List (Fin 3)) (w : ℕ)
      (hw : 0 < w) (hw' : w ≤ n+1) (hl : l.length ≤ w) :
      let Y := orderedDerivative (l.map axis) (f i j t)
      MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤
        P^(k+4*(w+1))*Real.exp (11*((w:ℝ)+1)^3)*N w := by
    intro Y
    let Z := orderedDerivative (l.map axis) (A i j t)
    have hZ := hCoeff (a := a) hR₀ hP c γ v w hw hRange hc hvS hγ G Γ J
      (fun s p e hp => hG s p e (by omega)) (fun s p e hp => hΓ s p e (by omega)) hG₀ hΓ₀ i j t l hl
    have hZn : lpNorm Z 2 μ ≤ K*acousticFeedbackDerivativeFactor a P w*N w := by
      simpa only [Z,A,hRi,one_pow,one_mul,N,B] using hZ.2
    have hZm : MemLp Z 2 μ := hZ.1
    have heq : Y = Complex.ofRealCLM ∘ Z := by
      funext x
      exact orderedDerivative_map isOpen_univ (l.map axis) Complex.ofRealCLM
        (hSmooth i j t).contDiffOn (mem_univ x)
    have hYm : MemLp Y 2 μ := by
      rw [heq]
      exact Complex.ofRealCLM.comp_memLp' hZm
    have heqN : lpNorm Y 2 μ = lpNorm Z 2 μ := by
      rw [← toReal_eLpNorm (p := 2) hYm.1,← toReal_eLpNorm (p := 2) hZm.1,heq]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_norm_ae (Eventually.of_forall fun x => Complex.norm_real (Z x)))
    refine ⟨hYm,?_⟩
    · rw [heqN]
      have hN : 0 ≤ N w := mul_nonneg (by positivity) (hB _)
      have hK' : K*(3*(1+|a|)) ≤ P^k := by
        calc
          _ ≤ 8*K := by
            rw [mul_comm (8:ℝ) K]
            exact mul_le_mul_of_nonneg_left (by linarith only [ha]) hK.le
          _ ≤ _ := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
      calc
        _ ≤ K*acousticFeedbackDerivativeFactor a P w*N w := hZn
        _ ≤ K*((3*(1+|a|))*P^(4*(w+1))*Real.exp (11*((w:ℝ)+1)^3))*N w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFb w) hK.le) hN
        _ = (K*(3*(1+|a|)))*(P^(4*(w+1))*Real.exp (11*((w:ℝ)+1)^3))*N w := by ring
        _ ≤ P^k*(P^(4*(w+1))*Real.exp (11*((w:ℝ)+1)^3))*N w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (by positivity)) hN
        _ = _ := by rw [pow_add]; ring
  have hBase' : N (b+1) ≤ P^a₀ :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b+1+1 ≤ b+3))
      (weightedInverseBackgroundSobolevNorm_monotone G Γ J (Nat.le_succ (b+1))) (hB _) (by positivity)).trans hBase
  have hLow : P^(k+4*(b+1+1))*Real.exp (11*((((b+1:ℕ):ℝ))+1)^3)*N (b+1) ≤ P^(k+4*(b+2)+s₀+a₀) := by
    have he : Real.exp (11*((((b+1:ℕ):ℝ))+1)^3) ≤ P^s₀ := by
      rw [show (((b+1:ℕ):ℝ))+1 = (b:ℝ)+2 by push_cast; ring]
      exact hs₀.le.trans (pow_le_pow_left₀ zero_le_two hP _)
    rw [pow_add P (k+4*(b+2)+s₀) a₀,pow_add P (k+4*(b+2)) s₀]
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hBase' (mul_nonneg (by positivity) (hB _)) (by positivity)
  have hHigh : P^(k+4*(n+1+1))*Real.exp (11*((((n+1:ℕ):ℝ))+1)^3)*N (n+1) ≤
      P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1) := by
    have h3 : (3:ℝ)^(n+2) ≤ P^(2*(n+2)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans
        (pow_le_pow_left₀ zero_le_two hP 2)) _
    have hp : k+4*(n+2)+2*(n+2) ≤ d*(n+2) := by
      have hk' : k ≤ k*(n+2) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ n+2 by omega)
      dsimp only [d]
      rw [Nat.add_mul]
      omega
    have hpow := pow_le_pow_right₀ hP₁ hp
    have he : Real.exp (11*((((n+1:ℕ):ℝ))+1)^3) ≤ Real.exp ((d:ℝ)*((n:ℝ)+2)^3) := by
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 11 ≤ d by dsimp only [d]; omega)) (by positivity))
    dsimp only [N]
    calc
      _ = (P^(k+4*(n+2))*(3:ℝ)^(n+2))*Real.exp (11*((((n+1:ℕ):ℝ))+1)^3)*B (n+1) := by ring
      _ ≤ (P^(k+4*(n+2))*P^(2*(n+2)))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) he (Real.exp_pos _).le (by positivity)) (hB _)
      _ ≤ _ := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (hB _)
  have hJets (i j : Fin 3) (t : I) := exists_smoothCoefficient_weakWords_with_bounds
    (Complex.ofRealCLM.contDiff.comp (hSmooth i j t)) (Nat.succ_le_succ hbn)
    (fun l hl => (hWords i j t l (n+1) (Nat.succ_pos _) le_rfl hl).1)
    (fun l hl => (hWords i j t l (b+1) (Nat.succ_pos _) (by omega) hl).2.trans hLow)
    (fun l hl => (hWords i j t l (n+1) (Nat.succ_pos _) le_rfl hl).2.trans hHigh)
  choose U hU using hJets
  exact ⟨U,hU⟩

end ChaplyginBlowup.Acoustic
