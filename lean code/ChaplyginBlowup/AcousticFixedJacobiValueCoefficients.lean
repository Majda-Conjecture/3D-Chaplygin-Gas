import ChaplyginBlowup.AcousticJacobiValueFromPressureFeedback
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPressureFixedFeedbackCap
import ChaplyginBlowup.AcousticPressureMultiplierContinuity

/-! The coefficients of the fixed-order Jacobi value source come from
the original background and the fixed spatial weight. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 18000000 in
theorem exists_fixedJacobiValueCoefficient_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (E : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T a R P : ℝ}, 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n ≤ b → ∀ {c γ : SpaceTime → ℝ} {v : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (K : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ K ≤ P^a₀ →
    let A (i : Fin 3) (j : Bool × Fin 3) (t : I) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    (∀ i j t, ContDiff ℝ ∞ (A i j t)) ∧
    (∀ i j, HasContinuousBoundedSpatialDerivativesTo (n+1) (A i j)) ∧
    ∀ i j (l : List (Fin 3)), l.length ≤ n+1 → ∀ t x, ‖orderedDerivative (l.map axis) (A i j t) x‖ ≤ P^d := by
  obtain ⟨C,hC,hSup⟩ := exists_physicalAcousticFeedback_fixedSup_of_background E
  obtain ⟨S,hS,hFromPressure⟩ := exists_jacobiBesselValueMultiplier_spatialSup_from_pressureFeedback
  let m := b+1
  let D := (3:ℝ)/2*(2:ℝ)^((m+1)^2)
  let H := 3*(1+(3:ℝ)/2)*Real.exp (11*((m:ℝ)+3)^3)
  let L := S*((‖staticPressureFeedbackMap‖+1)*D+3*C*H)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ)<2)
  let q := 4*(m+3)+a₀
  refine ⟨q+k,?_⟩
  intro T a R P hR hP ha n hn c γ v I hRange hv hc hγ Bg Γ K hBg hΓ hBg₀ hΓ₀ hLow A
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
  have hFeedback := (pressureFeedback_continuousBoundedSpatialDerivatives_of_background (a := a) hR₀ (n+1)
    hv hc hγ Bg Γ (fun t l e hl => hBg t l e (hl.trans_le (by omega)))
    (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hBg₀ hΓ₀).2
  let g := conjugatingLogGradient a R
  have hg := conjugatingLogGradient_contDiff a hR₀
  obtain ⟨B,hB,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR₀
  have hG : HasContinuousBoundedSpatialDerivativesTo (T := T) (n+1) (fun _ => g) :=
    of_timeIndependent g hg (fun l _ => ⟨B l,hB l⟩)
  let toComplex := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)
  have hAJ (i : Fin 3) (j : Bool × Fin 3) :
      (∀ t, ContDiff ℝ ∞ (A i j t)) ∧ HasContinuousBoundedSpatialDerivativesTo (n+1) (A i j) := by
    rcases j with ⟨flag,j⟩
    cases flag with
    | false =>
      let M := toComplex.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
      change (∀ t : I, ContDiff ℝ ∞ (fun x => M (g x))) ∧
        HasContinuousBoundedSpatialDerivativesTo (n+1) (fun (_ : I) x => M (g x))
      exact ⟨fun _ => M.contDiff.comp hg,hG.map M (fun _ => hg)⟩
    | true =>
      let proj := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
      let eval := ContinuousLinearMap.apply ℝ AcousticFibre (energyPairMap (0,axis j))
      let M := toComplex.comp (-(proj.comp eval))
      have he : A i (true,j) = fun t x => M (Q t x) := by
        funext t x
        change toComplex (jacobiBesselValueCoefficient a R v i (true,j) (t,x)) =
          toComplex (-((weightedKineticPressureFeedback a R c v (t,x) (energyPairMap (0,axis j))).snd i))
        congr 1
        rw [weightedKineticPressureFeedback_snd]
        change _ = -((weightedPressureOperator a R c v (t,x) (0,axis j)) i)
        rw [weightedPressureOperator_apply]
        simp only [jacobiBesselValueCoefficient,conjugatingPressureSource,if_true,mul_zero,zero_smul,sub_zero,
          PiLp.add_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul]
        ring
      rw [he]
      exact ⟨fun t => M.contDiff.comp (hFeedback.1 t),hFeedback.2.map M hFeedback.1⟩
  refine ⟨fun i j => (hAJ i j).1,fun i j => (hAJ i j).2,?_⟩
  let N₀ := weightedInverseBackgroundSobolevNorm (b+2) Bg Γ K
  let N := (3:ℝ)^(b+4)*N₀
  have hBack := pressureBackground_derivative_norms_of_SobolevTrace (b+2) Bg Γ K hBg hΓ hBg₀ hΓ₀ hv hc hγ
  have hN : 0 < N := mul_pos (by positivity) (zero_lt_one.trans_le hBack.1)
  have hNcap : N ≤ 3*P^a₀ := calc
    N = 3*((3:ℝ)^(b+3)*N₀) := by dsimp only [N]; rw [show b+4 = b+3+1 by omega,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLow (by norm_num)
  have hBgN : ‖spatialSobolevTraceSize Bg (b+4)‖ ≤ N₀ := by
    dsimp only [N₀,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize K (b+2))]
  have hΓN : ‖spatialSobolevTraceSize Γ (b+3)‖ ≤ N₀ := by
    dsimp only [N₀,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize Bg (b+4)),norm_nonneg (spatialSobolevTraceSize K (b+2))]
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hF (t : I) : ContDiff ℝ ∞ (F t) := energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  let fst := WithLp.fstL 2 ℝ ℝ Space
  let snd := WithLp.sndL 2 ℝ ℝ Space
  have hfst : ‖fst‖ ≤ 1 := by
    apply fst.opNorm_le_bound zero_le_one
    intro z
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hsnd : ‖snd‖ ≤ 1 := by
    apply snd.opNorm_le_bound zero_le_one
    intro z
    change ‖z.snd‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z
  have hCap (j : ℕ) (hj : j ≤ b+4) {u z : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1)
      (hz : 0 ≤ z) (hz₁ : z ≤ N₀) : (3:ℝ)^j*(u*z) ≤ N :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) ((mul_le_mul hu₁ hz₁ hz zero_le_one).trans_eq (one_mul _))
      (mul_nonneg hu hz) (by positivity)
  have hV (t : I) (j : ℕ) (hj : j ≤ m+3) :
      let w := iteratedFDeriv ℝ j (fun x => v (t,x))
      MemLp w 2 (volume : Measure Space) ∧ lpNorm w 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace (show j ≤ b+4 by omega) snd Bg F hF hBg hBg₀ t
    exact ⟨h.1,h.2.trans (hCap _ (by omega) (norm_nonneg _) hsnd (norm_nonneg _) hBgN)⟩
  have hSound (t : I) (j : ℕ) (hj : j ≤ m+2) :
      let w := iteratedFDeriv ℝ j (fun x => c (t,x)-1)
      MemLp w 2 (volume : Measure Space) ∧ lpNorm w 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace (show j ≤ b+4 by omega) fst Bg F hF hBg hBg₀ t
    exact ⟨h.1,h.2.trans (hCap _ (by omega) (norm_nonneg _) hfst (norm_nonneg _) hBgN)⟩
  have hMass (t : I) (j : ℕ) (hj : j ≤ m+2) :
      let w := iteratedFDeriv ℝ j (fun x => γ (t,x))
      MemLp w 2 (volume : Measure Space) ∧ lpNorm w 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace (show j ≤ b+3 by omega)
      (ContinuousLinearMap.id ℝ ℝ) Γ (fun s x => γ (s,x)) hγ hΓ hΓ₀ t
    exact ⟨h.1,h.2.trans (hCap _ (by omega) (norm_nonneg _) (by simp) (norm_nonneg _) hΓN)⟩
  have hBase : max 1 R⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hR)
  have hWeight : |a| * (max 1 R⁻¹)^(m+1)*(2:ℝ)^((m+1)^2) ≤ D := by
    rw [hBase,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hFactor : (max 1 R⁻¹)^(m+3)*acousticFeedbackDerivativeFactor a P (m+2) ≤ P^(4*(m+3))*H := by
    rw [hBase,one_pow,one_mul]
    have hh : 0 ≤ acousticFeedbackDerivativeFactor a P (m+2) := by unfold acousticFeedbackDerivativeFactor; positivity
    calc
      _ ≤ (2:ℝ)^(m+2)*acousticFeedbackDerivativeFactor a P (m+2) :=
        le_mul_of_one_le_left hh (one_le_pow₀ (by norm_num))
      _ ≤ (3*(1+|a|))*P^(4*(m+2+1))*Real.exp (11*((((m+2:ℕ):ℝ))+1)^3) :=
        acousticFeedbackDerivativeFactor_le hP (m+2)
      _ ≤ _ := by
        rw [show m+2+1 = m+3 by omega,show (((m+2:ℕ):ℝ))+1 = (m:ℝ)+3 by push_cast; ring]
        dsimp only [H]
        have h : 3*(1+|a|) ≤ 3*(1+(3:ℝ)/2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) (by norm_num)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)).trans_eq (by ring)
  intro i j l hl t x
  have hlm : l.length ≤ m := hl.trans (by omega)
  have hQcap := hSup (a := a) hR₀ hP hN (t:ℝ) c γ v m (hv t) (hc t) (hγ t) (hRange t)
    (hV t) (hSound t) (hMass t) (Q t) staticPressureFeedbackMap (.inl ⟨rfl,rfl⟩) (hFeedback.1 t) l hlm x
  have hA₀ := (hFromPressure a hR₀ c v (t:ℝ) (hFeedback.1 t) i j m l hlm x).1
  calc
    _ ≤ S*(‖orderedDerivative (l.map axis) (Q t) x‖+
      |a| * (max 1 R⁻¹)^(m+1)*(2:ℝ)^((m+1)^2)) := hA₀
    _ ≤ S*((‖staticPressureFeedbackMap‖+1)*D+C*((P^(4*(m+3))*H)*(3*P^a₀))) := by
      change ‖orderedDerivative (l.map axis) (Q t) x‖ ≤
        ‖staticPressureFeedbackMap‖*(|a| * (max 1 R⁻¹)^(m+1)*(2:ℝ)^((m+1)^2))+
          C*((max 1 R⁻¹)^(m+3)*acousticFeedbackDerivativeFactor a P (m+2))*N at hQcap
      rw [mul_assoc C] at hQcap
      have h := hQcap.trans (add_le_add (mul_le_mul_of_nonneg_left hWeight (norm_nonneg staticPressureFeedbackMap))
        (mul_le_mul_of_nonneg_left (mul_le_mul hFactor hNcap hN.le (by positivity)) hC.le))
      exact mul_le_mul_of_nonneg_left ((add_le_add h hWeight).trans_eq (by ring)) hS.le
    _ ≤ P^q*L := by
      have hq : 1 ≤ P^q := one_le_pow₀ hP₁
      calc
        _ = S*((‖staticPressureFeedbackMap‖+1)*D+P^q*(3*C*H)) := by dsimp only [q]; rw [pow_add]; ring
        _ ≤ S*(P^q*((‖staticPressureFeedbackMap‖+1)*D)+P^q*(3*C*H)) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hq) le_rfl) hS.le
        _ = _ := by dsimp only [L]; ring
    _ ≤ P^q*P^k := mul_le_mul_of_nonneg_left (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) (by positivity)
    _ = _ := (pow_add _ _ _).symm

end ChaplyginBlowup.Acoustic
