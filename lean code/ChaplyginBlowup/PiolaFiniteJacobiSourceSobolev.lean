import ChaplyginBlowup.PiolaFiniteSlabProductBudget
import ChaplyginBlowup.PiolaSlabProductBudget
import ChaplyginBlowup.PiolaPhysicalSourceReadout
import ChaplyginBlowup.AcousticPressureCommutatorIdentity
import ChaplyginBlowup.PiolaSobolevOrderCost

/-! Estimate the two original right hand sides in the projected Jacobi
equation. Their Sobolev derivatives are identified by the zeroth
physical formulas and uniqueness of spatial weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 31000000 in
theorem exists_finite_piolaJacobiSource_Sobolev_twoOrders_of_pullbacks (b a : ℕ) (hb : 4 ≤ b)
    (θ : ℕ → ℝ := fun j => ((j:ℝ)+1)^4) (hθ : ∀ j, 0 ≤ θ j := by intro j; positivity) :
    ∃ dFixed d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X v G₀ G₁ : SpaceTime → Space),
    let τ := timeMeasure T
    let e := slabSpatialSlices T
    let C (z : SpaceTime) := (velocityJacobian X z).adjoint
    let D (z : SpaceTime) := (C z).comp (velocityJacobian v (flowLift X z)).adjoint
    ∀ (A A' B B' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hA : FinitePiolaSpatialCoefficients T m A)
      (hB : FinitePiolaSpatialCoefficients T m B)
      (hAb : ∀ l : List Space, l.length ≤ b → MemLp (A l) ∞ (labelSlabMeasure T))
      (hBb : ∀ l : List Space, l.length ≤ b → MemLp (B l) ∞ (labelSlabMeasure T)),
    EqOn (A []) C (slabInterior T : Set SpaceTime) →
    EqOn (B []) D (slabInterior T : Set SpaceTime) →
    let L := piolaSlabMultiplierTo b hAb
    let M := piolaSlabMultiplierTo b hBb
    (∀ I : List (Fin 3), I.length ≤ b → ‖L (I.map axis)‖ ≤ P^a ∧ ‖M (I.map axis)‖ ≤ P^a) →
    ∀ {K₀ K₁ H : ℝ}, 0 < K₀ → 0 ≤ K₁ → 0 ≤ H → K₀ ≤ P^a →
    let J (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(θ m))
    K₁ ≤ J a*H →
    let Estimates (F F' : List Space → SpaceTime → Space →L[ℝ] Space) (t : ℝ) :=
      let r (l : List Space) (x : Space) := spatialOperatorEntries (F' l (t,x))
      (∀ l ≠ [], ∀ x, F' l (t,x) = F l (t,x)) ∧
      (∀ l, ContDiff ℝ ∞ (r l)) ∧
      (∀ l q x, fderiv ℝ (r l) x q = r (q::l) x) ∧
      (∀ l : List Space, l.length ≤ m → MemLp (r l) 2 (volume : Measure Space)) ∧
      (∀ I : List (Fin 3), I.length ≤ b → lpNorm (r (I.map axis)) 2 volume ≤ K₀) ∧
      ∀ I : List (Fin 3), I.length ≤ m → lpNorm (r (I.map axis)) 2 volume ≤ K₁
    (∀ᵐ t ∂τ, Estimates A A' t) → (∀ᵐ t ∂τ, Estimates B B' t) →
    ∀ (U₀ U₁ : List Space → spaceFirstL2 T),
    HasSpatialWeakDerivativesTo m U₀ → HasSpatialWeakDerivativesTo m U₁ →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (U₀ []) t x = G₀ (flowLift X (t,x))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (U₁ []) t x = G₁ (flowLift X (t,x))) →
    ∀ {F₀ F : ℝ}, 0 ≤ F₀ → 0 ≤ F →
    labelTimeSobolevNorm U₀ b+labelTimeSobolevNorm U₁ b ≤ P^a*F₀ →
    labelTimeSobolevNorm U₀ m+labelTimeSobolevNorm U₁ m ≤ J a*(F+H*F₀) →
    ∃ d₀ d₁ : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m d₀ ∧ HasSpatialWeakDerivativesTo m d₁ ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (d₀ []) t x = C (t,x) (G₁ (flowLift X (t,x)))) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (d₁ []) t x =
        C (t,x) ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-G₀ (flowLift X (t,x)))) ∧
      labelTimeSobolevNorm d₀ b+labelTimeSobolevNorm d₁ b ≤ P^dFixed*F₀ ∧
      labelTimeSobolevNorm d₀ m+labelTimeSobolevNorm d₁ m ≤ J d*(F+H*F₀) := by
  obtain ⟨Cprod,hCprod,hProd⟩ := exists_tame_finitePiolaSlabProduct_Sobolev_bound
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt Cprod (by norm_num : (1:ℝ) < 2)
  let s := 2*b+2*a+k+7
  refine ⟨s+b+2,s+3,?_⟩
  intro T P hP m hbm X v G₀ G₁ τ e C D A A' B B' hA hB hAb hBb hA₀ hB₀ L M hCap
    K₀ K₁ H hK₀ hK₁ hH hK₀P J hK₁P Estimates hAest hBest
    U₀ U₁ hU₀ hU₁ hU₀base hU₁base F₀ F hF₀ hF hSource₀ hSource₁
  let W₀ := piolaOrderedProduct A U₁
  let W₁ := piolaOrderedProduct B U₁
  let W₂ := piolaOrderedProduct A U₀
  let W := W₁-W₂
  have hm : 4 ≤ m := hb.trans hbm
  have hW₀ : HasSpatialWeakDerivativesTo m W₀ := hA.orderedProduct_weakDerivatives hm U₁ hU₁
  have hW₁ : HasSpatialWeakDerivativesTo m W₁ := hB.orderedProduct_weakDerivatives hm U₁ hU₁
  have hW₂ : HasSpatialWeakDerivativesTo m W₂ := hA.orderedProduct_weakDerivatives hm U₀ hU₀
  have hW : HasSpatialWeakDerivativesTo m W := fun l x hl => (hW₁ l x hl).sub (hW₂ l x hl)
  have hBase (R : List Space → SpaceTime → Space →L[ℝ] Space)
      (hR : ∀ l : List Space, l.length ≤ b → MemLp (R l) ∞ (labelSlabMeasure T))
      (K : SpaceTime → Space →L[ℝ] Space) (hR₀ : EqOn (R []) K (slabInterior T : Set SpaceTime))
      (U : List Space → spaceFirstL2 T) :
      ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (piolaOrderedProduct R U []) t x =
        K (t,x) (e.symm (U []) t x) := by
    have hMem := slabProductMemLp_of_bounded (hR [] (Nat.zero_le _)) (U [])
    rw [piolaOrderedProduct_nil,piolaSlabProduct_eq_of_memLp hMem]
    filter_upwards [slabProduct_slices_ae (R []) (U []) hMem,ae_timeInterior T] with t ht hTime
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun M : Space →L[ℝ] Space => M (e.symm (U []) t x))
      (hR₀ (show (t,x) ∈ (slabInterior T : Set SpaceTime) from ⟨hTime,mem_univ x⟩)))
  have hS₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (W₀ []) t x = C (t,x) (G₁ (flowLift X (t,x))) := by
    filter_upwards [hBase A hAb C hA₀ U₁,hU₁base] with t ht hu
    filter_upwards [ht,hu] with x hx hy
    simpa only [W₀,hy] using hx
  have hS₁ : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (W []) t x =
      C (t,x) ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-G₀ (flowLift X (t,x))) := by
    change ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (W₁ []-W₂ []) t x = _
    rw [map_sub]
    filter_upwards [hBase B hBb D hB₀ U₁,hBase A hAb C hA₀ U₀,hU₁base,hU₀base,
      Lp.coeFn_sub (e.symm (W₁ [])) (e.symm (W₂ []))] with t ht hs h₁ h₀ hSub
    change (e.symm (W₁ [])-e.symm (W₂ [])) t = e.symm (W₁ []) t-e.symm (W₂ []) t at hSub
    rw [hSub]
    filter_upwards [ht,hs,h₁,h₀,Lp.coeFn_sub (e.symm (W₁ []) t) (e.symm (W₂ []) t)]
      with x hx hy h₁x h₀x hsub
    change (e.symm (W₁ []) t-e.symm (W₂ []) t) x =
      e.symm (W₁ []) t x-e.symm (W₂ []) t x at hsub
    rw [hsub,hx,hy,h₁x,h₀x]
    simp only [D,comp_apply,map_sub]
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hRaw (R R' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hR : FinitePiolaSpatialCoefficients T m R)
      (hRb : ∀ l : List Space, l.length ≤ b → MemLp (R l) ∞ (labelSlabMeasure T))
      (hCap' : ∀ (I : List (Fin 3)), I.length ≤ b → ‖piolaSlabMultiplierTo b hRb (I.map axis)‖ ≤ P^a)
      (hEst : ∀ᵐ t ∂τ, Estimates R R' t)
      (U : List Space → spaceFirstL2 T) (hU : HasSpatialWeakDerivativesTo m U) :=
    hProd hb hbm (le_refl m) R R' hR hRb U hU hK₀ hK₁ (pow_nonneg hP₀ a) hCap' hEst
  have hRaw₀ := hRaw A A' hA hAb (fun I hI => (hCap I hI).1) hAest U₁ hU₁
  have hRaw₁ := hRaw B B' hB hBb (fun I hI => (hCap I hI).2) hBest U₁ hU₁
  have hRaw₂ := hRaw A A' hA hAb (fun I hI => (hCap I hI).1) hAest U₀ hU₀
  have hθm := hθ m
  let z := P^(m+1)*Real.exp (θ m)
  have hPz : P ≤ z := calc
    _ ≤ P^(m+1) := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hz₂ := hP.trans hPz
  have hz₁ := one_le_two.trans hz₂
  have hz₀ := zero_le_one.trans hz₁
  have hPow (i : ℕ) : z^i = J i := by
    dsimp only [z,J]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (m+1) i]
  let F₁ := F+H*F₀
  have hHF : H*F₀ ≤ F₁ := le_add_of_nonneg_left hF
  have hF₁ : 0 ≤ F₁ := add_nonneg hF (mul_nonneg hH hF₀)
  have hTwo₀ : (2:ℝ)^b ≤ P^b := pow_le_pow_left₀ zero_le_two hP _
  have hTwo₁ : (2:ℝ)^m ≤ z := calc
    _ ≤ P^m := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ P^(m+1) := pow_le_pow_right₀ hP₁ (Nat.le_succ _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hThree (j : ℕ) (hj : j ≤ m+1) : (3:ℝ)^j ≤ z^2 := calc
    _ ≤ (P^2)^j := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP _)) _
    _ ≤ (P^2)^(m+1) := pow_le_pow_right₀ (one_le_pow₀ hP₁) hj
    _ = (P^(m+1))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (m+1)]
    _ ≤ z^2 := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) _
  have hAdd₀ : 1+(2:ℝ)^b ≤ P^(b+1) := calc
    _ ≤ P^b+P^b := add_le_add (one_le_pow₀ hP₁) hTwo₀
    _ = 2*P^b := by ring
    _ ≤ P*P^b := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := (pow_succ' _ _).symm
  have hAdd₁ : 1+(2:ℝ)^b ≤ z^2 := calc
    _ ≤ z+z := add_le_add hz₁ ((pow_le_pow_right₀ (by norm_num) hbm).trans hTwo₁)
    _ = 2*z := by ring
    _ ≤ z*z := mul_le_mul_of_nonneg_right hz₂ hz₀
    _ = _ := by ring
  have hPd : P^a ≤ z^a := pow_le_pow_left₀ hP₀ hPz _
  have hNorms (U W : List Space → spaceFirstL2 T)
      (hL : labelTimeSobolevNorm U b ≤ P^a*F₀)
      (hU : labelTimeSobolevNorm U m ≤ J a*F₁) :
      let L₀ := labelTimeSobolevNorm U b
      let L₁ := labelTimeSobolevNorm U m
      let R₀ := (1+(2:ℝ)^b)*P^a*L₀
      let R₁ := R₀+P^a*L₁+Cprod*(2:ℝ)^m*(K₁*((3:ℝ)^(b+1)*L₀)+K₀*((3:ℝ)^m*L₁))
      labelTimeSobolevNorm W b ≤ (2:ℝ)^b*R₀ →
      labelTimeSobolevNorm W m ≤ (2:ℝ)^m*R₁ →
      labelTimeSobolevNorm W b ≤ P^s*F₀ ∧ labelTimeSobolevNorm W m ≤ z^s*F₁ := by
    intro L₀ L₁ R₀ R₁ hWlo hWhi
    have hL₀ : 0 ≤ L₀ := labelTimeSobolevNorm_nonneg _ _
    have hL₁ : 0 ≤ L₁ := labelTimeSobolevNorm_nonneg _ _
    constructor
    · calc
        _ ≤ P^b*(P^(b+1)*P^a*(P^a*F₀)) := hWlo.trans
          (mul_le_mul hTwo₀ (mul_le_mul (mul_le_mul_of_nonneg_right hAdd₀ (pow_nonneg hP₀ _))
            hL hL₀ (by positivity)) (by positivity) (by positivity))
        _ = P^(b+(b+1)+a+a)*F₀ := by simp only [pow_add,pow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)) hF₀
    · have hT : L₁ ≤ z^a*F₁ := hU.trans_eq (by rw [hPow])
      have hT₀ : L₀ ≤ z^a*F₀ := hL.trans (mul_le_mul_of_nonneg_right hPd hF₀)
      have hR₀ : R₀ ≤ z^(2*a+2)*F₁ := calc
        _ ≤ z^2*z^a*(z^a*F₁) := mul_le_mul (mul_le_mul hAdd₁ hPd (by positivity) (by positivity))
          ((labelTimeSobolevNorm_monotone U hbm).trans hT)
          hL₀ (by positivity)
        _ = _ := by rw [show 2*a+2 = 2+a+a by omega,pow_add z (2+a) a,pow_add z 2 a]; ring
      have hLead : P^a*L₁ ≤ z^(2*a+2)*F₁ := calc
        _ ≤ z^a*(z^a*F₁) := mul_le_mul hPd hT hL₁ (by positivity)
        _ = z^(a+a)*F₁ := by rw [pow_add,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by omega)) hF₁
      have hMix : K₁*((3:ℝ)^(b+1)*L₀) ≤ z^(2*a+2)*F₁ := calc
        _ ≤ (z^a*H)*(z^2*(z^a*F₀)) := mul_le_mul (hK₁P.trans_eq (by rw [hPow]))
          (mul_le_mul (hThree (b+1) (Nat.succ_le_succ hbm)) hT₀ hL₀ (by positivity)) (by positivity) (by positivity)
        _ = z^(2*a+2)*(H*F₀) := by rw [show 2*a+2 = a+2+a by omega,pow_add z (a+2) a,pow_add z a 2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hHF (by positivity)
      have hHigh : K₀*((3:ℝ)^m*L₁) ≤ z^(2*a+2)*F₁ := calc
        _ ≤ z^a*(z^2*(z^a*F₁)) := mul_le_mul (hK₀P.trans hPd)
          (mul_le_mul (hThree m (Nat.le_succ _)) hT hL₁ (by positivity)) (by positivity) (by positivity)
        _ = _ := by rw [show 2*a+2 = a+2+a by omega,pow_add z (a+2) a,pow_add z a 2]; ring
      let r := k+2*a+4
      have hComm : Cprod*(2:ℝ)^m*(K₁*((3:ℝ)^(b+1)*L₀)+K₀*((3:ℝ)^m*L₁)) ≤ z^r*F₁ := calc
        _ ≤ z^k*z*(z^(2*a+2)*F₁+z^(2*a+2)*F₁) :=
          mul_le_mul (mul_le_mul (hk.le.trans (pow_le_pow_left₀ zero_le_two hz₂ _)) hTwo₁
            (by positivity) (by positivity)) (add_le_add hMix hHigh) (by positivity) (by positivity)
        _ = 2*(z^(k+1+(2*a+2))*F₁) := by rw [pow_add z (k+1) (2*a+2),pow_succ']; ring
        _ ≤ z*(z^(k+1+(2*a+2))*F₁) := mul_le_mul_of_nonneg_right hz₂ (by positivity)
        _ = _ := by dsimp only [r]; rw [show k+2*a+4 = k+1+(2*a+2)+1 by omega,pow_succ']; ring
      have hUp : z^(2*a+2)*F₁ ≤ z^r*F₁ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by dsimp only [r]; omega)) hF₁
      have hR₁ : R₁ ≤ 3*(z^r*F₁) := by
        dsimp only [R₁]
        linarith only [hR₀.trans hUp,hLead.trans hUp,hComm]
      have hR₁₀ : 0 ≤ R₁ := by dsimp only [R₁,R₀]; positivity
      calc
        _ ≤ z*(3*(z^r*F₁)) := hWhi.trans (mul_le_mul hTwo₁ hR₁ hR₁₀ hz₀)
        _ ≤ z*(z^2*(z^r*F₁)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hz₂ _)) (by positivity)) hz₀
        _ = z^(3+r)*F₁ := by rw [pow_add z 3 r]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by dsimp only [s,r]; omega)) hF₁
  have hU₀lo := (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg U₁ b)).trans hSource₀
  have hU₁lo := (le_add_of_nonneg_left (labelTimeSobolevNorm_nonneg U₀ b)).trans hSource₀
  have hU₀hi := (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg U₁ m)).trans hSource₁
  have hU₁hi := (le_add_of_nonneg_left (labelTimeSobolevNorm_nonneg U₀ m)).trans hSource₁
  have hSize₀ := hNorms U₁ W₀ hU₁lo hU₁hi hRaw₀.1 hRaw₀.2
  have hSize₁ := hNorms U₁ W₁ hU₁lo hU₁hi hRaw₁.1 hRaw₁.2
  have hSize₂ := hNorms U₀ W₂ hU₀lo hU₀hi hRaw₂.1 hRaw₂.2
  have hOutput (n : ℕ) {X : ℝ} (hX : 0 ≤ X)
      (h₀ : labelTimeSobolevNorm W₀ n ≤ X) (h₁ : labelTimeSobolevNorm W₁ n ≤ X)
      (h₂ : labelTimeSobolevNorm W₂ n ≤ X) :
      labelTimeSobolevNorm W₀ n+labelTimeSobolevNorm W n ≤ (1+2*(2:ℝ)^n)*X := by
    have hTwo : labelTimeSobolevNorm W n ≤ (2:ℝ)^n*(2*X) := by
      apply labelTimeSobolevNorm_le_of_wordMaximum W n (by positivity)
      intro j hj
      apply Finset.sup'_le
      intro I _
      let l := (List.ofFn I).map axis
      change ‖W₁ l-W₂ l‖ ≤ _
      exact (norm_sub_le _ _).trans ((add_le_add
        (((norm_weakWord_le_maximum W₁ I).trans (spatialWordMaximum_le_labelTimeSobolevNorm W₁ hj)).trans h₁)
        (((norm_weakWord_le_maximum W₂ I).trans (spatialWordMaximum_le_labelTimeSobolevNorm W₂ hj)).trans h₂)).trans_eq
        (by ring))
    exact (add_le_add h₀ hTwo).trans_eq (by ring)
  have hFin₀ : 1+2*(2:ℝ)^b ≤ P^(b+2) := calc
    _ ≤ 3*(2:ℝ)^b := by
      have hTwo : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
      linarith only [hTwo]
    _ ≤ P^2*P^b := mul_le_mul
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP _)) hTwo₀ (by positivity) (by positivity)
    _ = _ := by rw [pow_add P b 2]; ring
  have hFin₁ : 1+2*(2:ℝ)^m ≤ z^3 := calc
    _ ≤ 3*z := by linarith only [hz₁,hTwo₁]
    _ ≤ z^2*z := mul_le_mul_of_nonneg_right
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hz₂ _)) hz₀
    _ = z^3 := (pow_succ z 2).symm
  refine ⟨W₀,W,hW₀,hW,hS₀,hS₁,?_,?_⟩
  · calc
      _ ≤ (1+2*(2:ℝ)^b)*(P^s*F₀) := hOutput b (by positivity) hSize₀.1 hSize₁.1 hSize₂.1
      _ ≤ P^(b+2)*(P^s*F₀) := mul_le_mul_of_nonneg_right hFin₀ (by positivity)
      _ = _ := by rw [pow_add P (s+b) 2,pow_add P s b,pow_add P b 2]; ring
  · rw [← hPow]
    calc
      _ ≤ (1+2*(2:ℝ)^m)*(z^s*F₁) := hOutput m (by positivity) hSize₀.2 hSize₁.2 hSize₂.2
      _ ≤ z^3*(z^s*F₁) := mul_le_mul_of_nonneg_right hFin₁ (by positivity)
      _ = _ := by rw [pow_add z s 3]; ring

end ChaplyginBlowup.Acoustic
