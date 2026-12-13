import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! The pressure, scalar mass, and displacement-velocity terms
use these three actual acoustic multipliers. Their differentiated
commutators depend on at most one high physical coefficient norm. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

def acousticFeedbackDerivativeFactor (a P : ℝ) (j : ℕ) : ℝ :=
  (1+(2:ℝ)^j*(|a| * (2:ℝ)^((j+1)^2)))*
    (2+P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3))

theorem acousticFeedbackDerivativeFactor_le {a P : ℝ} (hP : 2 ≤ P) (j : ℕ) :
    (2:ℝ)^j*acousticFeedbackDerivativeFactor a P j ≤
      (3*(1+|a|))*P^(4*(j+1))*Real.exp (11*((j:ℝ)+1)^3) := by
  let x := (j:ℝ)+1
  let U := (2:ℝ)^j*(2:ℝ)^((j+1)^2)
  let E := P^(4*(j+1))*Real.exp (8*x^3)
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hx₂ : x^2 ≤ x^3 := pow_le_pow_right₀ hx (by decide)
  have hx₃ : x ≤ x^3 := by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ (3:ℕ))
  have hj : (j:ℝ) ≤ x^3 := (le_add_of_nonneg_right zero_le_one).trans hx₃
  have hTwo : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hPow (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := calc
    _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) hTwo _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hE : 1 ≤ E := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁)
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hUU : U ≤ Real.exp (2*x^3) := by
    calc
      U = (2:ℝ)^(j+(j+1)^2) := (pow_add _ _ _).symm
      _ ≤ Real.exp (j+(j+1)^2 : ℕ) := hPow _
      _ ≤ Real.exp (2*x^3) := by
        apply Real.exp_le_exp.mpr
        push_cast
        change (j:ℝ)+x^2 ≤ 2*x^3
        linarith only [hj,hx₂]
  have h₁ : 1+|a| * U ≤ (1+|a|)*Real.exp (2*x^3) := calc
    _ ≤ (1+|a|)*U := by rw [add_mul,one_mul]; exact add_le_add hU le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hUU (by positivity)
  have h₂ : 2+E ≤ 3*E := by linarith only [hE]
  have h₃ : (2:ℝ)^j ≤ Real.exp (x^3) :=
    (hPow j).trans (Real.exp_le_exp.mpr hj)
  have hNonneg : 0 ≤ (1+|a|)*Real.exp (2*x^3) := by positivity
  change (2:ℝ)^j*((1+(2:ℝ)^j*(|a| * (2:ℝ)^((j+1)^2)))*(2+E)) ≤ _
  rw [show (2:ℝ)^j*(|a| * (2:ℝ)^((j+1)^2)) = |a| * U by dsimp only [U]; ring]
  calc
    _ ≤ Real.exp (x^3)*(((1+|a|)*Real.exp (2*x^3))*(3*E)) := by
      apply mul_le_mul h₃
        (mul_le_mul h₁ h₂ (by linarith only [hE]) hNonneg) (by positivity) (Real.exp_pos _).le
    _ = (3*(1+|a|))*P^(4*(j+1))*(Real.exp (x^3)*Real.exp (2*x^3)*Real.exp (8*x^3)) := by
      dsimp only [E]
      ring
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; dsimp only [x]; congr 2 <;> ring

theorem acousticFeedbackDerivativeFactor_with_radius_le {a R T P : ℝ}
    (hT : 0 < T) (hTR : T ≤ R) (hP : 2 ≤ P) {k : ℕ} (hInv : T⁻¹ ≤ P^k) (j : ℕ) :
    (2:ℝ)^j*(max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j ≤
      (3*(1+|a|))*P^((k+4)*(j+1))*Real.exp (11*((j:ℝ)+1)^3) := by
  have hN : max 1 (R⁻¹) ≤ P^k :=
    max_le (one_le_pow₀ (one_le_two.trans hP)) ((inv_anti₀ hT hTR).trans hInv)
  have hPow : (max 1 (R⁻¹))^(j+1) ≤ P^(k*(j+1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ ((zero_le_one).trans (le_max_left _ _)) hN _
  let E := Real.exp (11*((j:ℝ)+1)^3)
  have hFactor : 0 ≤ (2:ℝ)^j*acousticFeedbackDerivativeFactor a P j := by
    unfold acousticFeedbackDerivativeFactor
    positivity
  calc
    _ = (max 1 (R⁻¹))^(j+1)*((2:ℝ)^j*acousticFeedbackDerivativeFactor a P j) := by ring
    _ ≤ P^(k*(j+1))*((3*(1+|a|))*P^(4*(j+1))*E) :=
      mul_le_mul hPow (acousticFeedbackDerivativeFactor_le hP j) hFactor (by positivity)
    _ = (3*(1+|a|))*(P^(k*(j+1))*P^(4*(j+1)))*E := by ring
    _ = _ := by rw [← pow_add,add_mul]

set_option maxHeartbeats 9000000 in
theorem physicalAcousticFeedback_highCoefficient_growth {a R P C N B : ℝ}
    (hP : 2 ≤ P) (hR : 1 ≤ R) (ha : |a| ≤ (3:ℝ)/2)
    {k m : ℕ} (hCP : C ≤ P^k) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hNB : N ≤ (3:ℝ)^(m+1)*B) :
    C*((max 1 (R⁻¹))^(m+1)*acousticFeedbackDerivativeFactor a P m)*N ≤
      P^((k+9)*(m+1))*Real.exp (11*((m:ℝ)+1)^3)*B := by
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hRi : R⁻¹ ≤ 1 := by
    simpa only [inv_one] using (inv_le_inv₀ (zero_lt_one.trans_le hR) zero_lt_one).mpr hR
  have hCut : max 1 (R⁻¹) = 1 := max_eq_left hRi
  have hFactor₀ : 0 ≤ acousticFeedbackDerivativeFactor a P m := by
    unfold acousticFeedbackDerivativeFactor
    positivity
  have hSeven : 3*(1+|a|) ≤ P^3 := (by linarith only [ha] : 3*(1+|a|) ≤ (2:ℝ)^3).trans
    (pow_le_pow_left₀ zero_le_two hP 3)
  have hFactor : acousticFeedbackDerivativeFactor a P m ≤ P^3*P^(4*(m+1))*Real.exp (11*((m:ℝ)+1)^3) := calc
    _ ≤ (2:ℝ)^m*acousticFeedbackDerivativeFactor a P m :=
      le_mul_of_one_le_left hFactor₀ (one_le_pow₀ (by norm_num))
    _ ≤ _ := (acousticFeedbackDerivativeFactor_le hP m).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSeven (by positivity)) (Real.exp_pos _).le)
  have hThree : (3:ℝ)^(m+1) ≤ P^(2*(m+1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
  have hExponent : k+3+4*(m+1)+2*(m+1) ≤ (k+9)*(m+1) := by
    have h₁ : k+3 ≤ (k+3)*(m+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+3) (Nat.succ_le_succ (Nat.zero_le m))
    calc
      _ ≤ (k+3)*(m+1)+4*(m+1)+2*(m+1) := Nat.add_le_add_right (Nat.add_le_add_right h₁ _) _
      _ = _ := by ring
  let X := Real.exp (11*((m:ℝ)+1)^3)
  rw [hCut,one_pow,one_mul]
  calc
    _ ≤ (P^k*(P^3*P^(4*(m+1))*X))*(P^(2*(m+1))*B) := mul_le_mul
      (mul_le_mul hCP hFactor hFactor₀ (pow_nonneg hP₀ _))
      (hNB.trans (mul_le_mul_of_nonneg_right hThree hB)) hN (by positivity)
    _ = P^(k+3+4*(m+1)+2*(m+1))*X*B := by simp only [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hP₁ hExponent) (Real.exp_pos _).le) hB

set_option maxHeartbeats 14000000 in
theorem exists_physicalAcousticFeedback_spatialCoefficientNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a R P N : ℝ}, 0 < R → 2 ≤ P → 0 < N →
    ∀ (t : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (m : ℕ), 0 < m →
    let V (x : Space) := v (t,x)
    let c₀ (x : Space) := c (t,x)
    let G (x : Space) := γ (t,x)
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ c₀ → ContDiff ℝ ∞ G →
    (∀ x, c₀ x ∈ Icc P⁻¹ P) →
    (∀ j ≤ m+1, MemLp (iteratedFDeriv ℝ j V) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j V) 2 volume ≤ N) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 volume ≤ N) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j G) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j G) 2 volume ≤ N) →
    ∀ (Q : Space → AcousticFibre →L[ℝ] AcousticFibre)
      (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre),
      ((Q = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
        (Q = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
        (Q = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis)
      (fun x => hilbertOperatorEntries B (Q x-M (conjugatingLogGradient a R x)))
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤
      C*((max 1 (R⁻¹))^(m+1)*acousticFeedbackDerivativeFactor a P m)*N := by
  obtain ⟨C,hC,hCoefficients⟩ := exists_acousticFeedback_tame_of_physicalCoefficients B
  refine ⟨C,hC,?_⟩
  intro a R P N hR hP hN t c γ v m hm V c₀ G hV hc hG hRange hV₂ hc₂ hG₂ Q M hCase I hI D
  have h := hCoefficients (a := a) hR hP hN t c γ v m hm hV hc hG hRange
    hV₂ (fun j hj => (hc₂ j hj).1) (fun j hj => (hc₂ j hj).2) hG₂ I hI
  let W := (max 1 (R⁻¹))^(m+1)
  let K := C*(1+(2:ℝ)^I.length*(|a| * W*(2:ℝ)^((m+1)^2)))*
    ((2+P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*N)
  have hW : 1 ≤ W := one_le_pow₀ (le_max_left 1 (R⁻¹))
  have hBd : MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ K := by
    rcases hCase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hFactor : 1+(2:ℝ)^I.length*(|a| * W*(2:ℝ)^((m+1)^2)) ≤
      W*(1+(2:ℝ)^m*(|a| * (2:ℝ)^((m+1)^2))) := by
    calc
      _ ≤ W+(2:ℝ)^m*(|a| * W*(2:ℝ)^((m+1)^2)) := add_le_add hW
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) (by positivity))
      _ = _ := by ring
  refine ⟨hBd.1,hBd.2.trans ?_⟩
  calc
    K ≤ C*(W*(1+(2:ℝ)^m*(|a| * (2:ℝ)^((m+1)^2))))*
        ((2+P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor hC.le) (by positivity)
    _ = _ := by dsimp only [W,acousticFeedbackDerivativeFactor]; ring

set_option maxHeartbeats 18000000 in
theorem exists_tame_physicalAcousticFeedback_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a R P : ℝ}, 0 < R → 2 ≤ P →
    ∀ (t : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
      (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m → ∀ (N : ℕ → ℝ), (∀ k, 0 < N k) →
    let V (x : Space) := v (t,x)
    let c₀ (x : Space) := c (t,x)
    let G (x : Space) := γ (t,x)
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ c₀ → ContDiff ℝ ∞ G →
    (∀ x, c₀ x ∈ Icc P⁻¹ P) →
    (∀ j ≤ m+1, MemLp (iteratedFDeriv ℝ j V) 2 (volume : Measure Space)) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 (volume : Measure Space)) →
    (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j G) 2 (volume : Measure Space)) →
    (∀ k ∈ ({b,m}:Set ℕ), ∀ j ≤ k+1, lpNorm (iteratedFDeriv ℝ j V) 2 volume ≤ N k) →
    (∀ k ∈ ({b,m}:Set ℕ), ∀ j ≤ k, lpNorm (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 volume ≤ N k) →
    (∀ k ∈ ({b,m}:Set ℕ), ∀ j ≤ k, lpNorm (iteratedFDeriv ℝ j G) 2 volume ≤ N k) →
    let Qp (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    let Qs (x : Space) := weightedKineticScalarFeedback a R c γ v (t,x)
    let Qv (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    ∀ (Q : Space → AcousticFibre →L[ℝ] AcousticFibre)
      (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre),
      ((Q = Qp ∧ M = staticPressureFeedbackMap) ∨
        (Q = Qs ∧ M = staticScalarFeedbackMap) ∨ (Q = Qv ∧ M = staticScalarFeedbackMap)) →
    ∀ (hQ : ContDiff ℝ ∞ Q) (s : List Space → ℝ) (hs : ∀ l x, ‖orderedDerivative l Q x‖ ≤ s l)
      (U : List Space → EnergySpace), HasSpatialWeakDerivativesTo (m-1) U →
    ∀ {U₀ U₁ : ℝ}, 0 < U₀ → 0 ≤ U₁ →
      (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) → (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
    let D (j : ℕ) := (max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j
    ‖spatialWeakCommutator (spatialOrderedMultiplier hQ s hs) U (I.map axis)‖ ≤
      C*(2:ℝ)^m*(D m*N m*U₀+
        (D b*N b+|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))*U₁) := by
  obtain ⟨C₀,hC₀,hCoefficients⟩ := exists_physicalAcousticFeedback_spatialCoefficientNorm B
  obtain ⟨C₁,hC₁,hCommutator⟩ := exists_tame_weightedFeedbackComm_bound B
  let L := C₁*‖hilbertMatrixAction B‖*C₀
  let C := 1+L+‖staticPressureFeedbackMap‖+‖staticScalarFeedbackMap‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a R P hR hP t c γ v I b m hb hbm N hN V c₀ G hV hc hG hr hV₂ hc₂ hG₂ hVn hcn hGn
    Qp Qs Qv Q M hChoice hQ s hs U hU U₀ U₁ hU₀ hU₁ hUlow hUhi D
  let A (x : Space) := hilbertOperatorEntries B (Q x-M (conjugatingLogGradient a R x))
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hDj (j : ℕ) : 0 < D j := by dsimp only [D,acousticFeedbackDerivativeFactor]; positivity
  have hMd : ‖M‖ ≤ C := by
    rcases hChoice with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    all_goals dsimp only [C]; linarith only [hL,norm_nonneg staticPressureFeedbackMap,norm_nonneg staticScalarFeedbackMap]
  have hL' : L ≤ C := by
    dsimp only [C]
    linarith only [norm_nonneg staticPressureFeedbackMap,norm_nonneg staticScalarFeedbackMap]
  have hA (j : ℕ) (hj : j ∈ ({b,m}:Set ℕ)) (hj₀ : 0 < j) (J : List (Fin 3)) (hJ : J.length ≤ j) :
      MemLp (orderedDerivative (J.map axis) A) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (J.map axis) A) 2 volume ≤ C₀*D j*N j := by
    have hjm : j ≤ m := by
      rcases (show j = b ∨ j = m by simpa only [mem_insert_iff,mem_singleton_iff] using hj) with rfl | rfl
      · exact hbm.le
      · exact le_rfl
    exact hCoefficients (a := a) hR hP (hN j) t c γ v j hj₀ hV hc hG hr
      (fun k hk => ⟨hV₂ k (hk.trans (Nat.succ_le_succ hjm)),hVn j hj k hk⟩)
      (fun k hk => ⟨hc₂ k (hk.trans hjm),hcn j hj k hk⟩)
      (fun k hk => ⟨hG₂ k (hk.trans hjm),hGn j hj k hk⟩) Q M hChoice J hJ
  have hbPos : 0 < b := by omega
  have hmPos : 0 < m := hbPos.trans hbm
  have hbSet : b ∈ ({b,m}:Set ℕ) := by simp
  have hmSet : m ∈ ({b,m}:Set ℕ) := by simp
  have hSmooth : ContDiff ℝ ∞ A := (hilbertOperatorEntries B).contDiff.comp
    (hQ.sub (M.contDiff.comp (conjugatingLogGradient_contDiff a hR)))
  have hMem := orderedDerivative_memLp_of_spatial_coordinates hSmooth
    (fun J hJ => (hA m hmSet hmPos J hJ).1)
  have hComm := hCommutator I b hb hbm hR M hQ s hs U hU hMem
    (mul_pos (mul_pos hC₀ (hDj b)) (hN b)) hU₀
    (fun J hJ => (hA b hbSet hbPos J hJ).2) hUlow
    (fun J hJ => (hA m hmSet hmPos J hJ).2) hUhi
  let H := D m*N m*U₀
  let J := D b*N b*U₁
  let W := |a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)*U₁
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (hDj m).le (hN m).le) hU₀.le
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (hDj b).le (hN b).le) hU₁
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hMax : max ((C₀*D m*N m)*U₀) ((C₀*D b*N b)*U₁) ≤ C₀*(H+J) := by
    apply max_le
    · calc
        _ = C₀*H := by dsimp only [H]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hJ) hC₀.le
    · calc
        _ = C₀*J := by dsimp only [J]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hH) hC₀.le
  calc
    _ ≤ _ := hComm
    _ ≤ (2:ℝ)^m*(L*(H+J))+(2:ℝ)^m*(C*W) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left hMax
          (mul_nonneg hC₁.le (norm_nonneg (hilbertMatrixAction B)))).trans_eq
          (mul_assoc _ _ _).symm
      · calc
          _ = (2:ℝ)^m*(‖M‖*W) := by dsimp only [W]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMd hW) (by positivity)
    _ ≤ (2:ℝ)^m*(C*(H+J))+(2:ℝ)^m*(C*W) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL' (add_nonneg hH hJ))
        (by positivity)) le_rfl
    _ = _ := by dsimp only [H,J,W]; ring

end ChaplyginBlowup.Acoustic
