import ChaplyginBlowup.FiniteSpatialMultiplierTameNorm
import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! A continuous trace representing a physical product has the same
weak derivatives as the slice-wise Leibniz construction. This gives
the multiplier estimate for the unweighted acoustic variables. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12500000 in
/-- The high coefficient norm multiplies only the fixed low field norm;
all coefficient multiplier identities are required only through `m`. -/
theorem exists_tame_finite_continuousSobolev_multiplierWord_bound
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (A : Icc (0:ℝ) T → Space → E →L[ℝ] E) (Afar : E →L[ℝ] E),
    (∀ t, ContDiff ℝ ∞ (A t)) → HasContinuousBoundedSpatialDerivativesTo m A →
    ∀ (U W : List Space → Trace T (HilbertSpatialL2 E)),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), W [] t x = A t x (U [] t x)) →
    let a (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries basis (A t x-Afar))
    (∀ t l, l.length ≤ m → MemLp (a t l) 2 (volume : Measure Space)) →
    ∀ {A₀ A₁ U₀ U₁ S : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ → 0 ≤ S →
    (∀ I : List (Fin 3), I.length ≤ b → ∀ t x,
      ‖orderedDerivative (I.map axis) (A t) x‖ ≤ S) →
    (∀ t (I : List (Fin 3)), I.length ≤ b → lpNorm (a t (I.map axis)) 2 volume ≤ A₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ m → lpNorm (a t (I.map axis)) 2 volume ≤ A₁) →
    (∀ t k, k ≤ b → spatialWordMaximum (fun l => U l t) k ≤ U₀) →
    (∀ t k, k ≤ m → spatialWordMaximum (fun l => U l t) k ≤ U₁) →
    (∀ I : List (Fin 3), I.length ≤ b → ‖W (I.map axis)‖ ≤ (1+(2:ℝ)^b)*S*U₀) ∧
    ∀ I : List (Fin 3), I.length ≤ m →
      ‖W (I.map axis)‖ ≤ (1+(2:ℝ)^b)*S*U₀+S*U₁+(2:ℝ)^m*C*(A₁*U₀+A₀*U₁) := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_finiteSpatialMultiplier_commutator_norm basis
  let C' := C*(1+‖hilbertMatrixAction basis‖)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C',hC',?_⟩
  intro T b m hb hbm A Afar hA hJets U W hU hW hBase a hMem
    A₀ A₁ U₀ U₁ S hA₀ hA₁ hU₀ hU₁ hS hSup hLoA hHiA hLoU hHiU
  obtain ⟨Mt,hMp,hMd⟩ := exists_finite_spatialMultiplierTrace A hA hJets
  let M (t : Icc (0:ℝ) T) (l : List Space) := Mt l t
  have hMC (t : Icc (0:ℝ) T) (I : List (Fin 3)) (hI : I.length ≤ b) :
      ‖M t (I.map axis)‖ ≤ S := by
    let Q := orderedDerivative (I.map axis) (A t)
    have hQ : MemLp Q ∞ (volume : Measure Space) := memLp_top_of_bound
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (I.map axis)
        (hA t).contDiffOn)).continuous.aestronglyMeasurable S (Eventually.of_forall (hSup I hI t))
    exact spatialMultiplier_norm_le_of_ae_action hQ (M t (I.map axis))
      (hMp (I.map axis) (by simpa only [List.length_map] using hI.trans hbm) t) hS
      (Eventually.of_forall (hSup I hI t))
  have hMain (t : Icc (0:ℝ) T) (l : List Space) (hl : l.length ≤ m) :
      W l t = M t [] (U l t)+spatialWeakCommutator (M t) (fun j => U j t) l := by
    let F := spatialWeakOrderedProduct (M t) (fun j => U j t)
    have hF : HasSpatialWeakDerivativesTo m F := by
      intro l e hl
      apply orderedJetProduct_weakDerivative (M t) (fun j => U j t) l e e
      intro p hp
      have hLen := derivativePartitions_length hp
      rw [add_comm]
      exact hMd p.1 e (by omega) t (hU t p.2 e (by omega))
    have hF₀ : W [] t = F [] := by
      rw [show F [] = M t [] (U [] t) from spatialWeakOrderedProduct_nil _ _]
      apply Lp.ext
      filter_upwards [hBase t,hMp [] (Nat.zero_le m) t (U [] t)] with x hx hy
      exact hx.trans hy.symm
    exact ((hW t).eq_of_base hF hF₀ l hl hl).trans (spatialWeakOrderedProduct_eq _ _ l)
  have hLeading (I : List (Fin 3)) (t : Icc (0:ℝ) T) {D : ℝ}
      (h : spatialWordMaximum (fun l => U l t) I.length ≤ D) :
      ‖M t [] (U (I.map axis) t)‖ ≤ S*D := by
    have hs₀ : ‖M t []‖ ≤ S := hMC t [] (Nat.zero_le _)
    have hU₁ : ‖U (I.map axis) t‖ ≤ D := by
      have hI := (norm_weakWord_le_maximum (fun l => U l t) I.get).trans h
      simpa only [List.ofFn_get] using hI
    exact ((M t []).le_opNorm _).trans (mul_le_mul hs₀ hU₁ (norm_nonneg _) hS)
  let Low := (1+(2:ℝ)^b)*S*U₀
  have hLow (I : List (Fin 3)) (hI : I.length ≤ b) : ‖W (I.map axis)‖ ≤ Low := by
    apply (ContinuousMap.norm_le _ (by dsimp only [Low]; positivity)).mpr
    intro t
    rw [hMain t _ (by simpa only [List.length_map] using hI.trans hbm)]
    have hR := norm_spatialWeakCommutator_le_of_operatorBound (M t) (fun l => U l t) I hS hU₀
      (fun l _ hl => hMC t l (hl.trans hI))
      (fun k hk => hLoU t k (hk.le.trans hI))
    calc
      _ ≤ S*U₀+(2:ℝ)^I.length*S*U₀ :=
        (norm_add_le _ _).trans (add_le_add (hLeading I t (hLoU t _ hI)) hR)
      _ ≤ S*U₀+(2:ℝ)^b*S*U₀ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hI) hS) hU₀)
      _ = Low := by dsimp only [Low]; ring
  refine ⟨hLow,?_⟩
  intro I hI
  let R := (2:ℝ)^m*C'*(A₁*U₀+A₀*U₁)
  have hLow₀ : 0 ≤ Low := by dsimp only [Low]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  change ‖W (I.map axis)‖ ≤ Low+S*U₁+R
  rcases le_or_gt I.length b with hsmall | hlarge
  · exact (hLow I hsmall).trans (by linarith only [mul_nonneg hS hU₁,hR])
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ Low+S*U₁+R)).mpr
  intro t
  rw [hMain t _ (by simpa only [List.length_map] using hI)]
  let s₀ (l : List Space) := if l = [] then ‖Afar‖ else 0
  have hs₀ (l : List Space) (x : Space) :
      ‖orderedDerivative l (fun _ : Space => Afar) x‖ ≤ s₀ l := by
    cases l with
    | nil => simp [s₀,orderedDerivative]
    | cons d l => rw [orderedDerivative_const_nonempty Afar (d::l) (by simp)]; simp [s₀]
  have hCoeff : C*‖hilbertMatrixAction basis‖ ≤ C' :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le
  have hExact : ‖spatialWeakCommutator (M t) (fun l => U l t) (I.map axis)‖ ≤ R := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let K := (2:ℝ)^m*C'*A₁
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    let δ := ε/(1+K)
    have hδ : 0 < δ := div_pos hε (by linarith)
    let M₀ := spatialOrderedMultiplier (contDiff_const (c := Afar)) s₀ hs₀
    have h := hTame I b hb hlarge (hA t) (contDiff_const (c := Afar)) (M t) M₀
      (fun l hl u => hMp l (hl.trans hI) t u)
      (fun l _ u => spatialCoefficientL2_ae _ u)
      (fun l => U l t) (fun l e hl => hU t l e (hl.trans_le ((Nat.sub_le I.length 1).trans hI)))
      (fun l hl => hMem t l (hl.trans hI)) hA₀ (add_pos_of_nonneg_of_pos hU₀ hδ) (hLoA t)
      (fun j hj => (hLoU t j hj).trans (le_add_of_nonneg_right hδ.le))
      (fun l hl => hHiA t l (hl.trans hI))
      (fun j hj => hHiU t j ((hj.trans (Nat.sub_le _ _)).trans hI))
      (D := 0) le_rfl (fun l h _ =>
        (spatialOrderedMultiplier_norm_le (contDiff_const (c := Afar)) s₀ hs₀ _).trans_eq
          (by simp [s₀,List.map_eq_nil_iff,h]))
    have h' : ‖spatialWeakCommutator (M t) (fun l => U l t) (I.map axis)‖ ≤
        (2:ℝ)^I.length*(C*‖hilbertMatrixAction basis‖*max (A₁*(U₀+δ)) (A₀*U₁)) := by
      simpa only [mul_zero,zero_mul,add_zero] using h
    have hMax : max (A₁*(U₀+δ)) (A₀*U₁) ≤ A₁*(U₀+δ)+A₀*U₁ :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have hSmall : K*δ ≤ ε := calc
      _ ≤ (1+K)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := by dsimp only [δ]; field_simp [show 1+K ≠ 0 by linarith]
    calc
      _ ≤ _ := h'
      _ ≤ (2:ℝ)^m*(C'*(A₁*(U₀+δ)+A₀*U₁)) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hI)
          (mul_le_mul hCoeff hMax (by positivity) hC'.le) (by positivity) (by positivity)
      _ = R+K*δ := by dsimp only [R,K]; ring
      _ ≤ _ := add_le_add le_rfl hSmall
  exact (norm_add_le _ _).trans ((add_le_add (hLeading I t (hHiU t _ hI)) hExact).trans
    (add_le_add (le_add_of_nonneg_left hLow₀) le_rfl))

end ChaplyginBlowup.Acoustic
