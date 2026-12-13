import ChaplyginBlowup.PiolaVelocityTraceBudget
import ChaplyginBlowup.PiolaTraceRhsSobolev

/-! The trace obtained from the fixed projected equation satisfies
the Sobolev estimate for the same velocity. The high kinetic
coefficient only multiplies the velocity bound at the fixed order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 16500000 in
theorem exists_piolaVelocity_SobolevTrace_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b ≤ m → m ≤ n →
    ∀ (K : Icc (0:ℝ) T → List Space → SpatialL2 →L[ℝ] SpatialL2)
      (Y Q : List Space → Trace T SpatialL2) (p d₁ : List Space → spaceFirstL2 T)
      (N M : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (a : Icc (0:ℝ) T → List Space → Space → SpatialMatrixEntries)
      (A : Icc (0:ℝ) T → List Space → HilbertSpatialL2 SpatialMatrixEntries),
    (∀ t l, ContDiff ℝ ∞ (a t l)) →
    (∀ t l i x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) →
    (∀ t l, l.length ≤ m → (A t l : Space → SpatialMatrixEntries) =ᵐ[volume] a t l) →
    (∀ t l, l.length < m → ∀ e, IsSpatialWeakDerivative e (A t l) (A t (e::l))) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => Y l t)) →
    (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT.le t
      ∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → ∀ u : SpatialL2,
        (K s (l.map axis) u : Space → Space) =ᵐ[volume]
          fun x => spatialMatrixAction (a s (l.map axis) x) (u x)) →
    let rhs (l : List Space) :=
      2*(‖Q l‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖))+
        (T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖)
    (∀ l : List Space, l.length ≤ n → ∃ R : Trace T SpatialL2,
      (∀ t, R t = spatialWeakCommutator (K t) (fun j => Y j t) l) ∧
      κ*‖Y l‖ ≤ 2*(‖Q l‖+‖R‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖))+
        (T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖)) →
    ∀ {B A₀ A₁ E₀ E₁ : ℝ}, 0 ≤ B → 0 < A₀ → 0 ≤ A₁ → 0 ≤ E₀ → 0 ≤ E₁ →
    (∀ t (I : List (Fin 3)), I ≠ [] → I.length ≤ b → ‖K t (I.map axis)‖ ≤ B) →
    (∀ t j, j ≤ b → spatialWordMaximum (A t) j ≤ A₀) →
    (∀ t j, j ≤ m → spatialWordMaximum (A t) j ≤ A₁) →
    (∀ I : List (Fin 3), I.length ≤ b → rhs (I.map axis) ≤ E₀) →
    (∀ I : List (Fin 3), b < I.length → I.length ≤ m → rhs (I.map axis) ≤ E₁) →
    let L := (max 2 (1+2*(6:ℝ)^b*B/κ))^(1+2*b)*((3:ℝ)^b*E₀/κ)
    let D := C*(6:ℝ)^m
    let R := max 2 (1+D*A₀/κ)
    spatialWordNormSum Y b ≤ L ∧
    ‖spatialSobolevTraceSize Y m‖ ≤ (2:ℝ)^m*(R^(1+2*(m-b))*(L+((3:ℝ)^m*E₁+D*A₁*L)/κ)) := by
  obtain ⟨C,hC,hOrder⟩ := exists_piolaVelocity_traceOrder_step
  refine ⟨2*C,by positivity,?_⟩
  intro T κ hT hκ b m n hb hbm hmn K Y Q p d₁ N M a A ha hd hRep hA hY hK rhs hEq
    B A₀ A₁ E₀ E₁ hB hA₀ hA₁ hE₀ hE₁ hK₀ hLow hHigh hRhs₀ hRhs₁ L D R
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hBase : spatialWordNormSum Y b ≤ L := by
    apply piolaVelocity_traceBase_wordNormSum_bound hκ hB hE₀ b K Y hK₀
    intro I hI l
    obtain ⟨r,hr,h⟩ := hEq l (by
      simpa only [l,List.length_map] using hI.trans (hbm.trans hmn))
    refine ⟨r,hr,h.trans ?_⟩
    calc
      _ = rhs l+2*‖r‖ := by dsimp only [rhs]; ring
      _ ≤ _ := add_le_add (hRhs₀ I hI) le_rfl
  have hNext (k : ℕ) (hbk : b < k) (hkm : k ≤ m) :
      let d := (2*C)*(6:ℝ)^k
      κ*spatialWordNormSum Y k ≤ (κ+d*A₀)*spatialWordNormSum Y (k-1)+(3:ℝ)^k*E₁+d*A₁*L := by
    intro d
    have hD : (3:ℝ)^k*2*(2:ℝ)^k*C = d := by
      dsimp only [d]
      rw [show (6:ℝ)^k = 3^k*2^k by rw [← mul_pow]; norm_num]
      ring
    have hCap : 0 ≤ d*A₁ := by dsimp only [d]; positivity
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε/(1+d*A₁)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have h := hOrder hT hκ hb hbk (hkm.trans hmn) K Y Q p d₁ N M a A ha hd
      (fun t l hl => hRep t l (hl.trans hkm))
      (fun t l hl e => hA t l (hl.trans_le hkm) e) hY
      (hK.mono fun t ht l hne hl u => ht l hne (hl.trans hkm) u) hEq
      hA₀ hA₁ (add_pos_of_nonneg_of_pos hL hδ) hE₁ hLow
      (fun t j hj => hHigh t j (hj.trans hkm))
      (hBase.trans (le_add_of_nonneg_right hδ.le))
      (fun i => hRhs₁ (List.ofFn i) (by simpa only [List.length_ofFn] using hbk)
        (by simpa only [List.length_ofFn] using hkm))
    dsimp only at h
    rw [hD] at h
    have hSmall : d*A₁*δ ≤ ε := calc
      _ ≤ (1+d*A₁)*δ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := by dsimp only [δ]; field_simp [show 1+d*A₁ ≠ 0 by linarith]
    calc
      _ ≤ (κ+d*A₀)*spatialWordNormSum Y (k-1)+(3:ℝ)^k*E₁+d*A₁*(L+δ) := h
      _ = (κ+d*A₀)*spatialWordNormSum Y (k-1)+(3:ℝ)^k*E₁+d*A₁*L+d*A₁*δ := by ring
      _ ≤ _ := add_le_add le_rfl hSmall
  let U := R^(1+2*(m-b))*(L+((3:ℝ)^m*E₁+D*A₁*L)/κ)
  have hU : spatialWordNormSum Y m ≤ U :=
    piolaVelocity_traceHigh_wordNormSum_bound hκ (by positivity : 0 ≤ 2*C) hA₀.le hA₁ hL hE₁
      hbm Y hBase hNext
  exact ⟨hBase,spatialSobolevTraceSize_le_of_wordBounds m Y
    ((spatialWordNormSum_nonneg Y m).trans hU) (fun _ hk i =>
      (norm_coordinateWord_le_spatialWordNormSum Y hk i).trans hU)⟩

end ChaplyginBlowup.Acoustic
