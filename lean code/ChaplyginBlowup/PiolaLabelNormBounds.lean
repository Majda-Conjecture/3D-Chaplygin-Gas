import ChaplyginBlowup.PiolaCoefficientSpatialAlgebra
import ChaplyginBlowup.SmoothBilinearSobolev

/-! The matrices in the fixed-label inverse use at most one high
Sobolev norm. Their constant parts act by fixed linear maps. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem spatialMatrixEntryAdjoint_one :
    spatialMatrixEntryAdjoint (spatialOperatorEntries (1 : Space →L[ℝ] Space)) =
      spatialOperatorEntries (1 : Space →L[ℝ] Space) := by
  rw [spatialMatrixEntryAdjoint_of_operator,ContinuousLinearMap.adjoint_one]

def CoordinateL2Bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (m : ℕ) (A : ℝ) : Prop :=
  ∀ I : List (Fin 3), I.length ≤ m →
    MemLp (orderedDerivative (I.map axis) f) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ A

theorem CoordinateL2Bound.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {m : ℕ} {A B : ℝ} (hA : CoordinateL2Bound f m A) (hB : CoordinateL2Bound g m B) :
    CoordinateL2Bound (f+g) m (A+B) := by
  intro I hI
  rw [show orderedDerivative (I.map axis) (f+g) =
      orderedDerivative (I.map axis) f+orderedDerivative (I.map axis) g from
    funext fun x => orderedDerivative_add isOpen_univ _ hf.contDiffOn hg.contDiffOn (mem_univ x)]
  exact ⟨(hA I hI).1.add (hB I hI).1,
    (lpNorm_add_le (hA I hI).1 (by norm_num)).trans (add_le_add (hA I hI).2 (hB I hI).2)⟩

theorem CoordinateL2Bound.map {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {m : ℕ} {A : ℝ} (hA : CoordinateL2Bound f m A) :
    CoordinateL2Bound (P ∘ f) m (‖P‖*A) := by
  intro I hI
  obtain ⟨hm,hn⟩ := orderedDerivative_linearLp P hf (I.map axis) (hA I hI).1
  exact ⟨hm,hn.trans (mul_le_mul_of_nonneg_left (hA I hI).2 (norm_nonneg _))⟩

set_option maxHeartbeats 9000000 in
private theorem exists_perturbedMatrixProduct_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (f g : Space → SpatialMatrixEntries) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (f₀ g₀ : SpatialMatrixEntries) {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {F₀ G₀ F₁ G₁ : ℝ}, 0 < F₀ → 0 < G₀ →
      CoordinateL2Bound f b F₀ → CoordinateL2Bound g b G₀ →
      CoordinateL2Bound f m F₁ → CoordinateL2Bound g m G₁ →
    let P := spatialMatrixEntryProduct
    CoordinateL2Bound (fun x => P (f x+f₀) (g x+g₀)-P f₀ g₀) m
      ((2:ℝ)^m*(C*max (F₁*G₀) (F₀*G₁))+‖P.flip g₀‖*F₁+‖P f₀‖*G₁) := by
  obtain ⟨C,hC,hProduct⟩ := exists_tame_smoothBilinear_wordLp_bound
    (K := SpatialMatrixEntries) (L := SpatialMatrixEntries) (E := SpatialMatrixEntries)
  let P := spatialMatrixEntryProduct
  refine ⟨C*(1+‖P‖),by positivity,?_⟩
  intro f g hf hg f₀ g₀ b m hb hm F₀ G₀ F₁ G₁ hF₀ hG₀ hF hG hF' hG' P'
  let V (x : Space) := P (f x) (g x)
  let R := P.flip g₀
  let S := P f₀
  let M := max (F₁*G₀) (F₀*G₁)
  have hM : 0 ≤ M := (mul_nonneg (lpNorm_nonneg.trans (hF' [] (by simp)).2) hG₀.le).trans
    (le_max_left _ _)
  have hBound : CoordinateL2Bound V m ((2:ℝ)^m*(C*(1+‖P‖)*M)) := by
    intro I hI
    obtain ⟨hLp,hNorm⟩ := hProduct f g hf hg P hb hm hF₀ hG₀
      (fun J hJ => ⟨(hF' J hJ).1,(hG' J hJ).1,(hF' J hJ).2,(hG' J hJ).2⟩)
      (fun J hJ => ⟨(hF J hJ).2,(hG J hJ).2⟩) I hI
    refine ⟨hLp,hNorm.trans ?_⟩
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hI)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith : ‖P‖ ≤ 1+‖P‖) hC.le) hM) (by positivity) (by positivity)
  have hV : ContDiff ℝ ∞ V := (P.contDiff.comp hf).clm_apply hg
  have hR : ContDiff ℝ ∞ (R ∘ f) := R.contDiff.comp hf
  have h := (hBound.add hV hR (hF'.map R hf)).add (hV.add hR) (S.contDiff.comp hg) (hG'.map S hg)
  have he : (fun x => P (f x+f₀) (g x+g₀)-P f₀ g₀) = V+(R ∘ f)+(S ∘ g) := by
    funext x
    change P (f x+f₀) (g x+g₀)-P f₀ g₀ = P (f x) (g x)+P (f x) g₀+P f₀ (g x)
    simp only [map_add,add_apply]
    abel
  change CoordinateL2Bound (fun x => P (f x+f₀) (g x+g₀)-P f₀ g₀) m _
  rw [he]
  exact h

set_option maxHeartbeats 12000000 in
theorem exists_piolaGram_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : Space → Space →L[ℝ] Space) (w : Space → ℝ)
      (hw : ∀ x, 0 ≤ w x),
    let N (x : Space) := (Real.sqrt (w x))⁻¹ • F x
    let A (x : Space) := spatialOperatorEntries (N x-1)
    ContDiff ℝ ∞ A →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {B₀ B₁ : ℝ}, 0 < B₀ →
    (∀ I : List (Fin 3), I.length ≤ b →
      MemLp (orderedDerivative (I.map axis) A) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) A) 2 volume ≤ B₀) →
    (∀ I : List (Fin 3), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) A) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) A) 2 volume ≤ B₁) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let V := orderedDerivative (I.map axis) (fun x => spatialOperatorEntries (piolaKinetic (w x) (F x)-1))
    MemLp V 2 (volume : Measure Space) ∧
      lpNorm V 2 volume ≤ C*((2:ℝ)^m*B₀+1)*B₁ := by
  obtain ⟨D,hD,hProduct⟩ := exists_perturbedMatrixProduct_wordLp_bound
  let I₀ := spatialOperatorEntries (1 : Space →L[ℝ] Space)
  let P := spatialMatrixEntryProduct
  let J := spatialMatrixEntryAdjoint
  let B := ‖J‖+1
  let C := D*B+‖P.flip I₀‖*B+‖P I₀‖+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro F w hw N A hA b m hb hm B₀ B₁ hB₀ hLo hHi I hI V
  have hB₁ : 0 ≤ B₁ := lpNorm_nonneg.trans (hHi [] (by simp)).2
  let M := J ∘ A
  have hM : ContDiff ℝ ∞ M := J.contDiff.comp hA
  have hPad {k : ℕ} {G : ℝ} (hG : 0 ≤ G) (h : CoordinateL2Bound A k G) :
      CoordinateL2Bound M k (B*G) := by
    intro l hl
    obtain ⟨hMem,hNorm⟩ := h.map J hA l hl
    exact ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hG)⟩
  have hh := hProduct M A hM hA I₀ I₀ hb hm (mul_pos hB hB₀) hB₀
    (hPad hB₀.le hLo) hLo (hPad hB₁ hHi) hHi I hI
  have he : (fun x => spatialOperatorEntries (piolaKinetic (w x) (F x)-1)) =
      fun x => P (M x+I₀) (A x+I₀)-P I₀ I₀ := by
    funext x
    have hN : A x+I₀ = spatialOperatorEntries (N x) := by
      change spatialOperatorEntries (N x-1)+spatialOperatorEntries 1 = _
      rw [← map_add,sub_add_cancel]
    have hM' : M x+I₀ = spatialOperatorEntries (N x).adjoint := by
      change spatialMatrixEntryAdjoint (A x)+I₀ = _
      have hId : spatialMatrixEntryAdjoint I₀ = I₀ := spatialMatrixEntryAdjoint_one
      rw [← hId,← map_add,hN,spatialMatrixEntryAdjoint_of_operator]
    rw [hN,hM',show P I₀ I₀ = I₀ by simp [P,I₀],
      show P (spatialOperatorEntries (N x).adjoint) (spatialOperatorEntries (N x)) =
        spatialOperatorEntries ((N x).adjoint*N x) from spatialMatrixEntryProduct_of_operators _ _,
      piolaKinetic_eq_massScaledGram (hw x),map_sub]
  have hMax : max (B*B₁*B₀) (B*B₀*B₁) = B*(B₀*B₁) := by
    rw [show B*B₁*B₀ = B*(B₀*B₁) by ring,show B*B₀*B₁ = B*(B₀*B₁) by ring,max_self]
  dsimp only [V]
  rw [he]
  refine ⟨hh.1,hh.2.trans ?_⟩
  change (2:ℝ)^m*(D*max (B*B₁*B₀) (B*B₀*B₁))+‖P.flip I₀‖*(B*B₁)+‖P I₀‖*B₁ ≤ _
  rw [hMax]
  have hD' : D*B ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg (norm_nonneg (P.flip I₀)) hB.le,norm_nonneg (P I₀)]
  have hP' : ‖P.flip I₀‖*B+‖P I₀‖ ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg hD.le hB.le]
  calc
    _ = ((D*B)*((2:ℝ)^m*B₀)+(‖P.flip I₀‖*B+‖P I₀‖))*B₁ := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ (2:ℝ)^m*B₀)) hP') hB₁
      simpa only [mul_add,mul_one] using h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 16000000 in
theorem exists_piolaDrift_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F V : Space → Space →L[ℝ] Space) (w k : Space → ℝ)
      (hw : ∀ x, 0 ≤ w x),
    let N (x : Space) := (Real.sqrt (w x))⁻¹ • F x
    let A (x : Space) := spatialOperatorEntries (N x-1)
    let L (x : Space) := spatialOperatorEntries (V x-(V x).adjoint+k x • 1)
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ L →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {B₀ B₁ : ℝ}, 0 < B₀ →
    (∀ I : List (Fin 3), I.length ≤ b →
      let a := orderedDerivative (I.map axis) A
      let d := orderedDerivative (I.map axis) L
      MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
        lpNorm a 2 volume ≤ B₀ ∧ lpNorm d 2 volume ≤ B₀) →
    (∀ I : List (Fin 3), I.length ≤ m →
      let a := orderedDerivative (I.map axis) A
      let d := orderedDerivative (I.map axis) L
      MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
        lpNorm a 2 volume ≤ B₁ ∧ lpNorm d 2 volume ≤ B₁) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis)
      (fun x => spatialOperatorEntries (piolaVelocityCoefficient (w x) (F x) (V x) (k x)))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ C*((2:ℝ)^m*B₀+1)^2*B₁ := by
  obtain ⟨D,hD,hProduct⟩ := exists_perturbedMatrixProduct_wordLp_bound
  let I₀ := spatialOperatorEntries (1 : Space →L[ℝ] Space)
  let P := spatialMatrixEntryProduct
  let J := spatialMatrixEntryAdjoint
  let B := ‖J‖+1
  let C₁ := D*B+‖P I₀‖+1
  let C₂ := D+‖P.flip I₀‖+1
  let C := ‖J‖*C₁*C₂+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro F V w k hw N A L hA hL b m hb hm B₀ B₁ hB₀ hLo hHi I hI E
  have hB₁ : 0 ≤ B₁ := lpNorm_nonneg.trans (hHi [] (by simp)).2.2.1
  let M := J ∘ A
  let Z (x : Space) := P (M x+I₀) (L x)
  let h (j : ℕ) := (2:ℝ)^j*B₀+1
  have hM : ContDiff ℝ ∞ M := J.contDiff.comp hA
  have hZ : ContDiff ℝ ∞ Z := (P.contDiff.comp (hM.add contDiff_const)).clm_apply hL
  have hA₀ : CoordinateL2Bound A b B₀ := fun l hl => ⟨(hLo l hl).1,(hLo l hl).2.2.1⟩
  have hL₀ : CoordinateL2Bound L b B₀ := fun l hl => ⟨(hLo l hl).2.1,(hLo l hl).2.2.2⟩
  have hA₁ : CoordinateL2Bound A m B₁ := fun l hl => ⟨(hHi l hl).1,(hHi l hl).2.2.1⟩
  have hL₁ : CoordinateL2Bound L m B₁ := fun l hl => ⟨(hHi l hl).2.1,(hHi l hl).2.2.2⟩
  have hPad {j : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (hx : CoordinateL2Bound A j Q) :
      CoordinateL2Bound M j (B*Q) := by
    intro l hl
    obtain ⟨hMem,hNorm⟩ := hx.map J hA l hl
    exact ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hQ)⟩
  have hZB {j : ℕ} (hj : b ≤ j) {Q : ℝ} (hQ : 0 ≤ Q)
      (hAj : CoordinateL2Bound A j Q) (hLj : CoordinateL2Bound L j Q) :
      CoordinateL2Bound Z j ((C₁*h j)*Q) := by
    have hb₀ := hProduct M L hM hL I₀ 0 hb hj (mul_pos hB hB₀) hB₀
      (hPad hB₀.le hA₀) hL₀ (hPad hQ hAj) hLj
    have hMax : max (B*Q*B₀) (B*B₀*Q) = B*(B₀*Q) := by
      rw [show B*Q*B₀ = B*(B₀*Q) by ring,show B*B₀*Q = B*(B₀*Q) by ring,max_self]
    have hb₁ : CoordinateL2Bound Z j ((2:ℝ)^j*(D*(B*(B₀*Q)))+‖P I₀‖*Q) := by
      simpa only [map_zero,zero_apply,add_zero,sub_zero,norm_zero,zero_mul,hMax,Z,P] using hb₀
    intro l hl
    refine ⟨(hb₁ l hl).1,(hb₁ l hl).2.trans ?_⟩
    have hK : D*B ≤ C₁ := by dsimp only [C₁]; linarith only [norm_nonneg (P I₀)]
    have hK' : ‖P I₀‖ ≤ C₁ := by dsimp only [C₁]; linarith only [mul_nonneg hD.le hB.le]
    calc
      _ = ((D*B)*((2:ℝ)^j*B₀)+‖P I₀‖)*Q := by ring
      _ ≤ (C₁*((2:ℝ)^j*B₀)+C₁)*Q :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right hK (by positivity)) hK') hQ
      _ = _ := by dsimp only [h]; ring
  have hh : h b ≤ h m := add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hB₀.le) le_rfl
  have hZ₀ := hZB le_rfl hB₀.le hA₀ hL₀
  have hZ₁ := hZB hm hB₁ hA₁ hL₁
  have hZpos : 0 < (C₁*h b)*B₀ := by dsimp only [h]; positivity
  let W (x : Space) := P (Z x) (A x+I₀)
  have hW : ContDiff ℝ ∞ W := (P.contDiff.comp hZ).clm_apply (hA.add contDiff_const)
  have hWW := hProduct Z A hZ hA 0 I₀ hb hm hZpos hB₀ hZ₀ hA₀ hZ₁ hA₁
  have hMax : max (((C₁*h m)*B₁)*B₀) (((C₁*h b)*B₀)*B₁) =
      (C₁*h m)*(B₀*B₁) := by
    have hE₀ : ((C₁*h m)*B₁)*B₀ = (C₁*h m)*(B₀*B₁) := by ring
    have hE₁ : ((C₁*h b)*B₀)*B₁ = (C₁*h b)*(B₀*B₁) := by ring
    rw [hE₀,hE₁,max_eq_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh hC₁.le) (mul_nonneg hB₀.le hB₁))]
  have hWW' : CoordinateL2Bound W m
      ((2:ℝ)^m*(D*((C₁*h m)*(B₀*B₁)))+‖P.flip I₀‖*((C₁*h m)*B₁)) := by
    simpa only [map_zero,zero_apply,add_zero,sub_zero,norm_zero,zero_mul,hMax,W,P] using hWW
  have hE : (fun x => spatialOperatorEntries (piolaVelocityCoefficient (w x) (F x) (V x) (k x))) = J ∘ W := by
    funext x
    have hN : A x+I₀ = spatialOperatorEntries (N x) := by
      change spatialOperatorEntries (N x-1)+spatialOperatorEntries 1 = _
      rw [← map_add,sub_add_cancel]
    have hM' : M x+I₀ = spatialOperatorEntries (N x).adjoint := by
      change spatialMatrixEntryAdjoint (A x)+I₀ = _
      have hId : spatialMatrixEntryAdjoint I₀ = I₀ := spatialMatrixEntryAdjoint_one
      rw [← hId,← map_add,hN,spatialMatrixEntryAdjoint_of_operator]
    simp only [Function.comp_apply,W,Z]
    rw [hM',hN,piolaVelocityCoefficient_eq_massScaled (hw x)]
    dsimp only [L]
    simp only [J,P,N,spatialMatrixEntryProduct_of_operators,spatialMatrixEntryAdjoint_of_operator]
  dsimp only [E]
  rw [hE]
  obtain ⟨hMem,hNorm⟩ := hWW'.map J hW I hI
  refine ⟨hMem,hNorm.trans ?_⟩
  have hLow : D*((2:ℝ)^m*B₀)+‖P.flip I₀‖ ≤ C₂*h m := by
    have hD' : D ≤ C₂ := by dsimp only [C₂]; linarith only [norm_nonneg (P.flip I₀)]
    have hP' : ‖P.flip I₀‖ ≤ C₂ := by dsimp only [C₂]; linarith only [hD.le]
    dsimp only [h]
    rw [mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right hD' (by positivity)) hP'
  calc
    _ = (‖J‖*(C₁*h m))*(D*((2:ℝ)^m*B₀)+‖P.flip I₀‖)*B₁ := by ring
    _ ≤ (‖J‖*(C₁*h m))*(C₂*h m)*B₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLow (by dsimp only [h]; positivity)) hB₁
    _ = (‖J‖*C₁*C₂)*(h m)^2*B₁ := by ring
    _ ≤ C*(h m)^2*B₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) hB₁

end ChaplyginBlowup.Acoustic
