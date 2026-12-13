import ChaplyginBlowup.SoundProfileMeanCoefficientTimeSlices
import ChaplyginBlowup.ConjugatingLogGradientOrderedWeight
import ChaplyginBlowup.OrderedWordDirectionalWeight
import ChaplyginBlowup.OrderedWordClmProduct
import ChaplyginBlowup.DerivativeWeightMixedLeibniz

/-! Quantitative mixed coefficients of the actual mean rows. The
principal rows use the same total order of the background. The lower row
uses one more spatial derivative or one logarithmic-weight shift. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem norm_orderedWordJet_map_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (u : Space → E) (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : Space) :
    ‖orderedWordJet axis (L ∘ u) x m‖ ≤ ‖L‖*‖orderedWordJet axis u x m‖ := by
  let B := finiteL2Diagonal (Fin m → Fin 3) L
  have h : orderedWordJet axis (L ∘ u) x m = B (orderedWordJet axis u x m) := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_map isOpen_univ (List.ofFn (axis ∘ w)) L hu.contDiffOn (mem_univ x)
  rw [h]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_finiteL2Diagonal_le _ _) (norm_nonneg _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 16500000 in
private theorem norm_orderedWordJet_scalar_smul_le_shiftedWeight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Space → ℝ) (u : Space → E) (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u)
    (m j : ℕ) (x : Space) {A r B H : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hbJ : ∀ l ≤ m, ‖orderedWordJet axis b x l‖ ≤ B*weight (l+1) A r)
    (huJ : ∀ l ≤ m, ‖orderedWordJet axis u x l‖ ≤ H*weight (l+j) A r) :
    ‖orderedWordJet axis (fun y => b y • u y) x m‖ ≤ 3*B*H*weight (m+j+1) A r := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  let C := fun y => L (b y)
  have hC := L.contDiff.comp hb
  have hHead : ‖b x‖ ≤ B*weight 1 A r := by
    simpa [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs] using hbJ 0 (Nat.zero_le _)
  have hBg (l : ℕ) (hl : l ≤ m) : ‖orderedWordJet axis C x l‖ ≤ B*weight (l+1) A r := by
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun z => by
      simpa only [L,one_mul] using (opNorm_lsmul_apply_le (𝕜 := ℝ) (E := E) z))
    exact (norm_orderedWordJet_map_le L b hb l x).trans
      (((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _)).trans (hbJ l hl))
  have hTerm : ‖orderedWordJet axis (fun y => b y • u y) x m‖ ≤
      ‖C x‖*‖orderedWordJet axis u x m‖ + ∑ d ∈ range m,
        ((m.choose (d+1):ℝ)*‖orderedWordJet axis C x (d+1)‖)*‖orderedWordJet axis u x (m-(d+1))‖ := by
    simpa only [one_smul,C,L,lsmul_apply] using norm_smul_orderedWordJet_clm_apply_le isOpen_univ (mem_univ x) axis C u
      hC.contDiffOn hu.contDiffOn (1:ℝ) m
  let S (l : ℕ) := (m.choose l:ℝ)*weight (l+1) A r*weight (m-l+j) A r
  have hS : (∑ l ∈ range (m+1), S l) ≤ 3*weight (m+j+1) A r := by
    simpa only [S,Nat.choose_zero_right,Nat.cast_one,one_mul,add_zero,Nat.sub_zero] using
      (sum_mixedLeibniz_split_weights_le hA hr m j 0 1 0 (Nat.zero_le _))
  refine hTerm.trans ?_
  calc
    _ ≤ B*H*S 0+ ∑ d ∈ range m, B*H*S (d+1) := by
      apply add_le_add
      · have hh := mul_le_mul ((opNorm_lsmul_apply_le (𝕜 := ℝ) (E := E) (b x)).trans hHead)
          (huJ m le_rfl) (norm_nonneg _) (by unfold weight; positivity)
        refine hh.trans_eq ?_
        simp only [S,Nat.choose_zero_right,Nat.cast_one,one_mul,zero_add,Nat.sub_zero]
        ring
      · apply sum_le_sum
        intro d hd
        have hd' : d+1 ≤ m := Nat.succ_le_of_lt (mem_range.mp hd)
        have hh : ((m.choose (d+1):ℝ)*‖orderedWordJet axis C x (d+1)‖)*‖orderedWordJet axis u x (m-(d+1))‖ ≤
            ((m.choose (d+1):ℝ)*(B*weight (d+1+1) A r))*(H*weight (m-(d+1)+j) A r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hBg (d+1) hd') (Nat.cast_nonneg _))
            (huJ (m-(d+1)) (Nat.sub_le _ _)) (norm_nonneg _) (by unfold weight; positivity)
        exact hh.trans_eq (by dsimp only [S]; ring)
    _ = B*H*(∑ l ∈ range (m+1), S l) := by rw [sum_range_succ',mul_add,mul_sum]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hS (mul_nonneg hB hH)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 24000000 in
theorem weightedProfileMeanCoefficient_orderedJet_le_totalWeight {T a R A r H : ℝ}
    (hT : 0 < T) (hR : 1 ≤ R) (hA : 2 ≤ A) (hr : 1 ≤ r) (hH : 0 ≤ H)
    (Z : SpaceTime → AcousticFibre) (hZ : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (j k : ℕ) (t : Icc (0:ℝ) T) :
    let U := profileSlabTimeSlice T Z j t
    let B (i : Option (Fin 3)) := profileSlabTimeSlice T (weightedProfileMeanCoefficient a R Z i) j t
    (∀ l ≤ k, ∀ x, ‖orderedWordJet axis U x l‖ ≤ H*weight (l+j) A r) →
    (∀ (i : Fin 3) l, l ≤ k → ∀ x, ‖orderedWordJet axis (B (some i)) x l‖ ≤ 2*H*weight (l+j) A r) ∧
    (∀ l, l+1 ≤ k → ∀ x, ‖orderedWordJet axis (B none) x l‖ ≤ 6*(1+3 * |a|)*H*weight (l+j+1) A r) := by
  intro U B hU
  let L (i : Fin 3) := soundPrincipal (axis i)
  let F (i : Fin 3) := L i ∘ U
  let g (i : Fin 3) (x : Space) := conjugatingLogGradient a R x i
  let S (i : Fin 3) := (L i).flip ∘ directional (axis i) U
  let Q (i : Fin 3) (x : Space) := g i x • F i x
  have hA₀ : 0 ≤ A := by linarith only [hA]
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hSmooth : ContDiff ℝ ∞ U := profileSlabTimeSlice_contDiff hT hZ j t
  have hAxis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
  have hL (i : Fin 3) : ‖L i‖ ≤ 2 := by simpa only [L,hAxis,mul_one] using soundPrincipal_norm_le (axis i)
  have hF (i : Fin 3) : ContDiff ℝ ∞ (F i) := (L i).contDiff.comp hSmooth
  have hg (i : Fin 3) : ContDiff ℝ ∞ (g i) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp
      (conjugatingLogGradient_contDiff a (zero_lt_one.trans_le hR))
  have hD (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) U) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hSmooth.contDiffOn)
  have hS (i : Fin 3) : ContDiff ℝ ∞ (S i) := (L i).flip.contDiff.comp (hD i)
  have hQ (i : Fin 3) : ContDiff ℝ ∞ (Q i) := (hg i).smul (hF i)
  have hPrincipal (i : Fin 3) (l : ℕ) (hl : l ≤ k) (x : Space) :
      ‖orderedWordJet axis (F i) x l‖ ≤ 2*H*weight (l+j) A r := by
    refine (norm_orderedWordJet_map_le (L i) U hSmooth l x).trans ?_
    exact (mul_le_mul (hL i) (hU l hl x) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hExact (x : Space) := weightedProfileMeanCoefficient_timeSlice_eq hT a R Z hZ j t x
  refine ⟨?_,?_⟩
  · intro i l hl x
    rw [show B (some i) = F i from funext fun y => (hExact y).1 i]
    exact hPrincipal i l hl x
  · intro l hl x
    let W := weight (l+j+1) A r
    have hSBound (i : Fin 3) : ‖orderedWordJet axis (S i) x l‖ ≤ 2*H*W := by
      refine (norm_orderedWordJet_map_le (L i).flip _ (hD i) l x).trans ?_
      rw [opNorm_flip]
      have h := (norm_orderedWordJet_directional_le axis U x l i).trans (hU (l+1) hl x)
      have idx : l+1+j = l+j+1 := by omega
      exact (mul_le_mul (hL i) h (norm_nonneg _) (by norm_num)).trans_eq (by rw [idx]; dsimp only [W]; ring)
    have hQBound (i : Fin 3) : ‖orderedWordJet axis (Q i) x l‖ ≤ 3 * |a| * (2*H)*W :=
      norm_orderedWordJet_scalar_smul_le_shiftedWeight (g i) (F i) (hg i) (hF i) l j x hA₀ hr₀
        (abs_nonneg a) (by positivity) (fun d _ => norm_orderedWordJet_conjugatingLogGradient_le_weight a hR hA hr i d x)
        (fun d hd => hPrincipal i d (by omega) x)
    have hRead : B none = fun y => ∑ i : Fin 3, (S i y-Q i y) := funext fun y => (hExact y).2
    have hSub (i : Fin 3) : orderedWordJet axis (fun y => S i y-Q i y) x l =
        orderedWordJet axis (S i) x l-orderedWordJet axis (Q i) x l := by
      apply PiLp.ext
      intro w
      exact orderedDerivative_sub isOpen_univ (List.ofFn (axis ∘ w)) (hS i).contDiffOn (hQ i).contDiffOn (mem_univ x)
    have hSum : orderedWordJet axis (B none) x l = ∑ i : Fin 3, orderedWordJet axis (fun y => S i y-Q i y) x l := by
      rw [hRead]
      apply PiLp.ext
      intro w
      let P : FiniteL2Array (Fin l → Fin 3) (AcousticFibre →L[ℝ] AcousticFibre) →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
        PiLp.proj 2 (fun _ : Fin l → Fin 3 => AcousticFibre →L[ℝ] AcousticFibre) w
      change orderedDerivative (List.ofFn (axis ∘ w)) (fun y => ∑ i : Fin 3, (S i y-Q i y)) x =
        P (∑ i : Fin 3, orderedWordJet axis (fun y => S i y-Q i y) x l)
      rw [map_sum]
      exact orderedDerivative_finset_sum isOpen_univ (List.ofFn (axis ∘ w)) univ (fun i y => S i y-Q i y)
        (fun i _ => ((hS i).sub (hQ i)).contDiffOn) (mem_univ x)
    rw [hSum]
    have hEach (i : Fin 3) : ‖orderedWordJet axis (fun y => S i y-Q i y) x l‖ ≤
        2*H*W+3 * |a| * (2*H)*W := by
      rw [hSub]
      exact (norm_sub_le _ _).trans (add_le_add (hSBound i) (hQBound i))
    calc
      _ ≤ ∑ i : Fin 3, ‖orderedWordJet axis (fun y => S i y-Q i y) x l‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, (2*H*W+3 * |a| * (2*H)*W) := sum_le_sum fun i _ => hEach i
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp only [W]; ring

end ChaplyginBlowup.Acoustic
