import ChaplyginBlowup.SoundMaterialQuotientSpatial
import ChaplyginBlowup.SoundProjectedSpatialJets
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! The quadratic spatial grades are read from the mass and momentum
equations of the same classical base flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap Finset
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 12000000 in
theorem exists_soundPrepared_spatialQuadraticRates (q : ℕ) {a μ₀ R S A : ℝ}
    (ha : 0 < a) (hμ₀ : 0 < μ₀) (hR : 0 ≤ R) (hS : 0 ≤ S) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T s μ : ℝ}, 0 < μ → μ ≤ μ₀ → s ∈ Ico 0 T →
      ∀ (v : ℝ → Space → Space) (c : ℝ → Space → ℝ),
        SoundEquations v c T → (∀ x, a ≤ c s x) →
      ∀ (Z F : List (Fin 3) → Space → AcousticFibre) (U V : List (Fin 3) → H),
        (∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x) →
        (∀ l x, HasFDerivAt (F l) (soundSpatialDifferential (fun i => F (i::l) x)) x) →
        (∀ l, (U l : Space → AcousticFibre) =ᵐ[volume] Z l) →
        (∀ l, (V l : Space → AcousticFibre) =ᵐ[volume] F l) →
        (∀ x, v s x = (Z [] x).snd ∧ c s x = 1+(Z [] x).fst) →
        (∀ x, derivWithin (fun t => v t x) (Ici 0) s = (F [] x).snd ∧
          derivWithin (fun t => c t x) (Ici 0) s = (F [] x).fst) →
        (∀ l : List (Fin 3), l.length ≤ q → ∀ x, ‖Z l x‖ ≤ R*μ) →
        (∀ l : List (Fin 3), l.length ≤ q+1 → ‖U l‖ ≤ S*μ) →
        (∀ l : List (Fin 3), l.length ≤ q → ‖V l‖ ≤ A*μ^2) →
        ∀ l : List (Fin 3), l.length ≤ q →
        let G := orderedDerivative (l.map axis) (gradient (c s))
        let D := orderedDerivative (l.map axis) (divergence (v s))
        (MemLp G 2 (volume : Measure Space) ∧ lpNorm G 2 volume ≤ K*μ^2) ∧
        (MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ K*μ^2) := by
  have hR₀ : 0 ≤ 1+R*μ₀ := add_nonneg zero_le_one (mul_nonneg hR hμ₀.le)
  obtain ⟨B,hB,hBB⟩ := exists_soundReciprocal_coordinateBound q ha hR₀
  let W := (2:ℝ)^q
  let K₀ := (W*B)*(A+W*R*(3*S))
  have hK₀ : 0 ≤ K₀ := by
    dsimp only [K₀,W]
    exact mul_nonneg (mul_nonneg (by positivity) hB.le)
      (add_nonneg hA (mul_nonneg (mul_nonneg (by positivity) hR) (mul_nonneg (by norm_num) hS)))
  let K := 1+K₀
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one hK₀
  refine ⟨K,hK,?_⟩
  intro T s μ hμ hμB hs v c hEq hc₀ Z F U V hZ hF hU hV hZv hFt hSup hEnergy hTime l hl G D
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hP (x : AcousticFibre) : ‖P x‖ ≤ ‖x‖ :=
    WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) x
  have hQ (x : AcousticFibre) : ‖Q x‖ ≤ ‖x‖ :=
    WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x
  have hPn : ‖P‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x => (hP x).trans_eq (one_mul _).symm
  have hQn : ‖Q‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x => (hQ x).trans_eq (one_mul _).symm
  have hv : v s = Q ∘ Z [] := funext fun x => (hZv x).1
  have hc : c s = fun x => 1+P (Z [] x) := funext fun x => (hZv x).2
  have hZs := soundSpatialJets_contDiff Z hZ []
  have hFs := soundSpatialJets_contDiff F hF []
  have hvs : ContDiff ℝ ∞ (v s) := by
    rw [hv]
    exact Q.contDiff.comp hZs
  have hcs : ContDiff ℝ ∞ (c s) := by
    rw [hc]
    exact contDiff_const.add (P.contDiff.comp hZs)
  have hvSup (j : List (Fin 3)) (hj : j.length ≤ q) (x : Space) :
      ‖orderedDerivative (j.map axis) (v s) x‖ ≤ R*μ := by
    rw [hv, orderedDerivative_map isOpen_univ _ Q hZs.contDiffOn (mem_univ x),
      ← soundSpatialJets_eq_orderedDerivative Z hZ]
    exact (hQ _).trans (hSup j hj x)
  have hcSup (j : List (Fin 3)) (hj : j.length ≤ q) (x : Space) :
      ‖orderedDerivative (j.map axis) (c s) x‖ ≤ 1+R*μ₀ := by
    have he : c s = fun y => (1:ℝ)+(P ∘ Z []) y := hc
    rw [he, orderedDerivative_add isOpen_univ _
      (contDiffOn_const (c := (1:ℝ))) (P.contDiff.comp hZs).contDiffOn (mem_univ x)]
    change ‖orderedDerivative (j.map axis) (fun _ : Space => (1:ℝ)) x +
      orderedDerivative (j.map axis) (P ∘ Z []) x‖ ≤ 1+R*μ₀
    rw [orderedDerivative_map isOpen_univ _ P hZs.contDiffOn (mem_univ x),
      ← soundSpatialJets_eq_orderedDerivative Z hZ]
    have hConst : ‖orderedDerivative (j.map axis) (fun _ : Space => (1:ℝ)) x‖ ≤ 1 := by
      cases j with
      | nil => simp only [List.map_nil,orderedDerivative,norm_one,le_refl]
      | cons i j =>
        rw [orderedDerivative_const_nonempty (1:ℝ) _ (by simp),Pi.zero_apply,norm_zero]
        exact zero_le_one
    exact (norm_add_le _ _).trans (add_le_add hConst ((hP _).trans
      ((hSup j hj x).trans (mul_le_mul_of_nonneg_left hμB hR))))
  have hInv := hBB (c s) hcs hc₀ hcSup
  have hDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : AcousticFibre →L[ℝ] E) (hL : ‖L‖ ≤ 1) (z : E)
      (j : List (Fin 3)) (hj : j.length ≤ q) :
      let J := orderedDerivative (j.map axis) (fderiv ℝ (fun x => z+L (Z [] x)))
      MemLp J 2 (volume : Measure Space) ∧ lpNorm J 2 volume ≤ (3*S)*μ := by
    have h := soundProjected_spatialDifferentialJet_l2 L z Z U hZ hU j
    refine ⟨h.1,h.2.trans ?_⟩
    have hSum : (∑ i : Fin 3, ‖U (j++[i])‖) ≤ 3*(S*μ) := by
      refine (sum_le_sum (fun i _ => hEnergy (j++[i]) (by simpa only [List.length_append,List.length_cons,
        List.length_nil,Nat.zero_add] using Nat.add_le_add_right hj 1))).trans_eq ?_
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    calc
      _ ≤ ∑ i : Fin 3, ‖U (j++[i])‖ := mul_le_of_le_one_left
        (sum_nonneg fun i _ => norm_nonneg _) hL
      _ ≤ _ := hSum.trans_eq (by ring)
  have hVd (j : List (Fin 3)) (hj : j.length ≤ q) :
      let J := orderedDerivative (j.map axis) (fderiv ℝ (v s))
      MemLp J 2 (volume : Measure Space) ∧ lpNorm J 2 volume ≤ (3*S)*μ := by
    rw [hv]
    simpa only [zero_add,Function.comp_def] using hDiff Q hQn 0 j hj
  have hCd (j : List (Fin 3)) (hj : j.length ≤ q) :
      let J := orderedDerivative (j.map axis) (fderiv ℝ (c s))
      MemLp J 2 (volume : Measure Space) ∧ lpNorm J 2 volume ≤ (3*S)*μ := by
    rw [hc]
    exact hDiff P hPn 1 j hj
  have hDt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : AcousticFibre →L[ℝ] E) (hL : ‖L‖ ≤ 1) (j : List (Fin 3)) (hj : j.length ≤ q) :
      let J := orderedDerivative (j.map axis) (L ∘ F [])
      MemLp J 2 (volume : Measure Space) ∧ lpNorm J 2 volume ≤ A*μ^2 := by
    have h := soundProjected_coordinateJet_l2 L F V hF hV j
    exact ⟨h.1,h.2.trans ((mul_le_of_le_one_left (norm_nonneg (V j)) hL).trans (hTime j hj))⟩
  have hPos (x : Space) : 0 < c s x := ha.trans_le (hc₀ x)
  have hg := orderedDerivative_soundMaterialQuotient_l2 q hμ.le hB.le hR
    (mul_nonneg (by norm_num) hS) (c s) (v s) (v s) (Q ∘ F []) hcs hPos hvs hvs
    (Q.contDiff.comp hFs) hInv hvSup hVd (hDt Q hQn) l hl
  have hd := orderedDerivative_soundMaterialQuotient_l2 q hμ.le hB.le hR
    (mul_nonneg (by norm_num) hS) (c s) (v s) (c s) (P ∘ F []) hcs hPos hvs hcs
    (P.contDiff.comp hFs) hInv hvSup hCd (hDt P hPn) l hl
  have hGrad : gradient (c s) = fun x => (c s x)⁻¹ • ((Q ∘ F []) x + fderiv ℝ (v s) x (v s x)) :=
    funext fun x => ((soundSpatialDerivatives_eq_materialQuotients hEq hs hPos x).1).trans
      (congrArg (fun y : Space => (c s x)⁻¹ • (y+fderiv ℝ (v s) x (v s x))) (hFt x).1)
  have hDiv : divergence (v s) = fun x => (c s x)⁻¹ • ((P ∘ F []) x + fderiv ℝ (c s) x (v s x)) :=
    funext fun x => ((soundSpatialDerivatives_eq_materialQuotients hEq hs hPos x).2).trans
      (congrArg (fun y : ℝ => (c s x)⁻¹ • (y+fderiv ℝ (c s) x (v s x))) (hFt x).2)
  have hG : G = _ := congrArg (orderedDerivative (l.map axis)) hGrad
  have hD : D = _ := congrArg (orderedDerivative (l.map axis)) hDiv
  rw [hG,hD]
  exact ⟨⟨hg.1,hg.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg μ))⟩,
    ⟨hd.1,hd.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg μ))⟩⟩

end ChaplyginBlowup.Seed
