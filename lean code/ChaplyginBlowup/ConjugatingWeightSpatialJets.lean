import ChaplyginBlowup.HardyDecayingResidual
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.OrderedCoefficientInverse
import ChaplyginBlowup.OrderedPartitionCombinatorics
import Mathlib.Data.List.Induction
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-! Spatial coefficient bounds for the actual fixed logarithmic weight.
The logarithmic gradient itself decays like an inverse radius. Its
nonzero derivatives have the additional decay needed for the Sobolev
product estimates in the weighted right inverse. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

private def weightQuadratic (R : ℝ) (x : Space) : ℝ := R^2+‖x‖^2

private theorem weightQuadratic_dir (R : ℝ) (e : Space) :
    directional e (weightQuadratic R) = fun x => (2:ℝ) * ⟪x,e⟫ := by
  funext x
  change fderiv ℝ (fun y : Space => R^2+‖y‖^2) x e = _
  rw [fderiv_const_add, fderiv_norm_sq_apply]
  simp [two_nsmul,add_apply,innerSL_apply_apply,two_mul]

private theorem weightQuadratic_dir2 (R : ℝ) (d e : Space) :
    directional d (directional e (weightQuadratic R)) = fun _ => (2:ℝ) * ⟪d,e⟫ := by
  rw [weightQuadratic_dir]
  let L : Space →L[ℝ] ℝ := (2:ℝ) • (innerSL ℝ (E := Space)).flip e
  change directional d L = _
  funext x
  rw [directional, L.fderiv]
  rfl

private theorem orderedDerivative_const_vector_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Space) (l : List Space) (v : E) :
    orderedDerivative (d::l) (fun _ => v) = 0 := by
  induction l generalizing d with
  | nil => funext x; simp [orderedDerivative, directional]
  | cons e l ih =>
    rw [orderedDerivative, ih e]
    funext x
    simp [directional]

private theorem orderedDerivative_weightQuadratic_zero (R : ℝ) (l : List Space)
    (hl : 3 ≤ l.length) : orderedDerivative l (weightQuadratic R) = 0 := by
  induction l with
  | nil => simp at hl
  | cons d l ih =>
    change directional d (orderedDerivative l (weightQuadratic R)) = 0
    by_cases h : 3 ≤ l.length
    · rw [ih h]
      funext x
      simp [directional]
    rcases l with _ | ⟨e, l⟩
    · simp at hl
    rcases l with _ | ⟨f, l⟩
    · simp at hl
    have hLen : l.length = 0 := by
      simp only [List.length_cons] at h
      omega
    rw [List.length_eq_zero_iff.mp hLen]
    change directional d (directional e (directional f (weightQuadratic R))) = 0
    rw [weightQuadratic_dir2]
    funext x
    simp [directional]

private theorem orderedDerivative_weightQuadratic_bound
    {R : ℝ} (hR : 0 < R) (x : Space) (l : List Space) (hl : l ≠ [])
    (he : ∀ d ∈ l, ‖d‖ ≤ 1) :
    let r := Real.sqrt (weightQuadratic R x)
    ‖orderedDerivative l (weightQuadratic R) x‖ ≤ 2*r^2*(r⁻¹)^l.length := by
  intro r
  have hQ : 0 < weightQuadratic R x := by unfold weightQuadratic; positivity
  have hr : 0 < r := Real.sqrt_pos.2 hQ
  have hr₂ : r^2 = R^2+‖x‖^2 := Real.sq_sqrt hQ.le
  have hx : ‖x‖ ≤ r := by nlinarith [norm_nonneg x, sq_nonneg R]
  rcases l with _ | ⟨e, l⟩
  · contradiction
  rcases l with _ | ⟨d, l⟩
  · change ‖directional e (weightQuadratic R) x‖ ≤ 2*r^2*(r⁻¹)^1
    rw [weightQuadratic_dir, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_eq_abs,show 2*r^2*(r⁻¹)^1 = 2*r by field_simp [hr.ne'] <;> ring]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm x e).trans (by
      simpa only [mul_one] using mul_le_mul hx (he e (by simp)) (norm_nonneg _) hr.le)) (by norm_num)
  rcases l with _ | ⟨b, l⟩
  · change ‖directional e (directional d (weightQuadratic R)) x‖ ≤ 2*r^2*(r⁻¹)^2
    rw [weightQuadratic_dir2, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      Real.norm_eq_abs,show 2*r^2*(r⁻¹)^2 = 2*1 by field_simp [hr.ne'] <;> ring]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm e d).trans (by
      simpa only [mul_one] using mul_le_mul (he e (by simp)) (he d (by simp)) (norm_nonneg _) zero_le_one))
      (by norm_num)
  · rw [orderedDerivative_weightQuadratic_zero R _ (by simp),Pi.zero_apply,norm_zero]
    positivity

private theorem orderedDerivative_scaledId_bound (a : ℝ) (x : Space) (l : List Space)
    (hl : l ≠ []) (he : ∀ d ∈ l, ‖d‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    ‖orderedDerivative l (fun y : Space => a • y) x‖ ≤ r^2*(|a| *(r⁻¹)^(l.length+1)) := by
  let A : Space →L[ℝ] Space := a • ContinuousLinearMap.id ℝ Space
  have hA (e : Space) : directional e A = fun _ => a • e := by
    funext y
    rw [directional,A.fderiv]
    rfl
  change ‖orderedDerivative l A x‖ ≤ _
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton j e ih =>
    rw [orderedDerivative_append_eq]
    change ‖orderedDerivative j (directional e A) x‖ ≤ _
    rw [hA]
    rcases j with _ | ⟨d,j⟩
    · change ‖a • e‖ ≤ r^2*(|a| *(r⁻¹)^2)
      rw [norm_smul, Real.norm_eq_abs, show r^2*(|a| *(r⁻¹)^2) = |a| *1 by field_simp [hr.ne'] <;> ring]
      exact mul_le_mul_of_nonneg_left (he e (by simp)) (abs_nonneg a)
    · rw [orderedDerivative_const_vector_zero,Pi.zero_apply,norm_zero]
      positivity

private theorem norm_mapped_sum_le_length {D E : Type*} [NormedAddCommGroup E]
    (l : List D) (F : D → E) (K : ℝ)
    (h : ∀ p ∈ l, ‖F p‖ ≤ K) : ‖(l.map F).sum‖ ≤ (l.length:ℝ)*K := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    have hHead := h p (by simp)
    have hTail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact (norm_add_le _ _).trans (by linarith)

private theorem logGradient_order_factor {m : ℕ} (hm : 0 < m) :
    1+(2:ℝ)^m*(2*(2:ℝ)^(m^2)) ≤ (2:ℝ)^((m+1)^2) := by
  have h (n : ℕ) : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  calc
    _ = 1+(2:ℝ)^(m^2+m+1) := by simp only [pow_add,pow_one]; ring
    _ ≤ (2:ℝ)^(m^2+m+1)+(2:ℝ)^(m^2+m+1) := add_le_add (h _) le_rfl
    _ = (2:ℝ)^(m^2+m+2) := by rw [show m^2+m+2 = (m^2+m+1)+1 by omega,pow_succ]; ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      rw [add_sq]
      simp only [Nat.mul_one,one_pow]
      omega

set_option maxHeartbeats 5800000 in
theorem orderedDerivative_conjugatingLogGradient_bound (a : ℝ) {R : ℝ} (hR : 0 < R)
    (x : Space) (l : List Space) (he : ∀ d ∈ l, ‖d‖ ≤ 1) :
    ‖orderedDerivative l (conjugatingLogGradient a R) x‖ ≤
      |a| *((Real.sqrt (R^2+‖x‖^2))⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2) := by
  let q := weightQuadratic R
  let r := Real.sqrt (q x)
  let g := conjugatingLogGradient a R
  have hqPos (y : Space) : 0 < q y := by dsimp only [q,weightQuadratic]; positivity
  have hr : 0 < r := Real.sqrt_pos.2 (hqPos x)
  have hr₂ : r^2 = q x := Real.sq_sqrt (hqPos x).le
  have hq : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hProd : (fun y => q y • g y) = fun y : Space => a • y := by
    funext y
    change q y • conjugatingLogGradient a R y = a • y
    rw [show conjugatingLogGradient a R y = (a/(R^2+‖y‖^2)) • y from
      conjugatingWeight_log_gradient a hR y,smul_smul]
    congr 1
    change q y*(a/q y) = a
    field_simp [(hqPos y).ne']
  change ‖orderedDerivative l g x‖ ≤ |a| *(r⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2)
  generalize hn : l.length = m
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    by_cases hm : m = 0
    · have hl : l = [] := List.length_eq_zero_iff.mp (hn.trans hm)
      subst l
      subst m
      have hx : ‖x‖ ≤ r := by
        have hrx : r^2 = R^2+‖x‖^2 := hr₂
        nlinarith [norm_nonneg x, sq_nonneg R]
      change ‖conjugatingLogGradient a R x‖ ≤ |a| *(r⁻¹)^1*(2:ℝ)^(1^2)
      rw [show conjugatingLogGradient a R x = (a/(R^2+‖x‖^2)) • x from
        conjugatingWeight_log_gradient a hR x,norm_smul,Real.norm_eq_abs,abs_div]
      rw [show R^2+‖x‖^2 = r^2 from hr₂.symm,abs_of_pos (pow_pos hr 2)]
      calc
        _ ≤ |a| /(r^2)*r := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = |a| *r⁻¹ := by field_simp [hr.ne']
        _ ≤ _ := by
          simp only [one_pow,pow_one]
          exact le_mul_of_one_le_right (by positivity) (by norm_num)
    have hmPos : 0 < m := Nat.pos_of_ne_zero hm
    have hl : l ≠ [] := fun heq => hm (by simpa [heq] using hn.symm)
    let B : ℝ := |a| *(r⁻¹)^(m+1)
    let S := commutatorPartitions l
    let F (p : List Space × List Space) :=
      orderedDerivative p.1 q x • orderedDerivative p.2 g x
    have hB : 0 ≤ B := by positivity
    have hEq := orderedDerivative_smul_eq_partitionSum l hq hg x
    rw [hProd,sum_derivativePartitions_principalTerm l
      (fun p₁ p₂ => orderedDerivative p₁ q x • orderedDerivative p₂ g x)] at hEq
    change orderedDerivative l (fun y : Space => a • y) x =
      q x • orderedDerivative l g x + (S.map F).sum at hEq
    have hTerm (p : List Space × List Space) (hp : p ∈ S) : ‖F p‖ ≤ 2*(r^2*B)*(2:ℝ)^(m^2) := by
      have hmem := (List.mem_filter.mp hp).1
      have hsum := derivativePartitions_length hmem
      have hrlt := commutatorPartitions_right_length hp
      have hne : p.1 ≠ [] := by
        intro heq
        simp only [heq,List.length_nil,zero_add] at hsum
        exact (Nat.ne_of_lt hrlt) hsum
      have hLeft : ∀ d ∈ p.1, ‖d‖ ≤ 1 := fun d hd =>
        he d ((derivativePartitions_subset hmem).1 hd)
      have hRight : ∀ d ∈ p.2, ‖d‖ ≤ 1 := fun d hd =>
        he d ((derivativePartitions_subset hmem).2 hd)
      have hF := orderedDerivative_weightQuadratic_bound hR x p.1 hne hLeft
      have hG := ih p.2.length (hrlt.trans_eq hn) p.2 hRight rfl
      have hExp : (2:ℝ)^((p.2.length+1)^2) ≤ (2:ℝ)^(m^2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
      change ‖orderedDerivative p.1 q x‖ ≤ _ at hF
      have hG' := hG.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
      change ‖orderedDerivative p.1 q x • orderedDerivative p.2 g x‖ ≤ _
      rw [norm_smul]
      refine (mul_le_mul hF hG' (norm_nonneg _) (by positivity)).trans_eq ?_
      have hLen : p.1.length+(p.2.length+1) = m+1 := by omega
      dsimp only [B]
      rw [← hLen,pow_add]
      ring
    have hLen : S.length ≤ 2^m := by
      rw [← hn,← derivativePartitions_card l]
      exact List.length_filter_le ..
    have hLen' : (S.length:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hLen
    have hSum := (norm_mapped_sum_le_length S F _ hTerm).trans
      (mul_le_mul_of_nonneg_right hLen' (by positivity))
    have hNum := orderedDerivative_scaledId_bound a x l hl he hr
    rw [hn] at hNum
    have hMain : ‖q x • orderedDerivative l g x‖ ≤ (r^2*B)*((2:ℝ)^((m+1)^2)) := by
      rw [eq_sub_iff_add_eq.mpr hEq.symm]
      calc
        _ ≤ ‖orderedDerivative l (fun y : Space => a • y) x‖ + ‖(S.map F).sum‖ := norm_sub_le _ _
        _ ≤ r^2*B + (2:ℝ)^m*(2*(r^2*B)*(2:ℝ)^(m^2)) := add_le_add hNum hSum
        _ = (r^2*B)*(1+(2:ℝ)^m*(2*(2:ℝ)^(m^2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (logGradient_order_factor hmPos) (by positivity)
    rw [norm_smul,Real.norm_of_nonneg (hqPos x).le,← hr₂,mul_assoc] at hMain
    exact le_of_mul_le_mul_left hMain (pow_pos hr 2)

private theorem orderedDerivative_scale_directions (k : ℝ) (l : List Space)
    {g : Space → Space} (hg : ContDiff ℝ ∞ g) :
    orderedDerivative (l.map (k • ·)) g = fun x => k^l.length • orderedDerivative l g x := by
  induction l with
  | nil => simp [orderedDerivative]
  | cons d l ih =>
    simp only [List.map_cons,orderedDerivative,List.length_cons]
    rw [ih]
    funext x
    have hSmooth : ContDiff ℝ ∞ (orderedDerivative l g) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hg.contDiffOn)
    have hd : DifferentiableAt ℝ (orderedDerivative l g) x :=
      hSmooth.differentiable (by simp) x
    change fderiv ℝ (k^l.length • orderedDerivative l g) x (k • d) =
      k^(l.length+1) • fderiv ℝ (orderedDerivative l g) x d
    rw [fderiv_const_smul hd,smul_apply,map_smul,smul_smul,pow_succ]

/-- The same bound for arbitrary directions, with no loss for unit directions. -/
theorem orderedDerivative_conjugatingLogGradient_uniform_bound (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ B : List Space → ℝ,
      (∀ l x, ‖orderedDerivative l (conjugatingLogGradient a R) x‖ ≤ B l) ∧
      ∀ l, (∀ d ∈ l, ‖d‖ ≤ 1) → B l = |a| *(R⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2) := by
  let s (l : List Space) := l.foldr (fun d k => max ‖d‖ k) 1
  have hs (l : List Space) : 1 ≤ s l ∧ (∀ d ∈ l, ‖d‖ ≤ s l) ∧
      ((∀ d ∈ l, ‖d‖ ≤ 1) → s l = 1) := by
    induction l with
    | nil => simp [s]
    | cons d l ih =>
      have he : s (d::l) = max ‖d‖ (s l) := rfl
      rw [he]
      refine ⟨ih.1.trans (le_max_right _ _),?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact le_max_left _ _
        · exact (ih.2.1 e h).trans (le_max_right _ _)
      · intro h
        rw [ih.2.2 (fun e he => h e (List.mem_cons_of_mem _ he)),max_eq_right (h d List.mem_cons_self)]
  let B (l : List Space) := s l ^ l.length*(|a| *(R⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2))
  refine ⟨B,?_,?_⟩
  · intro l x
    let k := s l
    let J := l.map (k⁻¹ • ·)
    let g := conjugatingLogGradient a R
    have hk : 0 < k := one_pos.trans_le (hs l).1
    have hJ (d : Space) (hd : d ∈ J) : ‖d‖ ≤ 1 := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
      exact (mul_le_mul_of_nonneg_left ((hs l).2.1 e he) (inv_nonneg.mpr hk.le)).trans_eq
        (inv_mul_cancel₀ hk.ne')
    have hBack : J.map (k • ·) = l := by
      simp only [J,List.map_map,Function.comp_def,smul_smul,mul_inv_cancel₀ hk.ne',one_smul,
        List.map_id_fun',id_eq]
    have hg := conjugatingLogGradient_contDiff a hR
    have hRep : orderedDerivative l g x = k^l.length • orderedDerivative J g x := by
      have h := congrFun (orderedDerivative_scale_directions k J hg) x
      rw [hBack] at h
      simpa only [J,List.length_map] using h
    have hLen : J.length = l.length := by simp only [J,List.length_map]
    have hr : R ≤ Real.sqrt (R^2+‖x‖^2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hi : (Real.sqrt (R^2+‖x‖^2))⁻¹ ≤ R⁻¹ := (inv_le_inv₀ (hR.trans_le hr) hR).2 hr
    have hBound := orderedDerivative_conjugatingLogGradient_bound a hR x J hJ
    change ‖orderedDerivative l g x‖ ≤ B l
    rw [hRep,norm_smul,Real.norm_of_nonneg (pow_nonneg hk.le _)]
    apply mul_le_mul_of_nonneg_left (hBound.trans ?_) (pow_nonneg hk.le _)
    change _ ≤ |a| *(R⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2)
    rw [hLen]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hR.trans_le hr).le) hi _) (abs_nonneg _))
      (by positivity)
  · intro l hl
    simp only [B,(hs l).2.2 hl,one_pow,one_mul]

private def weightGradientDecayProfile (x : Space) : ℝ := (1+‖x‖^2)⁻¹

/-- The fixed radius contributes its inverse to the derivative bound.
The maximum lets the same bound cover every word up to order (m). -/
theorem conjugatingLogGradient_coordinate_growth_le (a : ℝ) {R : ℝ} (hR : 0 < R)
    {k m : ℕ} (hkm : k ≤ m) :
    |a| *(R⁻¹)^(k+1)*(2:ℝ)^((k+1)^2) ≤
      |a| *(max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2) := by
  have hi : (R⁻¹)^(k+1) ≤ (max 1 (R⁻¹))^(m+1) :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hR.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 (R⁻¹)) (Nat.succ_le_succ hkm))
  have ht : (2:ℝ)^((k+1)^2) ≤ (2:ℝ)^((m+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.succ_le_succ hkm) 2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) ht (by positivity) (by positivity)

theorem norm_orderedDerivative_conjugatingLogGradient_coordinate_le (a : ℝ) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (I : List (Fin 3)) (hI : I.length ≤ n) (x : Space) :
    ‖orderedDerivative (I.map axis) (conjugatingLogGradient a R) x‖ ≤
      |a| *(max 1 (R⁻¹))^(n+1)*(2:ℝ)^((n+1)^2) := by
  obtain ⟨B,hB,hUnit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hDir : ∀ d ∈ I.map axis, ‖d‖ ≤ 1 := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    simp [axis,PiLp.norm_single]
  have h := hB (I.map axis) x
  rw [hUnit _ hDir,List.length_map] at h
  exact h.trans (conjugatingLogGradient_coordinate_growth_le a hR hI)

private theorem weightGradientDecayProfile_memLp :
    MemLp weightGradientDecayProfile 2 (volume : Measure Space) := by
  have hCont : Continuous weightGradientDecayProfile := by
    exact ((show Continuous (fun _ : Space => (1:ℝ)) from continuous_const).add
      ((continuous_norm (E := Space)).pow 2)).inv₀
      (fun x => show (1+‖x‖^2:ℝ) ≠ 0 by positivity)
  apply (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).2
  have hi : Integrable (fun x : Space => (1+‖x‖^2)^(-(4:ℝ)/2)) (volume : Measure Space) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [finrank_euclideanSpace_fin])
  apply hi.congr
  filter_upwards with x
  rw [show -(4:ℝ)/2 = -(2:ℝ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_two,
    weightGradientDecayProfile,Real.norm_of_nonneg (by positivity),inv_pow]

/-- Only positive-order derivatives of the logarithmic gradient are
used as the spatial L² coefficient in the tame commutator estimate. -/
theorem orderedDerivative_conjugatingLogGradient_memLp_two (a : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (l : List Space) (hl : l ≠ []) (he : ∀ d ∈ l, ‖d‖ ≤ 1) :
    MemLp (orderedDerivative l (conjugatingLogGradient a R)) 2 (volume : Measure Space) ∧
    eLpNorm (orderedDerivative l (conjugatingLogGradient a R)) 2 (volume : Measure Space) ≤
      ENNReal.ofReal (|a| *(2:ℝ)^((l.length+1)^2)) *
        eLpNorm (fun x : Space => (1+‖x‖^2)⁻¹) 2 (volume : Measure Space) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let F := orderedDerivative l (conjugatingLogGradient a R)
  have hF : Continuous F := continuousOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ l
      (conjugatingLogGradient_contDiff a hR₀).contDiffOn).continuousOn
  have hL : 2 ≤ l.length+1 := by
    cases l with
    | nil => contradiction
    | cons d l => simp only [List.length_cons]; omega
  have hDominated : ∀ᵐ x ∂(volume : Measure Space),
      ‖F x‖ ≤ (|a| *(2:ℝ)^((l.length+1)^2))*‖weightGradientDecayProfile x‖ := by
    filter_upwards with x
    let r := Real.sqrt (R^2+‖x‖^2)
    have h₂ : 1+‖x‖^2 ≤ R^2+‖x‖^2 := add_le_add (one_le_pow₀ hR) le_rfl
    have hr₁ : 1 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith only [h₂,sq_nonneg ‖x‖])
    have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
    have hsq : r^2 = R^2+‖x‖^2 := Real.sq_sqrt (by positivity)
    have hPow : (r⁻¹)^(l.length+1) ≤ weightGradientDecayProfile x := by
      calc
        _ ≤ (r⁻¹)^2 := pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ hr₀).mpr hr₁) hL
        _ = (r^2)⁻¹ := inv_pow r 2
        _ ≤ _ := by
          rw [hsq,weightGradientDecayProfile]
          exact inv_anti₀ (by positivity) h₂
    have h := orderedDerivative_conjugatingLogGradient_bound a hR₀ x l he
    change ‖F x‖ ≤ |a| *(r⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2) at h
    rw [Real.norm_of_nonneg (by unfold weightGradientDecayProfile; positivity)]
    refine h.trans ?_
    calc
      _ = (|a| *(2:ℝ)^((l.length+1)^2))*(r⁻¹)^(l.length+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  exact ⟨weightGradientDecayProfile_memLp.of_le_mul hF.aestronglyMeasurable hDominated,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hDominated 2⟩


set_option maxHeartbeats 6700000 in
/-- The term with no derivative on the decaying momentum residual is
controlled by its gradient and the actual logarithmic-weight derivatives. -/
theorem exists_conjugatingLogGradient_residual_bound :
    ∃ C : ℝ≥0, ∀ (a : ℝ) {R : ℝ}, 0 < R →
      ∀ (l : List Space), (∀ d ∈ l, ‖d‖ ≤ 1) →
      ∀ {e : Space → ℝ}, ContDiff ℝ ∞ e → Tendsto e (cocompact Space) (𝓝 0) →
      eLpNorm (fun x => e x • orderedDerivative l (conjugatingLogGradient a R) x) 2 volume ≤
        ENNReal.ofReal (|a| *(R⁻¹)^l.length*(2:ℝ)^((l.length+1)^2))*(C:ℝ≥0∞)*
          eLpNorm (gradient e) 2 volume := by
  obtain ⟨C,hC⟩ := Hardy.exists_decay_hardy_multiplier_constant
  refine ⟨C,?_⟩
  intro a R hR l hL e he hDecay
  apply hC he hDecay
  intro x hx
  let r := Real.sqrt (R^2+‖x‖^2)
  have hRr : R ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hr₀ : 0 < r := hR.trans_le hRr
  have hxr : ‖x‖ ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg R])
  have hPow : (r⁻¹)^(l.length+1) ≤ (R⁻¹)^l.length*‖x‖⁻¹ := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr₀.le) (inv_anti₀ hR hRr) _)
      (inv_anti₀ (norm_pos_iff.mpr hx) hxr) (inv_nonneg.mpr hr₀.le) (by positivity)
  refine (orderedDerivative_conjugatingLogGradient_bound a hR x l hL).trans ?_
  change |a| *(r⁻¹)^(l.length+1)*(2:ℝ)^((l.length+1)^2) ≤ _
  rw [div_eq_mul_inv]
  calc
    _ = (|a| *(2:ℝ)^((l.length+1)^2))*(r⁻¹)^(l.length+1) := by ring
    _ ≤ (|a| *(2:ℝ)^((l.length+1)^2))*((R⁻¹)^l.length*‖x‖⁻¹) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
