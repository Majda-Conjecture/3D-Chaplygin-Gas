import ChaplyginBlowup.FiniteJacobiBesselValueTrace
import ChaplyginBlowup.FiniteLeibnizTameBounds
import ChaplyginBlowup.AcousticBesselTimeBounds
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Bound the same closed-time Bessel source from its finite Leibniz
sums. The fixed weight is used as a bounded multiplier. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Helmholtz
local notation "μ" => (volume : Measure Space)
local notation "L²c" => Sobolev.SpatialL2

private theorem finite_weightWord_norm_le
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (I : List (Fin 3))
    (U : List Space → L²c) (W : L²c) {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (ha : ∀ J : List (Fin 3), J.length ≤ I.length →
      ∀ x, ‖orderedDerivative (J.map axis) f x‖ ≤ B)
    (hu : ∀ J : List (Fin 3), J.length ≤ I.length → ‖U (J.map axis)‖ ≤ V)
    (hRep : ∀ᵐ x ∂μ, W x =
      ((derivativePartitions I).map (fun J =>
        orderedDerivative (J.1.map axis) f x • U (J.2.map axis) x)).sum) :
    ‖W‖ ≤ (2 : ℝ)^I.length*(B*V) := by
  classical
  let S : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℂ)
  have hS : ‖S‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    have hid : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := norm_id_le
    simp only [S,toSpanSingleton_apply,norm_smul,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hid
  let JSet := derivativePartitions I
  let F (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
    orderedDerivative (J.1.map axis) f x • U (J.2.map axis) x
  have hPart (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ JSet) :
      ∃ Z : L²c, (Z : Space → ℂ) =ᵐ[μ] F J ∧ ‖Z‖ ≤ B*V := by
    have hLen : J.1.length+J.2.length = I.length := derivativePartitions_length hJ
    let a : Space → (ℂ →L[ℝ] ℂ) := S ∘ orderedDerivative (J.1.map axis) f
    have haCont : Continuous a :=
      S.continuous.comp (contDiffOn_univ.mp
        (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuous
    have haBd (x : Space) : ‖a x‖ ≤ B :=
      ((S.le_opNorm (orderedDerivative (J.1.map axis) f x)).trans
        (mul_le_mul_of_nonneg_left (ha J.1 (by omega) x) (norm_nonneg S))).trans
        (mul_le_of_le_one_left hB hS)
    have hA : MemLp a ⊤ μ :=
      memLp_top_of_bound haCont.aestronglyMeasurable B (Eventually.of_forall haBd)
    let Z : L²c := spatialCoefficientL2 hA (U (J.2.map axis))
    refine ⟨Z,?_,?_⟩
    · change ∀ᵐ x ∂μ, Z x = F J x
      filter_upwards [spatialCoefficientL2_ae hA (U (J.2.map axis))] with x hx
      simpa only [Z,a,F,Function.comp_apply,S,toSpanSingleton_apply,smul_apply,id_apply] using hx
    · exact ((spatialCoefficientL2 hA).le_of_opNorm_le
        (spatialCoefficientL2_norm_le hA hB (Eventually.of_forall haBd)) _).trans
        (mul_le_mul_of_nonneg_left (hu J.2 (by omega)) hB)
  let P (J : List (Fin 3) × List (Fin 3)) := if hJ : J ∈ JSet then (hPart J hJ).choose else 0
  have hP (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ JSet) :
      (P J : Space → ℂ) =ᵐ[μ] F J ∧ ‖P J‖ ≤ B*V := by
    rw [show P J = (hPart J hJ).choose from dif_pos hJ]
    exact (hPart J hJ).choose_spec
  have hSum : W = (JSet.map P).sum := by
    apply Lp.ext
    filter_upwards [hRep,spatialL2_coe_listSum_apply JSet P F (fun J hJ => (hP J hJ).1)] with x hW hSum
    exact hW.trans hSum.symm
  have hList (l : List (List (Fin 3) × List (Fin 3))) (hl : ∀ J ∈ l, J ∈ JSet) :
      ‖(l.map P).sum‖ ≤ (l.length : ℝ)*(B*V) := by
    induction l with
    | nil => simp
    | cons J r ih =>
      have hJ := (hP J (hl J List.mem_cons_self)).2
      have hr := ih (fun J hJ => hl J (List.mem_cons_of_mem _ hJ))
      calc
        _ ≤ B*V+(r.length : ℝ)*(B*V) :=
          (norm_add_le (P J) (r.map P).sum).trans (add_le_add hJ hr)
        _ = _ := by simp [List.length_cons,Nat.cast_add,add_mul,add_comm]
  rw [hSum]
  have hCard : JSet.length = 2^I.length := derivativePartitions_card I
  simpa only [hCard,Nat.cast_pow,Nat.cast_ofNat] using hList JSet (fun _ h => h)

set_option maxHeartbeats 4000000 in
theorem exists_finiteJacobiBesselValue_trace_word_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (a : (Bool × Fin 3) → Icc (0:ℝ) T → Space → ℝ),
    (∀ j t, ContDiff ℝ ∞ (a j t)) →
    ∀ (C : Fin 3 → List Space → Trace T ScalarL2)
      (V W : (Bool × Fin 3) → List Space → Trace T L²c),
    (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => C j l t)) →
    (∀ j t l, l.length ≤ n+1 → (C j l t : Space → ℝ) =ᵐ[μ] orderedDerivative l (a (true,j) t)) →
    (∀ j t, HasSpatialWeakDerivativesTo (n+1) (fun l => V j l t)) →
    (∀ j (l : List Space), l.length ≤ n+1 → ∀ t, ∀ᵐ x ∂μ, W j l t x =
      ((derivativePartitions l).map (fun p =>
        orderedDerivative p.1 (a j t) x • V j p.2 t x)).sum) →
    ∀ {A₀ A₁ V₀ V₁ B : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ V₀ → 0 ≤ V₁ → 0 ≤ B →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => C j l t) k ≤ A₀) →
    (∀ j t k, k ≤ n+1 → spatialWordMaximum (fun l => C j l t) k ≤ A₁) →
    (∀ j t k, k ≤ b → spatialWordMaximum (fun l => V j l t) k ≤ V₀) →
    (∀ j t k, k ≤ n+1 → spatialWordMaximum (fun l => V j l t) k ≤ V₁) →
    (∀ j t (I : List (Fin 3)), I.length ≤ n+1 →
      ∀ x, ‖orderedDerivative (I.map axis) (a (false,j) t) x‖ ≤ B) →
    ∀ (I : List (Fin 3)), I.length ≤ n+1 → ∀ t,
      ‖(Complex.reCLM.compLpL 2 μ) (∑ j, W j (I.map axis) t)‖ ≤
        (2:ℝ)^I.length*K*(A₁*V₀+(A₀+B)*V₁) := by
  obtain ⟨D,hD,hTame⟩ := exists_finiteLeibniz_tame_bound (K := ℝ) (L := ℂ) (E := ℂ)
  let S := toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℂ)
  let L := Complex.reCLM.compLpL 2 μ
  let E := 1+D*‖S‖
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨6*(‖L‖+1)*E,by positivity,?_⟩
  intro T b n hb hbn a hAs C V W hC hAC hV hW A₀ A₁ V₀ V₁ B hA₀ hA₁ hV₀ hV₁ hB
    hCL hCH hVL hVH hBword I hI t
  have hh (j : Bool × Fin 3) :
      ‖W j (I.map axis) t‖ ≤ (2:ℝ)^I.length*E*(A₁*V₀+(A₀+B)*V₁) := by
    rcases j with ⟨s,j⟩
    cases s with
    | false =>
      have hCoeff (J : List (Fin 3)) (hJ : J.length ≤ I.length) (x : Space) :
          ‖orderedDerivative (J.map axis) (a (false,j) t) x‖ ≤ B :=
        hBword j t J (hJ.trans hI) x
      have hVel (J : List (Fin 3)) (hJ : J.length ≤ I.length) :
          ‖V (false,j) (J.map axis) t‖ ≤ V₁ := by
        have h := norm_weakWord_le_maximum (fun l => V (false,j) l t) J.get
        rw [List.ofFn_get] at h
        exact h.trans (hVH _ t _ (hJ.trans hI))
      have hRep := hW (false,j) (I.map axis) (by simpa only [List.length_map] using hI) t
      simp only [derivativePartitions_map,List.map_map,Function.comp_def] at hRep
      refine (finite_weightWord_norm_le (a (false,j) t) (hAs (false,j) t) I
        (fun l => V (false,j) l t) (W (false,j) (I.map axis) t) hB hV₁ hCoeff hVel hRep).trans ?_
      have hE₁ : 1 ≤ E := le_add_of_nonneg_right (mul_nonneg hD.le (norm_nonneg S))
      have hProd : B*V₁ ≤ E*(A₁*V₀+(A₀+B)*V₁) :=
        (((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₀.le) hV₁).trans
          (le_add_of_nonneg_left (mul_nonneg hA₁ hV₀))).trans
          (le_mul_of_one_le_left
            (add_nonneg (mul_nonneg hA₁ hV₀) (mul_nonneg (add_nonneg hA₀.le hB) hV₁)) hE₁))
      exact (mul_le_mul_of_nonneg_left hProd (pow_nonneg (by norm_num) _)).trans_eq (mul_assoc _ _ _).symm
    | true =>
      let A (l : List Space) (f : Space → ℝ) := orderedDerivative l f
      let U (l : List Space) := V (true,j) l t
      have hAs' (l : List Space) : ContDiff ℝ ∞ (A l (a (true,j) t)) :=
        contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hAs (true,j) t).contDiffOn)
      have hRep := hW (true,j) (I.map axis) (by simpa only [List.length_map] using hI) t
      simp only [derivativePartitions_map,List.map_map,Function.comp_def] at hRep
      have hDeriv (l : List Space) (d : Fin 3) (x : Space) :
          fderiv ℝ (A l (a (true,j) t)) x (axis d) = A (axis d::l) (a (true,j) t) x := rfl
      have hTameRep : ∀ᵐ x ∂μ, W (true,j) (I.map axis) t x =
          ((derivativePartitions I).map (fun J =>
            S (A ((J.1++[]).map axis) (a (true,j) t) x) (U (J.2.map axis) x))).sum := by
        simpa only [List.append_nil,S,toSpanSingleton_apply,smul_apply,id_apply,U] using hRep
      have hLen : I.length+([] : List (Fin 3)).length ≤ n+1+2 := by
        simp only [List.length_nil,add_zero]
        omega
      have hLen' : I.length+([] : List (Fin 3)).length ≤ n+1 := by
        simpa only [List.length_nil,add_zero] using hI
      have hBound : ‖W (true,j) (I.map axis) t‖ ≤
          (2:ℝ)^I.length*(D*‖S‖)*(A₁*V₀+A₀*V₁) :=
        hTame (b := b) (n := n+1) (mA := n+1)
          (fun l => A l (a (true,j) t)) (fun l => C j l t) U (W (true,j) (I.map axis) t)
          S I [] hb (hbn.trans (Nat.le_succ n)) le_rfl hI hLen hLen' hAs' hDeriv
          (hAC j t) (hC j t) (hV (true,j) t) hTameRep hA₀ hA₁ hV₀ hV₁
          (hCL j t) (hVL (true,j) t) (hCH j t) (hVH (true,j) t)
      have hCost : D*‖S‖ ≤ E := le_add_of_nonneg_left zero_le_one
      have hPower : 0 ≤ (2:ℝ)^I.length := pow_nonneg (by norm_num) _
      have hNonneg : 0 ≤ A₁*V₀+A₀*V₁ := add_nonneg (mul_nonneg hA₁ hV₀) (mul_nonneg hA₀.le hV₁)
      have hEpos : 0 ≤ (2:ℝ)^I.length*E := mul_nonneg hPower hE.le
      exact hBound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hCost hPower)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hV₁)) hNonneg hEpos)
  refine ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hh j)) (norm_nonneg L))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  calc
    _ ≤ (‖L‖+1)*(6*((2:ℝ)^I.length*E*(A₁*V₀+(A₀+B)*V₁))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
