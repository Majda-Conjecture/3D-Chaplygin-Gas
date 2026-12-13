import ChaplyginBlowup.SeedFriedrichsCommutator
import ChaplyginBlowup.SeedGevreyWordProducts
import ChaplyginBlowup.OrderedDerivativeSums
import ChaplyginBlowup.OpenAIGeometry.UnshiftedGevreyConvolution

/-! At a fixed Sobolev order, split the actual commutator by whether
a derivative in the external word lands on the coefficient. This is
the split used in Euler's external transport commutator proof. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

def friedrichsInnerCommutator (n : ℕ) (u w : List Space → L²)
    (i : Fin 3) (J I : List (Fin 3)) : L² :=
  ((commutatorPartitions J).map fun p =>
    soundMollifiedMultiplier n u (axis i) (p.1.map axis)
      (spatialMollifier n (w ((p.2++I++[i]).map axis)))).sum

def friedrichsOuterCommutator (n : ℕ) (u w : List Space → L²)
    (i : Fin 3) (J I : List (Fin 3)) : L² :=
  ((derivativePartitions J).map fun p =>
    ((commutatorPartitions I).map fun q =>
      soundMollifiedMultiplier n u (axis i) ((p.1++q.1).map axis)
        (spatialMollifier n (w ((p.2++q.2++[i]).map axis)))).sum).sum

theorem soundFriedrichs_commutator_split (n : ℕ) (u w : List Space → L²)
    (i : Fin 3) (J I : List (Fin 3)) :
    let B := soundMollifiedMultiplier n u (axis i)
    let U (q : List Space) := spatialMollifier n (w (q++[axis i]))
    spatialWeakCommutator B U ((J++I).map axis) =
      friedrichsInnerCommutator n u w i J I+friedrichsOuterCommutator n u w i J I := by
  intro B U
  have h := sum_commutatorPartitions_append J I (fun p =>
    B (p.1.map axis) (U (p.2.map axis)))
  unfold spatialWeakCommutator
  rw [Acoustic.commutatorPartitions_map_eq]
  simpa only [List.map_map,Function.comp_def, friedrichsInnerCommutator,friedrichsOuterCommutator,
    B,U,List.map_append,List.map_cons,List.map_nil] using h

private theorem length_derivativePartitions {D : Type*} (J : List D) :
    (derivativePartitions J).length = 2^J.length := by
  induction J with
  | nil => rfl
  | cons a J ih =>
    simp only [derivativePartitions,List.length_append,List.length_map,List.length_cons,ih,pow_succ]
    omega

private theorem norm_list_sum_of_uniform_bound {D E : Type*} [NormedAddCommGroup E]
    (l : List D) (f : D → E) {C : ℝ} (h : ∀ a ∈ l, ‖f a‖ ≤ C) :
    ‖(l.map f).sum‖ ≤ l.length*C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))).trans_eq (by ring))

set_option maxHeartbeats 8500000 in
theorem exists_friedrichsInnerCommutator_bound (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ (i : Fin 3) (J I : List (Fin 3)), J.length ≤ b →
      let A := friedrichsDerivativeBlock b u
      ‖friedrichsInnerCommutator n u w i J I‖ ≤
        C*(∑ j : Fin 3, A [j])*friedrichsDerivativeBlock b w I := by
  obtain ⟨C,hC,hProd⟩ := exists_soundFriedrichs_derivativeBlock_product
  refine ⟨(2:ℝ)^b*C,by positivity,?_⟩
  intro n u w hu hw i J I hJ A
  let F (p : List (Fin 3) × List (Fin 3)) :=
    soundMollifiedMultiplier n u (axis i) (p.1.map axis)
      (spatialMollifier n (w ((p.2++I++[i]).map axis)))
  have hA (p : List (Fin 3)) : 0 ≤ A p := Real.sqrt_nonneg _
  have hTerm (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ commutatorPartitions J) :
      ‖F p‖ ≤ C*(∑ j : Fin 3, A [j])*friedrichsDerivativeBlock b w I := by
    have hne : p.1 ≠ [] := by
      intro h
      simp [commutatorPartitions,h] at hp
    let j := p.1.getLast hne
    let l := p.1.dropLast
    have hEq : l++[j] = p.1 := List.dropLast_append_getLast hne
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    have hLow : l.length+(i::p.2).length ≤ b := by
      have hL := congrArg List.length hEq
      simp only [List.length_append,List.length_cons] at hL ⊢
      omega
    have hU : spatialMollifier n (w ((p.2++I++[i]).map axis)) =
        spatialMollifier n (w (((i::p.2)++I).map axis)) := by
      simpa only [List.map_append,List.map_cons,List.map_nil,List.cons_append] using
        spatialMollifier_append_direction n w hw ((p.2++I).map axis) (axis i)
    have h := hProd n b hb u w hu hw i [j] I l (i::p.2) hLow (by rw [hEq]; exact hne)
    change ‖F p‖ ≤ _
    unfold F
    rw [← hEq,hU]
    refine h.trans ?_
    have hj : A [j] ≤ ∑ j : Fin 3, A [j] :=
      Finset.single_le_sum (fun k _ => hA [k]) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hC.le) (Real.sqrt_nonneg _)
  have hCount : (commutatorPartitions J).length ≤ 2^b := by
    calc
      _ ≤ (derivativePartitions J).length := List.length_filter_le ..
      _ = 2^J.length := length_derivativePartitions J
      _ ≤ 2^b := Nat.pow_le_pow_right (by decide) hJ
  have hFactor : 0 ≤ C*(∑ j : Fin 3, A [j])*friedrichsDerivativeBlock b w I :=
    mul_nonneg (mul_nonneg hC.le (sum_nonneg fun j _ => hA [j])) (Real.sqrt_nonneg _)
  exact (norm_list_sum_of_uniform_bound (commutatorPartitions J) F hTerm).trans
    ((mul_le_mul_of_nonneg_right (show ((commutatorPartitions J).length:ℝ) ≤ (2:ℝ)^b by exact_mod_cast hCount)
      hFactor).trans_eq (by ring))

set_option maxHeartbeats 12600000 in
theorem exists_friedrichsOuterCommutator_bound (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ J : List (Fin 3), J.length ≤ b →
      let A := friedrichsDerivativeBlock b u
      let Y := friedrichsDerivativeBlock b w
      (∑ i : Fin 3, ∑ I : Fin m → Fin 3, ‖friedrichsOuterCommutator n u w i J (List.ofFn I)‖) ≤
        C*(∑ j ∈ range m, (m.choose (j+1):ℝ)*coordinateWordSum A (j+1)*
          coordinateWordSum Y (m-j)) := by
  obtain ⟨C,hC,hProduct⟩ := exists_soundFriedrichs_derivativeBlock_product
  refine ⟨(2:ℝ)^b*C,by positivity,?_⟩
  intro n m u w hu hw J hJ A Y
  let B := derivativePartitions J
  let F (i : Fin 3) (p : List (Fin 3) × List (Fin 3)) (l k : List (Fin 3)) :=
    soundMollifiedMultiplier n u (axis i) ((p.1++l).map axis)
      (spatialMollifier n (w ((p.2++k++[i]).map axis)))
  let H (i : Fin 3) (p : List (Fin 3) × List (Fin 3)) (I : Fin m → Fin 3) :=
    ((commutatorPartitions (List.ofFn I)).map (fun q => F i p q.1 q.2)).sum
  let D (i : Fin 3) :=
    ∑ j ∈ range m, (m.choose (j+1):ℝ)*coordinateWordSum A (j+1)*
      coordinateWordSum (fun p => Y (p++[i])) (m-(j+1))
  have hD (i : Fin 3) : 0 ≤ D i :=
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => Real.sqrt_nonneg _)) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hWord (i : Fin 3) (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ B) :
      (∑ I : Fin m → Fin 3, ‖H i p I‖) ≤ C*D i := by
    have hLen := derivativePartitions_length hp
    have hTerm (l : List (Fin 3)) (hl : l ≠ []) (k : List (Fin 3)) :
        ‖F i p l k‖ ≤ (C*A l)*Y (k++[i]) := by
      have hNe : p.1++l ≠ [] := by simpa [List.append_eq_nil_iff,hl]
      simpa only [F,List.append_assoc] using hProduct n b hb u w hu hw i l (k++[i])
        p.1 p.2 (hLen.trans_le hJ) hNe
    have h := commutator_coordinateWordSum_le (fun l => C*A l) (fun k => Y (k++[i])) (F i p) m hTerm
    have hCsum (j : ℕ) : coordinateWordSum (fun l => C*A l) j = C*coordinateWordSum A j := by
      unfold coordinateWordSum
      rw [Finset.mul_sum]
    simp only [hCsum] at h
    refine h.trans_eq ?_
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hNormSum (i : Fin 3) (L : List (List (Fin 3) × List (Fin 3))) :
      (∑ I : Fin m → Fin 3, ‖(L.map fun p => H i p I).sum‖) ≤
        (L.map fun p => ∑ I : Fin m → Fin 3, ‖H i p I‖).sum := by
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (Finset.sum_le_sum fun I _ => norm_add_le _ _).trans
        (by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl ih)
  have hForDirection (i : Fin 3) :
      (∑ I : Fin m → Fin 3, ‖friedrichsOuterCommutator n u w i J (List.ofFn I)‖) ≤ ((2:ℝ)^b*C)*D i := by
    have hCount : (B.length:ℝ) ≤ (2:ℝ)^b := by
      exact_mod_cast (length_derivativePartitions J).trans_le (Nat.pow_le_pow_right (by decide) hJ)
    have hUF (L : List (List (Fin 3) × List (Fin 3))) (hL : ∀ p ∈ L, p ∈ B) :
        (L.map fun p => ∑ I : Fin m → Fin 3, ‖H i p I‖).sum ≤ (L.length:ℝ)*(C*D i) := by
      induction L with
      | nil => simp
      | cons p L ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add (hWord i p (hL p (List.mem_cons_self ..)))
          (ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))) |>.trans_eq (add_comm _ _)
    change (∑ I : Fin m → Fin 3, ‖(B.map fun p => H i p I).sum‖) ≤ _
    exact ((hNormSum i B).trans (hUF B (fun _ h => h))).trans
      ((mul_le_mul_of_nonneg_right hCount (mul_nonneg hC.le (hD i))).trans_eq (by ring))
  apply (Finset.sum_le_sum fun i _ => hForDirection i).trans_eq
  rw [← Finset.mul_sum]
  congr 1
  unfold D
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum,← coordinateWordSum_snoc]
  have hh := Finset.mem_range.mp hj
  rw [show m-(j+1)+1=m-j by omega]


private theorem coordinateWords_totalProduct_le {E : Type*} [NormedAddCommGroup E]
    (a b : List (Fin 3) → ℝ) (F : List (Fin 3) → List (Fin 3) → E) (m : ℕ)
    (hF : ∀ p q, ‖F p q‖ ≤ a p*b q) :
    (∑ I : Fin m → Fin 3, ‖F [] (List.ofFn I)+
      ((commutatorPartitions (List.ofFn I)).map fun p => F p.1 p.2).sum‖) ≤
        ∑ j ∈ range (m+1), (m.choose j:ℝ)*coordinateWordSum a j*coordinateWordSum b (m-j) := by
  have hBase : (∑ I : Fin m → Fin 3, ‖F [] (List.ofFn I)‖) ≤ a [] * coordinateWordSum b m := by
    exact (Finset.sum_le_sum (fun I _ => hF [] (List.ofFn I))).trans_eq
      (by unfold coordinateWordSum; rw [Finset.mul_sum])
  have hComm := commutator_coordinateWordSum_le a b F m (fun p _ q => hF p q)
  refine (Finset.sum_le_sum (fun I _ => norm_add_le (F [] (List.ofFn I)) _)).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add hBase hComm).trans_eq ?_
  have hZero : coordinateWordSum a 0 = a [] := by simp [coordinateWordSum]
  rw [Finset.sum_range_succ']
  simp only [hZero,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  exact add_comm _ _

set_option maxHeartbeats 6600000 in
/-- The fixed Sobolev block of a zeroth order term uses the full
unshifted convolution. This is the product estimate for the
linearized time derivative and its prepared initial value. -/
theorem exists_friedrichsProduct_weighted_bound (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ (B : AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
        (J : List (Fin 3)), J.length ≤ b → ∀ r : ℝ, 0 < r →
      let W (m : ℕ) := seedGevreyWeight r m
      let A := coordinateWordSum (friedrichsDerivativeBlock b u)
      let D := coordinateWordSum (friedrichsDerivativeBlock b w)
      (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3,
        ‖((derivativePartitions (J++List.ofFn I)).map (fun p =>
          friedrichsBilinearProduct n B u w (p.1.map axis) (p.2.map axis))).sum‖) ≤
        C*‖B‖*(∑ m ∈ range (N+1), W m*A m)*(∑ m ∈ range (N+1), W m*D m) := by
  obtain ⟨C,hC,hProd⟩ := exists_friedrichsBilinear_derivativeBlock_bound
  refine ⟨(2:ℝ)^b*C,by positivity,?_⟩
  intro n N u w hu hw B J hJ r hr W A D
  let L := derivativePartitions J
  let a (l : List (Fin 3)) := C*‖B‖*friedrichsDerivativeBlock b u l
  let d := friedrichsDerivativeBlock b w
  let G (p : List (Fin 3) × List (Fin 3)) (l k : List (Fin 3)) :=
    friedrichsBilinearProduct n B u w ((p.1++l).map axis) ((p.2++k).map axis)
  let F (p : List (Fin 3) × List (Fin 3)) (m : ℕ) (I : Fin m → Fin 3) :=
    ((derivativePartitions (List.ofFn I)).map (fun q => G p q.1 q.2)).sum
  let P (p : List (Fin 3) × List (Fin 3)) :=
    ∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, ‖F p m I‖
  let E := (C*‖B‖)*(∑ m ∈ range (N+1), W m*A m)*(∑ m ∈ range (N+1), W m*D m)
  have hW (m : ℕ) : 0 ≤ W m := (OpenAIWord.weight_pos hr m).le
  have ha (l : List (Fin 3)) : 0 ≤ a l := by unfold a friedrichsDerivativeBlock; positivity
  have hd (l : List (Fin 3)) : 0 ≤ d l := Real.sqrt_nonneg _
  have hP (p) (hp : p ∈ L) : P p ≤ E := by
    have hG (l k : List (Fin 3)) : ‖G p l k‖ ≤ a l*d k :=
      hProd n b hb u w hu hw B l k p.1 p.2 ((derivativePartitions_length hp).trans_le hJ)
    have hWord (m : ℕ) := coordinateWords_totalProduct_le a d (G p) m hG
    have hBound (m : ℕ) :
        (∑ I : Fin m → Fin 3, ‖F p m I‖) ≤
          ∑ j ∈ range (m+1), (m.choose j:ℝ)*coordinateWordSum a j*coordinateWordSum d (m-j) := by
      simpa only [F,sum_derivativePartitions_principalTerm] using hWord m
    calc
      _ ≤ ∑ m ∈ range (N+1), ∑ j ∈ range (m+1),
            W m*(m.choose j:ℝ)*coordinateWordSum a j*coordinateWordSum d (m-j) := by
        simpa only [P,Finset.mul_sum,mul_assoc] using
          (Finset.sum_le_sum (s := range (N+1)) fun m _ => mul_le_mul_of_nonneg_left (hBound m) (hW m))
      _ ≤ (∑ m ∈ range (N+1), W m*coordinateWordSum a m)*
            (∑ m ∈ range (N+1), W m*coordinateWordSum d m) :=
        OpenAIWord.unshifted_product_sum r hr N (coordinateWordSum a) (coordinateWordSum d)
          (fun m => Finset.sum_nonneg fun I _ => ha _) (fun m => Finset.sum_nonneg fun I _ => hd _)
      _ = E := by
        have he (m : ℕ) : coordinateWordSum a m = (C*‖B‖)*A m := by
          simp only [coordinateWordSum,a,A,Finset.mul_sum]
        have hLeft : (∑ m ∈ range (N+1), W m*coordinateWordSum a m) =
            (C*‖B‖)*(∑ m ∈ range (N+1), W m*A m) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => by rw [he]; ring)
        rw [hLeft]
  have hSum (L' : List (List (Fin 3) × List (Fin 3))) :
      (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, ‖(L'.map (fun p => F p m I)).sum‖) ≤
        (L'.map P).sum := by
    induction L' with
    | nil => simp
    | cons p L' ih =>
      simp only [List.map_cons,List.sum_cons]
      refine (Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun I _ => norm_add_le (F p m I) _)) (hW m))).trans ?_
      simp only [Finset.sum_add_distrib,mul_add]
      exact add_le_add (show P p ≤ P p from le_rfl) ih
  have hE : 0 ≤ E :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (norm_nonneg B))
      (sum_nonneg fun m _ => mul_nonneg (hW m) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)))
        (sum_nonneg fun m _ => mul_nonneg (hW m) (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  have hL (L' : List (List (Fin 3) × List (Fin 3))) (h : ∀ p ∈ L', p ∈ L) :
      (L'.map P).sum ≤ (L'.length:ℝ)*E := by
    induction L' with
    | nil => simp
    | cons p L' ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add (hP p (h p List.mem_cons_self))
        (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))).trans_eq (add_comm _ _)
  have hLength : (L.length:ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (length_derivativePartitions J).trans_le (Nat.pow_le_pow_right (by decide) hJ)
  simp only [sum_derivativePartitions_append]
  change (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, ‖(L.map (fun p => F p m I)).sum‖) ≤ _
  exact ((hSum L).trans (hL L (fun _ h => h))).trans
    ((mul_le_mul_of_nonneg_right hLength hE).trans_eq (by unfold E; ring))

end ChaplyginBlowup.Seed
