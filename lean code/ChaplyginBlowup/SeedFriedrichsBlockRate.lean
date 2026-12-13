import ChaplyginBlowup.SeedFriedrichsBlockTerms

/-! Exact differentiation of one fixed Sobolev block of the
Friedrichs solution. Only the outer commutator uses the radius loss. -/

noncomputable section

open Finset InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 900000 in
theorem exists_friedrichs_blockEnergy_of_terms (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (u : List Space → L²) (W : ℝ → List Space → L²)
      (t : ℝ) (F : Fin 3 → List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (W t l) (W t (e::l))) →
      (∀ l, HasDerivAt (fun s => ‖W s l‖^2) (2*∑ i : Fin 3,
        let B := soundMollifiedMultiplier n u (axis i)
        let V (j : List Space) := spatialMollifier n (W t (j++[axis i]))
        ⟪spatialMollifier n (W t l),B [] (V l)+spatialWeakCommutator B V l+F i l⟫) t) →
      ∀ I : List (Fin 3),
      let E (s : ℝ) := soundCoordinateEnergy b (fun l => W s (l++I.map axis))
      let A := friedrichsDerivativeBlock b u
      let S := ∑ i : Fin 3, A [i]
      let R := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
        (‖friedrichsOuterCommutator n u (W t) i (List.ofFn J) I‖+
          ‖F i ((List.ofFn J++I).map axis)‖)
      ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ 2*(C*S)*E t+2*R*Real.sqrt (E t) := by
  obtain ⟨C₀,h₀,hSup⟩ := exists_soundMollifiedField_bound_of_coordinateEnergy
  obtain ⟨C₁,h₁,hInner⟩ := exists_friedrichsInnerCommutator_bound b hb
  let N : ℝ := ∑ j ∈ range (b+1), ∑ _ : Fin j → Fin 3, (1:ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  let C := 9*C₀+3*N*C₁
  have hC : 0 < C := add_pos_of_pos_of_nonneg (mul_pos (by norm_num) h₀)
    (mul_nonneg (mul_nonneg (by norm_num) hN) h₁.le)
  refine ⟨C,hC,?_⟩
  intro n u W t F hu hw hD I E A S R
  let v := W t
  let z := friedrichsDerivativeBlock b v I
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hSq : z^2 = E t :=
    Real.sq_sqrt (soundCoordinateEnergy_nonneg b (fun l => W t (l++I.map axis)))
  have hSup' (i : Fin 3) (x : Space) : ‖soundMollifiedField n u [axis i] x‖ ≤ C₀*S := by
    let u₁ (l : List Space) := u (l ++ [axis i])
    have hU (l : List Space) (e : Space) : IsSpatialWeakDerivative e (u₁ l) (u₁ (e::l)) :=
      hu (l++[axis i]) e
    have he := hSup n b u₁ hU [] (by change 2 ≤ b; omega) x
    have hA : A [i] ≤ S :=
      Finset.single_le_sum (f := fun k : Fin 3 => A [k])
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
    exact (show ‖soundMollifiedField n u [axis i] x‖ ≤ C₀*A [i] from by
      simpa only [u₁,A,friedrichsDerivativeBlock,soundMollifiedField,
        List.map_nil,List.nil_append,List.map_cons] using he).trans
      (mul_le_mul_of_nonneg_left hA h₀.le)
  let w (J : List (Fin 3)) := (J++I).map axis
  let Z (J : List (Fin 3)) := spatialMollifier n (v (w J))
  let O (i : Fin 3) (J : List (Fin 3)) :=
    ‖friedrichsOuterCommutator n u v i J I‖+‖F i (w J)‖
  let B (i : Fin 3) := soundMollifiedMultiplier n u (axis i)
  let V (i : Fin 3) (l : List Space) := spatialMollifier n (v (l++[axis i]))
  let P (i : Fin 3) (J : List (Fin 3)) :=
    ⟪Z J,B i [] (V i (w J))+spatialWeakCommutator (B i) (V i) (w J)+F i (w J)⟫
  have hTerm (i : Fin 3) (J : List (Fin 3)) (hJ : J.length ≤ b) :
      P i J ≤ 3*(C₀*S)*‖v (w J)‖^2+(C₁*S)*z^2+z*O i J := by
    have hm : ‖Z J‖ ≤ ‖v (w J)‖ := spatialMollifier_norm_apply_le n (v (w J))
    have hz₂ : ‖Z J‖ ≤ z := hm.trans (by
      simpa only [z,friedrichsDerivativeBlock,w,List.map_append] using
        coordinateJet_norm_le_sqrt_energy (m := b) (fun l => v (l++I.map axis)) J hJ)
    have hMain := soundMollifiedMultiplier_principal_inner_le n u hu i v hw (w J)
      (mul_nonneg h₀.le hS) hSup'
    have hMain' := hMain.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (Z J)) hm 2) (mul_nonneg (by norm_num) (mul_nonneg h₀.le hS)))
    have hIn := hInner n u v hu hw i J I hJ
    have hB : ⟪Z J,friedrichsInnerCommutator n u v i J I⟫ ≤ (C₁*S)*z^2 :=
      ((real_inner_le_norm _ _).trans
        (mul_le_mul hz₂ hIn (norm_nonneg _) hz)).trans_eq (by ring)
    have hOut : ⟪Z J,friedrichsOuterCommutator n u v i J I⟫ ≤
        z*‖friedrichsOuterCommutator n u v i J I‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz₂ (norm_nonneg _))
    have hLow : ⟪Z J,F i (w J)⟫ ≤ z*‖F i (w J)‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz₂ (norm_nonneg _))
    have he := soundFriedrichs_commutator_split n u v i J I
    dsimp only at he
    change spatialWeakCommutator (B i) (V i) (w J) =
      friedrichsInnerCommutator n u v i J I+friedrichsOuterCommutator n u v i J I at he
    unfold P
    rw [he,inner_add_right,inner_add_right,inner_add_right]
    exact (add_le_add (add_le_add hMain' (add_le_add hB hOut)) hLow).trans_eq
      (by unfold O; ring)
  let d := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, 2*∑ i : Fin 3, P i (List.ofFn J)
  refine ⟨d,?_,?_⟩
  · apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro J _
    simpa only [w,P,Z,v,B,V,E,soundCoordinateEnergy,List.map_append] using
      hD (w (List.ofFn J))
  have hSum :
      (∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, 2*∑ i : Fin 3,
        (3*(C₀*S)*‖v (w (List.ofFn J))‖^2+(C₁*S)*z^2+z*O i (List.ofFn J))) =
        2*(C*S)*E t+2*R*Real.sqrt (E t) := by
    have hInnerSum (J : List (Fin 3)) :
        (∑ i : Fin 3, (3*(C₀*S)*‖v (w J)‖^2+(C₁*S)*z^2+z*O i J)) =
          (9*C₀*S)*‖v (w J)‖^2+(3*C₁*S)*z^2+z*(∑ i : Fin 3, O i J) := by
      simp only [Fin.sum_univ_three]
      ring
    have hMain : (∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ‖v (w (List.ofFn J))‖^2) = E t := by
      simp only [E,soundCoordinateEnergy,v,w,List.map_append]
    have hBase : (∑ j ∈ range (b+1), ∑ _ : Fin j → Fin 3, (3*C₁*S)*z^2) =
        N*((3*C₁*S)*z^2) := by simp only [N,Finset.sum_mul,one_mul]
    have hRest : (∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
        O i (List.ofFn J)) = R := rfl
    calc
      _ = ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3,
          2*((9*C₀*S)*‖v (w (List.ofFn J))‖^2+(3*C₁*S)*z^2+
            z*(∑ i : Fin 3, O i (List.ofFn J))) := by
        exact sum_congr rfl fun j _ => sum_congr rfl fun J _ => congrArg (2*·) (hInnerSum (List.ofFn J))
      _ = 2*((9*C₀*S)*(∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ‖v (w (List.ofFn J))‖^2)+
          (∑ j ∈ range (b+1), ∑ _ : Fin j → Fin 3, (3*C₁*S)*z^2)+
          z*(∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3, O i (List.ofFn J))) := by
        simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
      _ = _ := by
        rw [hMain,hBase,hRest,hSq]
        change _ = 2*(C*S)*E t+2*R*z
        unfold C
        ring
  apply le_trans ?_ hSum.le
  unfold d
  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun J _ => ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Finset.sum_le_sum
  exact fun i _ => hTerm i (List.ofFn J) (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp (mem_range.mp hj))

set_option maxHeartbeats 900000 in
theorem exists_soundFriedrichs_block_energyRate (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (U : ℝ → List Space → L²) (t : ℝ),
      (∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) →
      (∀ l, HasDerivAt (fun s => U s l)
        (spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (U t []))) t) →
      ∀ I : List (Fin 3),
      let E (s : ℝ) := soundCoordinateEnergy b (fun l => U s (l++I.map axis))
      let A := friedrichsDerivativeBlock b (U t)
      let S := ∑ i : Fin 3, A [i]
      let R := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
        ‖friedrichsOuterCommutator n (U t) (U t) i (List.ofFn J) I‖
      ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ 2*(C*S)*E t+2*R*Real.sqrt (E t) := by
  obtain ⟨C,hC,hRate⟩ := exists_friedrichs_blockEnergy_of_terms b hb
  refine ⟨C,hC,?_⟩
  intro n U t hu hU I E A S R
  have hD (l : List Space) : HasDerivAt (fun s => ‖U s l‖^2) (2*∑ i : Fin 3,
      ⟪spatialMollifier n (U t l),differentiatedFriedrichsDirection n i (U t) l⟫) t :=
    soundFriedrichs_hasDerivAt_spatialEnergy hu hU l
  obtain ⟨d,hd,hBound⟩ := hRate n (U t) U t (fun _ _ => 0) hu hu
    (fun l => by simpa only [add_zero,differentiatedFriedrichsDirection] using hD l) I
  refine ⟨d,hd,?_⟩
  simpa only [norm_zero,add_zero] using hBound

end ChaplyginBlowup.Seed
