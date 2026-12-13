import ChaplyginBlowup.TimeSobolevMap
import ChaplyginBlowup.Variational

/-! Variational formulation for the displacement with two endpoint conditions.
Use the chosen mass weight and the closed constraint in the Sobolev graph space in time.
The multiplication operators in Lagrangian coordinates retain the signs of the quadratic forms and the coercivity constant. -/

noncomputable section

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def massValue (V : Submodule ℝ (Graph T E)) (M : TimeL2 T E →L[ℝ] TimeL2 T E) :
    V →L[ℝ] TimeL2 T E :=
  M.comp ((WithLp.fstL 2 ℝ (TimeL2 T E) (TimeL2 T E)).comp V.subtypeL)

def massDerivative (V : Submodule ℝ (Graph T E)) (M : TimeL2 T E →L[ℝ] TimeL2 T E) :
    V →L[ℝ] TimeL2 T E :=
  M.comp ((WithLp.sndL 2 ℝ (TimeL2 T E) (TimeL2 T E)).comp V.subtypeL)

omit [CompleteSpace E] in
@[simp] theorem massValue_apply (V : Submodule ℝ (Graph T E))
    (M : TimeL2 T E →L[ℝ] TimeL2 T E) (u : V) :
    massValue V M u = M (u : Graph T E).fst := rfl

omit [CompleteSpace E] in
@[simp] theorem massDerivative_apply (V : Submodule ℝ (Graph T E))
    (M : TimeL2 T E →L[ℝ] TimeL2 T E) (u : V) :
    massDerivative V M u = M (u : Graph T E).snd := rfl

def jacobiForm (V : Submodule ℝ (Graph T E))
    (M K B C : TimeL2 T E →L[ℝ] TimeL2 T E) : V →L[ℝ] V →L[ℝ] ℝ :=
  let U := massValue V M
  let D := massDerivative V M
  let J := innerSL ℝ (E := TimeL2 T E)
  J.bilinearComp D D - J.bilinearComp (K.comp U) U +
    J.bilinearComp (B.comp D) U - J.bilinearComp (C.comp U) U

omit [CompleteSpace E] in
theorem jacobiForm_apply (V : Submodule ℝ (Graph T E))
    (M K B C : TimeL2 T E →L[ℝ] TimeL2 T E) (u v : V) :
    jacobiForm V M K B C u v =
      ⟪massDerivative V M u,massDerivative V M v⟫ -
      ⟪K (massValue V M u),massValue V M v⟫ +
      ⟪B (massDerivative V M u),massValue V M v⟫ -
      ⟪C (massValue V M u),massValue V M v⟫ := by
  simp only [jacobiForm,add_apply,sub_apply,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]

omit [CompleteSpace E] in
theorem jacobiForm_coercive_derivative (V : Submodule ℝ (Graph T E))
    (M K B C : TimeL2 T E →L[ℝ] TimeL2 T E) {a k κ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hK : ∀ u, ⟪K u,u⟫ ≤ k*‖u‖^2)
    (hP : ∀ u : V, ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖)
    (hmargin : κ ≤ 1-k*a^2-‖B‖*a-‖C‖*a^2) (u : V) :
    κ*‖massDerivative V M u‖^2 ≤ jacobiForm V M K B C u u := by
  let d := massDerivative V M u
  let x := massValue V M u
  have hP' : ‖x‖ ≤ a*‖d‖ := hP u
  have hSq : ‖x‖^2 ≤ a^2*‖d‖^2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).2 hP'
  have hK' := (hK x).trans (mul_le_mul_of_nonneg_left hSq hk)
  have hB' : -((‖B‖*a)*‖d‖^2) ≤ ⟪B d,x⟫ := by
    have hb : |⟪B d,x⟫| ≤ (‖B‖*a)*‖d‖^2 := calc
      _ ≤ ‖B d‖*‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B‖*‖d‖)*(a*‖d‖) := mul_le_mul (B.le_opNorm d) hP' (norm_nonneg _)
        (mul_nonneg (norm_nonneg B) (norm_nonneg d))
      _ = _ := by ring
    exact (neg_le_neg hb).trans (neg_abs_le _)
  have hC' : ⟪C x,x⟫ ≤ (‖C‖*a^2)*‖d‖^2 := calc
    _ ≤ |⟪C x,x⟫| := le_abs_self _
    _ ≤ ‖C x‖*‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖C‖*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right (C.le_opNorm x) (norm_nonneg _)
    _ = ‖C‖*‖x‖^2 := by ring
    _ ≤ ‖C‖*(a^2*‖d‖^2) := mul_le_mul_of_nonneg_left hSq (norm_nonneg C)
    _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right hmargin (sq_nonneg ‖d‖)
  rw [jacobiForm_apply]
  change κ*‖d‖^2 ≤ ⟪d,d⟫ - ⟪K x,x⟫ + ⟪B d,x⟫ - ⟪C x,x⟫
  rw [real_inner_self_eq_norm_sq]
  linarith

/-- The two-source variational equation on a closed zero-endpoint subspace.
An ordinary source pairs with the value, and a differentiated source pairs
with the mass-scaled derivative. -/
theorem exists_jacobi_variational_two_sources (hT : 0 < T) (V : Submodule ℝ (Graph T E))
    (hV : V ≤ H10 T) (hVc : IsClosed (V : Set (Graph T E)))
    (M K B C : TimeL2 T E →L[ℝ] TimeL2 T E)
    {a k κ m : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hm : 0 < m)
    (hM : ∀ u, ‖u‖ ≤ m*‖M u‖)
    (hK : ∀ u, ⟪K u,u⟫ ≤ k*‖u‖^2)
    (hP : ∀ u : V, ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖)
    (hmargin : κ ≤ 1-k*a^2-‖B‖*a-‖C‖*a^2) (G₀ G₁ : TimeL2 T E) :
    ∃ u : V, (∀ v : V, jacobiForm V M K B C u v = -⟪G₀,massValue V M v⟫ + ⟪G₁,massDerivative V M v⟫) ∧
      ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖ ∧
      ‖massDerivative V M u‖ ≤ (a*‖G₀‖+‖G₁‖)/κ ∧
      ∀ v : V, (∀ w : V, jacobiForm V M K B C v w = -⟪G₀,massValue V M w⟫ + ⟪G₁,massDerivative V M w⟫) → v = u := by
  let : CompleteSpace V := hVc.completeSpace_coe
  let b := jacobiForm V M K B C
  let ℓ : V →L[ℝ] ℝ := (innerSL ℝ (-G₀)).comp (massValue V M) +
    (innerSL ℝ G₁).comp (massDerivative V M)
  let P := (1+(T/Real.pi)^2)*m^2
  have hPpos : 0 < P := by dsimp only [P]; positivity
  have hbd (u : V) : ‖u‖^2 ≤ P*‖massDerivative V M u‖^2 := by
    let w : Graph T E := u
    have hc : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
    have hp := H10_poincare hT (hV u.property)
    have ht := (sq_le_sq₀ (norm_nonneg w.fst) (mul_nonneg hc (norm_nonneg w.snd))).2 hp
    have hD := (sq_le_sq₀ (norm_nonneg w.snd)
      (mul_nonneg hm.le (norm_nonneg (M w.snd)))).2 (hM w.snd)
    rw [mul_pow] at ht hD
    change ‖w‖^2 ≤ P*‖M w.snd‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    calc
      _ ≤ (T/Real.pi)^2*‖w.snd‖^2 + ‖w.snd‖^2 := add_le_add ht le_rfl
      _ = (1+(T/Real.pi)^2)*‖w.snd‖^2 := by ring
      _ ≤ (1+(T/Real.pi)^2)*(m^2*‖M w.snd‖^2) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := by dsimp only [P]; ring
  have hco (u : V) : κ*‖massDerivative V M u‖^2 ≤ b u u :=
    jacobiForm_coercive_derivative V M K B C ha hk hK hP hmargin u
  have hq : 0 < κ/P := div_pos hκ hPpos
  have hLM (u : V) : (κ/P)*‖u‖^2 ≤ b u u := calc
    _ ≤ (κ/P)*(P*‖massDerivative V M u‖^2) := mul_le_mul_of_nonneg_left (hbd u) hq.le
    _ = κ*‖massDerivative V M u‖^2 := by field_simp [hPpos.ne']
    _ ≤ _ := hco u
  obtain ⟨u,hu,_,huniq⟩ := Variational.lax_milgram b hq hLM ℓ
  have hu' (v : V) : jacobiForm V M K B C u v = -⟪G₀,massValue V M v⟫ + ⟪G₁,massDerivative V M v⟫ := by
    simpa only [b,ℓ,add_apply,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,inner_neg_left] using hu v
  refine ⟨u,hu',hP u,?_,?_⟩
  · let d := ‖massDerivative V M u‖
    by_cases hd : d = 0
    · change d ≤ _
      rw [hd]
      positivity
    have hdd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    have h0 : -⟪G₀,massValue V M u⟫ ≤ ‖G₀‖*(a*d) := calc
      _ ≤ |⟪G₀,massValue V M u⟫| := neg_le_abs _
      _ ≤ ‖G₀‖*‖massValue V M u‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP u) (norm_nonneg _)
    have h1 : ⟪G₁,massDerivative V M u⟫ ≤ ‖G₁‖*d :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have he : κ*d^2 ≤ (a*‖G₀‖+‖G₁‖)*d := calc
      _ ≤ b u u := hco u
      _ = -⟪G₀,massValue V M u⟫ + ⟪G₁,massDerivative V M u⟫ := hu' u
      _ ≤ ‖G₀‖*(a*d) + ‖G₁‖*d := add_le_add h0 h1
      _ = _ := by ring
    have hh : (κ*d)*d ≤ (a*‖G₀‖+‖G₁‖)*d := by simpa only [pow_two,mul_assoc] using he
    have hf := (mul_le_mul_iff_left₀ hdd).1 hh
    exact (le_div_iff₀ hκ).2 (by simpa only [mul_comm κ d] using hf)
  · intro v hv
    apply huniq v
    intro w
    simpa only [b,ℓ,add_apply,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,inner_neg_left] using hv w

/-- Existence for the variational equation on a closed zero-endpoint subspace.
The two estimates use the original derivative norm rather than the graph norm. -/
theorem exists_jacobi_variational (hT : 0 < T) (V : Submodule ℝ (Graph T E))
    (hV : V ≤ H10 T) (hVc : IsClosed (V : Set (Graph T E)))
    (M K B C : TimeL2 T E →L[ℝ] TimeL2 T E)
    {a k κ m : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hm : 0 < m)
    (hM : ∀ u, ‖u‖ ≤ m*‖M u‖)
    (hK : ∀ u, ⟪K u,u⟫ ≤ k*‖u‖^2)
    (hP : ∀ u : V, ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖)
    (hmargin : κ ≤ 1-k*a^2-‖B‖*a-‖C‖*a^2) (G : TimeL2 T E) :
    ∃ u : V, (∀ v : V, jacobiForm V M K B C u v = -⟪G,massValue V M v⟫) ∧
      ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖ ∧
      ‖massDerivative V M u‖ ≤ (a/κ)*‖G‖ ∧
      ∀ v : V, (∀ w : V, jacobiForm V M K B C v w = -⟪G,massValue V M w⟫) → v = u := by
  obtain ⟨u, hu, hp, hd, huniq⟩ :=
    exists_jacobi_variational_two_sources hT V hV hVc M K B C ha hk hκ hm hM hK hP hmargin G 0
  refine ⟨u, ?_, hp, ?_, ?_⟩
  · simpa only [inner_zero_left, add_zero] using hu
  · simpa only [norm_zero, add_zero, div_mul_eq_mul_div] using hd
  · intro v hv
    apply huniq v
    simpa only [inner_zero_left, add_zero] using hv

variable {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The constraint acts on the Lagrangian displacement, the first graph
coordinate. Its kernel is intersected with the two-zero-endpoint space. -/
def constrainedH10 (Q : TimeL2 T E →L[ℝ] Y) : Submodule ℝ (Graph T E) :=
  H10 T ⊓ (Q.comp (WithLp.fstL 2 ℝ (TimeL2 T E) (TimeL2 T E))).ker

omit [CompleteSpace E] in
theorem mem_constrainedH10 (Q : TimeL2 T E →L[ℝ] Y) (u : Graph T E) :
    u ∈ constrainedH10 Q ↔ u ∈ H10 T ∧ Q u.fst = 0 :=
  Iff.rfl

omit [CompleteSpace E] in
theorem isClosed_constrainedH10 (Q : TimeL2 T E →L[ℝ] Y) :
    IsClosed (constrainedH10 Q : Set (Graph T E)) :=
  (testGraph (E := E) T).range.isClosed_topologicalClosure.inter
    (Q.comp (WithLp.fstL 2 ℝ (TimeL2 T E) (TimeL2 T E))).isClosed_ker

/-- The mass comparison and the constraint suffice to assemble the variational
inverse, with the manuscript's coefficient for the derivative estimate. -/
theorem exists_jacobi_with_mass_comparison (hT : 0 < T)
    (A : E →L[ℝ] F) (Q : TimeL2 T E →L[ℝ] Y)
    (M K B C : TimeL2 T E →L[ℝ] TimeL2 T E)
    {r k κ m : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hκ : 0 < κ) (hm : 0 < m)
    (hM : ∀ u, ‖u‖ ≤ m*‖M u‖)
    (hlo : ∀ u, ‖A.compLpL 2 (timeMeasure T) u‖ ≤ ‖M u‖)
    (hhi : ∀ u, ‖M u‖ ≤ r*‖A.compLpL 2 (timeMeasure T) u‖)
    (hK : ∀ u, ⟪K u,u⟫ ≤ k*‖u‖^2) (G : TimeL2 T E) :
    let a := (T/Real.pi)*r
    let V := constrainedH10 Q
    κ ≤ 1-k*a^2-‖B‖*a-‖C‖*a^2 →
    ∃ u : V, (∀ v : V, jacobiForm V M K B C u v = -⟪G,massValue V M v⟫) ∧
      ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖ ∧
      ‖massDerivative V M u‖ ≤ (a/κ)*‖G‖ ∧
      ∀ v : V, (∀ w : V, jacobiForm V M K B C v w = -⟪G,massValue V M w⟫) → v = u := by
  intro a V hmargin
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) hr
  have hV : V ≤ H10 T := inf_le_left
  have hP (u : V) : ‖massValue V M u‖ ≤ a*‖massDerivative V M u‖ :=
    H10_mass_poincare hT A M hr hlo hhi (hV u.property)
  exact exists_jacobi_variational hT V hV (isClosed_constrainedH10 Q) M K B C
    ha hk hκ hm hM hK hP hmargin G

end ChaplyginBlowup.TimeSobolev
