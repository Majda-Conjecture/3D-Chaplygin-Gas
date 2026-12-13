import ChaplyginBlowup.NewtonCarlemanOrderNorm

/-! The seed's manuscript bound at order b+m has one factorial square.
At the polynomial frequency cutoff it pays the coupled Newton norm with
exponent 2, independent of Mach, the cutoff order and the profile exponent. -/
noncomputable section
open scoped ENNReal
namespace ChaplyginBlowup.Newton

/-- Combine the order lifts when the frequency and the Carleman exponent
absorb the coefficient radius and the order-dependent exponential loss. -/
theorem carleman_budget_of_separated_orders
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, NormedSpace ℝ (U m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
    (P : ∀ m, U m →L[ℝ] E) (Q : ∀ m, V m →L[ℝ] F) (x : E) (y : F)
    {X G freq Ader : ℝ} (hx : 0 ≤ X) (hf : 1 ≤ freq) (hg : 1 ≤ G) (hlog : Real.log freq ≤ G)
    (hAder : Ader ≤ G)
    (k N : ℕ) (gate : X^k ≤ freq)
    (orders : ∀ m : ℕ, ∃ (u : U m) (v : V m), P m u = x ∧ Q m v = y ∧
      ‖u‖+freq^N*‖v‖ ≤ X^(k*(m+1))*(m.factorial:ℝ)^2*Real.exp (Ader*(m:ℝ)^16)) :
    carlemanOrderNorm G freq P x+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q y ≤
      ENNReal.ofReal (Real.exp (2*G)) := by
  let A := X^k
  let s := freq^N
  have hA : 0 ≤ A := pow_nonneg hx _
  have hp := zero_lt_one.trans_le hf
  have hs : 0 < s := pow_pos hp _
  have pay (m : ℕ) : X^(k*(m+1))*(m.factorial:ℝ)^2*Real.exp (Ader*(m:ℝ)^16) ≤
      A*DerivativeWeight.weight m G freq := by
    have power := pow_le_pow_left₀ hA gate m
    have extra : Real.exp (Ader*(m:ℝ)^16) ≤ Real.exp (G*(m:ℝ)^16) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAder (by positivity))
    calc
      _ = A*(A^m*(m.factorial:ℝ)^2*Real.exp (Ader*(m:ℝ)^16)) := by
        rw [pow_mul,pow_succ]
        dsimp only [A]
        ring
      _ ≤ A*DerivativeWeight.weight m G freq := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right power (sq_nonneg _)) extra
          (Real.exp_nonneg _) (mul_nonneg (pow_nonneg hp.le _) (sq_nonneg _))) hA
  have xpay : carlemanOrderNorm G freq P x ≤ ENNReal.ofReal A := by
    apply (carlemanNorm_le_iff hp).mpr
    intro m
    obtain ⟨u,v,pu,_,size⟩ := orders m
    apply le_trans (iInf_le (fun w : {w : U m // P m w=x} => ENNReal.ofReal ‖w.val‖) ⟨u,pu⟩)
    rw [← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (mul_nonneg hs.le (norm_nonneg v))).trans (size.trans (pay m)))
  have ypay : carlemanOrderNorm G freq Q y ≤ ENNReal.ofReal (A/s) := by
    apply (carlemanNorm_le_iff hp).mpr
    intro m
    obtain ⟨u,v,_,qv,size⟩ := orders m
    apply le_trans (iInf_le (fun w : {w : V m // Q m w=y} => ENNReal.ofReal ‖w.val‖) ⟨v,qv⟩)
    rw [← ENNReal.ofReal_mul (div_nonneg hA hs.le)]
    apply ENNReal.ofReal_le_ofReal
    have sv : s*‖v‖ ≤ A*DerivativeWeight.weight m G freq := (le_add_of_nonneg_left (norm_nonneg u)).trans (size.trans (pay m))
    calc
      _ ≤ (A*DerivativeWeight.weight m G freq)/s := (le_div_iff₀ hs).mpr (by rwa [mul_comm])
      _ = _ := by ring
  have cap : A ≤ Real.exp G := gate.trans ((Real.log_le_iff_le_exp hp).mp hlog)
  have two : (2:ℝ) ≤ Real.exp G := (by linarith only [Real.add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hg)
  have scaled : ENNReal.ofReal s*carlemanOrderNorm G freq Q y ≤ ENNReal.ofReal s*ENNReal.ofReal (A/s) := by gcongr
  apply (add_le_add xpay scaled).trans
  have cancel : s*(A/s) = A := by field_simp
  rw [← ENNReal.ofReal_mul hs.le,cancel,← ENNReal.ofReal_add hA hA]
  apply ENNReal.ofReal_le_ofReal
  rw [two_mul,Real.exp_add,← two_mul]
  exact mul_le_mul two cap hA (Real.exp_nonneg _)

/-- The same estimate when the source lifts are already normalized by
the power of the frequency prescribed for the physical remainder. -/
theorem carleman_budget_of_normalized_orders
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, NormedSpace ℝ (U m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
    (P : ∀ m, U m →L[ℝ] E) (Q : ∀ m, V m →L[ℝ] F) (x : E) (y : F)
    {X G freq Ader : ℝ} (hx : 0 ≤ X) (hf : 1 ≤ freq) (hg : 1 ≤ G) (hlog : Real.log freq ≤ G)
    (hAder : Ader ≤ G) (k N : ℕ) (gate : X^k ≤ freq)
    (u : ∀ m, U m) (v : ∀ m, V m) (hu : ∀ m, P m (u m) = x)
    (hv : ∀ m, (freq⁻¹)^N • Q m (v m) = y)
    (cost : ∀ m, ‖u m‖+‖v m‖ ≤ X^(k*(m+1))*(m.factorial:ℝ)^2*Real.exp (Ader*(m:ℝ)^16)) :
    carlemanOrderNorm G freq P x+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q y ≤
      ENNReal.ofReal (Real.exp (2*G)) := by
  have hp := zero_lt_one.trans_le hf
  apply carleman_budget_of_separated_orders P Q x y hx hf hg hlog hAder k N gate
  intro m
  refine ⟨u m,(freq⁻¹)^N • v m,hu m,((Q m).map_smul _ _).trans (hv m),?_⟩
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) N),
    ← mul_assoc,inv_pow,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le N)),
    mul_inv_cancel₀ (pow_ne_zero N hp.ne'),one_mul] using cost m

theorem seed_carleman_budget_of_separated_orders
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, NormedSpace ℝ (U m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
    (P : ∀ m, U m →L[ℝ] E) (Q : ∀ m, V m →L[ℝ] F) (x : E) (y : F)
    {X G freq : ℝ} (hx : 0 ≤ X) (hf : 1 ≤ freq) (hg : 1 ≤ G) (hlog : Real.log freq ≤ G)
    (k N : ℕ) (gate : X^k ≤ freq)
    (orders : ∀ m : ℕ, ∃ (u : U m) (v : V m), P m u = x ∧ Q m v = y ∧
      ‖u‖+freq^N*‖v‖ ≤ X^(k*(m+1))*(m.factorial:ℝ)^2) :
    carlemanOrderNorm G freq P x+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q y ≤
      ENNReal.ofReal (Real.exp (2*G)) := by
  apply carleman_budget_of_separated_orders P Q x y hx hf hg hlog (zero_le_one.trans hg) k N gate
  simpa only [zero_mul,Real.exp_zero,mul_one] using orders

end ChaplyginBlowup.Newton
