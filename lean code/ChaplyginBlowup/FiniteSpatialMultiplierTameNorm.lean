import ChaplyginBlowup.WeakMultiplierTameNorm

/-! Tame bounds for actual multiplier families identified only through the
finite order being estimated. No all-order coefficient caps are required. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- An operator with the actual multiplication action is the usual spatial
L² multiplier. The identification does not require higher derivatives. -/
theorem spatialMultiplier_eq_of_ae_action {Q : Space → L →L[ℝ] L}
    (hQ : MemLp Q ∞ (volume : Measure Space))
    (M : HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L)
    (hM : ∀ u : HilbertSpatialL2 L,
      (M u : Space → L) =ᵐ[volume] fun x => Q x (u x)) :
    M = spatialCoefficientL2 hQ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [hM u,spatialCoefficientL2_ae hQ u] with x hx hy
  exact hx.trans hy.symm

/-- A pointwise coefficient cap bounds any operator representing the same
actual multiplication action. -/
theorem spatialMultiplier_norm_le_of_ae_action {Q : Space → L →L[ℝ] L}
    (hQ : MemLp Q ∞ (volume : Measure Space))
    (M : HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L)
    (hM : ∀ u : HilbertSpatialL2 L,
      (M u : Space → L) =ᵐ[volume] fun x => Q x (u x))
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᵐ x ∂(volume : Measure Space), ‖Q x‖ ≤ C) :
    ‖M‖ ≤ C := by
  rw [spatialMultiplier_eq_of_ae_action hQ M hM]
  exact spatialCoefficientL2_norm_le hQ hC hBound

variable [CompleteSpace L]

set_option maxHeartbeats 12000000 in
/-- The actual coefficient commutator uses only derivatives through the
word length and field derivatives one order lower. The static coefficient
part contributes through its finite operator norm bounds. -/
theorem exists_tame_finiteSpatialMultiplier_commutator_norm {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ L) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m →
    ∀ {Q Q₀ : Space → L →L[ℝ] L}, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ Q₀ →
    ∀ (M M₀ : List Space → HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L),
    (∀ l : List Space, l.length ≤ m → ∀ u : HilbertSpatialL2 L,
      (M l u : Space → L) =ᵐ[volume] fun x => orderedDerivative l Q x (u x)) →
    (∀ l : List Space, l.length ≤ m → ∀ u : HilbertSpatialL2 L,
      (M₀ l u : Space → L) =ᵐ[volume] fun x => orderedDerivative l Q₀ x (u x)) →
    ∀ U : List Space → HilbertSpatialL2 L,
    HasSpatialWeakDerivativesTo (m-1) U →
    let a (l : List Space) := orderedDerivative l (fun x => hilbertOperatorEntries B (Q x-Q₀ x))
    (∀ l : List Space, l.length ≤ m → MemLp (a l) 2 (volume : Measure Space)) →
    ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
    (∀ l : List (Fin 3), l.length ≤ b → lpNorm (a (l.map axis)) 2 volume ≤ A₀) →
    (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
    (∀ l : List (Fin 3), l.length ≤ m → lpNorm (a (l.map axis)) 2 volume ≤ A₁) →
    (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
    ∀ {D : ℝ}, 0 ≤ D →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → ‖M₀ (l.map axis)‖ ≤ D) →
    ‖spatialWeakCommutator M U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁))+(2:ℝ)^m*D*U₁ := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_spatialMultiplier_commutator_norm
    (K := EuclideanSpace ℝ (ι × ι)) (L := L)
  refine ⟨C,hC,?_⟩
  intro I b m hb hbm Q Q₀ hQ hQ₀ M M₀ hM hM₀ U hU a hMem A₀ U₀ A₁ U₁ hA₀ hU₀
    hAlow hUlow hAhigh hUhigh D hD hD₀
  let Q₁ (x : Space) := Q x-Q₀ x
  have hQ₁ : ContDiff ℝ ∞ Q₁ := hQ.sub hQ₀
  let F (x : Space) := hilbertOperatorEntries B (Q₁ x)
  have hF : ContDiff ℝ ∞ F := (hilbertOperatorEntries B).contDiff.comp hQ₁
  have hDerivative (l : List Space) (x : Space) :
      orderedDerivative l Q₁ x = orderedDerivative l Q x-orderedDerivative l Q₀ x :=
    orderedDerivative_sub isOpen_univ l hQ.contDiffOn hQ₀.contDiffOn (mem_univ x)
  let M₁ := M-M₀
  have hSplit : M = M₁+M₀ := by simp only [M₁,sub_add_cancel]
  obtain ⟨A,hA,hRep⟩ := exists_weakSpatialJets_of_smooth hF m hMem
  have hsmooth (l : List Space) : ContDiff ℝ ∞ (a l) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hF.contDiffOn)
  have hMax (j : ℕ) (hj : j ≤ m) {N : ℝ}
      (h : ∀ l : List (Fin 3), l.length = j → lpNorm (a (l.map axis)) 2 volume ≤ N) :
      spatialWordMaximum A j ≤ N := by
    unfold spatialWordMaximum
    apply Finset.sup'_le
    intro w _
    let l := (List.ofFn w).map axis
    have hl : l.length ≤ m := by simpa only [l,List.length_map,List.length_ofFn] using hj
    change ‖A l‖ ≤ N
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep l hl),toReal_eLpNorm (hMem l hl).1]
    exact h (List.ofFn w) List.length_ofFn
  have hV : 0 ≤ U₁ := (spatialWordMaximum_nonneg U 0).trans (hUhigh 0 (Nat.zero_le _))
  have hFixed := norm_spatialWeakCommutator_le_of_operatorBound M₀ U I hD hV hD₀
    (fun j hj => hUhigh j (Nat.le_sub_one_of_lt hj))
  have hVarying : ‖spatialWeakCommutator M₁ U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁)) := by
    apply hTame I b hb hbm a A U hsmooth (fun _ _ _ => rfl) hRep hA hU hA₀ hU₀
      (fun j hj => hMax j (hj.trans hbm.le) (fun l hl => hAlow l (hl.symm ▸ hj))) hUlow
      (fun j hj => hMax j hj (fun l hl => hAhigh l (hl.symm ▸ hj))) hUhigh (hilbertMatrixAction B) M₁
    intro l _ hl u
    change ((M l u-M₀ l u : HilbertSpatialL2 L) : Space → L) =ᵐ[volume] _
    filter_upwards [hM l hl u,hM₀ l hl u,Lp.coeFn_sub (M l u) (M₀ l u)] with x hx hy hSub
    have hEntry := orderedDerivative_hilbertOperatorEntries_on B isOpen_univ l
      hQ₁.contDiffOn (mem_univ x)
    change a l x = hilbertOperatorEntries B (orderedDerivative l Q₁ x) at hEntry
    rw [hSub,Pi.sub_apply,hx,hy,hEntry,hilbertMatrixAction_entries_apply,hDerivative,sub_apply]
  rw [hSplit,spatialWeakCommutator_add_coefficient]
  exact (norm_add_le _ _).trans (add_le_add hVarying hFixed)

end ChaplyginBlowup
