import ChaplyginBlowup.HilbertOperatorEntries
import ChaplyginBlowup.SpatialWeakOrderLimit
import ChaplyginBlowup.WeakSobolevCommutatorSum
import ChaplyginBlowup.SpatialL2ListSum
import ChaplyginBlowup.OrderedSpatialCoefficient

/-! Apply the counted weak Sobolev bound directly to the commutator of
an actual spatial multiplier. A fixed bounded coefficient contributes
through its uniform derivative bounds and need not be square integrable. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

omit [CompleteSpace L] in
theorem spatialWeakCommutator_add_coefficient
    (A B : List Space → HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L)
    (U : List Space → HilbertSpatialL2 L) (l : List Space) :
    spatialWeakCommutator (A+B) U l = spatialWeakCommutator A U l+spatialWeakCommutator B U l := by
  unfold spatialWeakCommutator
  induction commutatorPartitions l with
  | nil => simp
  | cons p s ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,add_apply] at ih ⊢
    rw [ih]
    abel

set_option maxHeartbeats 4500000 in
theorem norm_spatialWeakCommutator_le_of_operatorBound
    (M : List Space → HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L)
    (U : List Space → HilbertSpatialL2 L) (I : List (Fin 3)) {D V : ℝ} (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hM : ∀ l : List (Fin 3), l ≠ [] → l.length ≤ I.length → ‖M (l.map axis)‖ ≤ D)
    (hU : ∀ j < I.length, spatialWordMaximum U j ≤ V) :
    ‖spatialWeakCommutator M U (I.map axis)‖ ≤ (2:ℝ)^I.length*D*V := by
  let F (p : List (Fin 3) × List (Fin 3)) := M (p.1.map axis) (U (p.2.map axis))
  have hPt (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ commutatorPartitions I) : ‖F p‖ ≤ D*V := by
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    have hNe : p.1 ≠ [] := by
      intro h
      have he := (List.mem_filter.mp hp).2
      simp [h] at he
    have hNorm : ‖U (p.2.map axis)‖ ≤ V := by
      have h := norm_weakWord_le_maximum U p.2.get
      rw [List.ofFn_get] at h
      exact h.trans (hU _ (commutatorPartitions_right_length hp))
    exact ((M (p.1.map axis)).le_opNorm _).trans
      (mul_le_mul (hM p.1 hNe (by omega)) hNorm (norm_nonneg _) hD)
  have hSum (s : List (List (Fin 3) × List (Fin 3)))
      (hs : ∀ p ∈ s, ‖F p‖ ≤ D*V) : ‖(s.map F).sum‖ ≤ (s.length:ℝ)*(D*V) := by
    induction s with
    | nil => simp
    | cons p s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      calc
        _ ≤ ‖F p‖+‖(s.map F).sum‖ := norm_add_le _ _
        _ ≤ D*V+(s.length:ℝ)*(D*V) :=
          add_le_add (hs p List.mem_cons_self) (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
        _ = _ := by ring
  have hLen : ((commutatorPartitions I).length:ℝ) ≤ (2:ℝ)^I.length := by
    exact_mod_cast (show (commutatorPartitions I).length ≤ 2^I.length by
      rw [← derivativePartitions_card I]
      exact List.length_filter_le ..)
  unfold spatialWeakCommutator
  rw [commutatorPartitions_map,List.map_map]
  change ‖((commutatorPartitions I).map F).sum‖ ≤ _
  exact (hSum (commutatorPartitions I) hPt).trans
    ((mul_le_mul_of_nonneg_right hLen (mul_nonneg hD hV)).trans_eq (mul_assoc _ _ _).symm)

set_option maxHeartbeats 12500000 in
theorem exists_tame_spatialMultiplier_commutator_norm :
    ∃ C : ℝ, 0 < C ∧
    ∀ (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m →
    ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
      (U : List Space → HilbertSpatialL2 L),
    (∀ l, ContDiff ℝ ∞ (a l)) →
    (∀ l i x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
    (∀ l, l.length ≤ m → (A l : Space → K) =ᵐ[volume] a l) →
    HasSpatialWeakDerivativesTo m A →
    HasSpatialWeakDerivativesTo (m-1) U →
    ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
    (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
    (∀ k ≤ m, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
    ∀ (P : K →L[ℝ] L →L[ℝ] L) (M : List Space → HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L),
    (∀ l, l ≠ [] → l.length ≤ m → ∀ u : HilbertSpatialL2 L,
      (M l u : Space → L) =ᵐ[volume] fun x => P (a l x) (u x)) →
    ‖spatialWeakCommutator M U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖P‖*max (A₁*U₀) (A₀*U₁)) := by
  obtain ⟨C,hC,hTame⟩ := exists_multiplierCommutator_wordSum_bound (K := K) (L := L) (E := L)
  refine ⟨C,hC,?_⟩
  intro I b m hb hbm a A U ha hd hRep hA hU A₀ U₀ A₁ U₁ hA₀ hU₀ hAlow hUlow hAhigh hUhigh P M hM
  have hBound := hTame a A U ha hd I b hb hbm hRep (fun l h e => hA l e h)
    (fun l h e => hU l e h) hA₀ hU₀ hAlow hUlow hAhigh hUhigh P
  let F (w : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (a (w.1.map axis) x) (U (w.2.map axis) x)
  have he : (spatialWeakCommutator M U (I.map axis) : Space → L) =ᵐ[volume]
      ((commutatorPartitions I).map F).sum := by
    unfold spatialWeakCommutator
    rw [commutatorPartitions_map,List.map_map]
    apply spatialL2_coe_listSum
    intro p hp
    have hn : p.1.map axis ≠ [] := by
      intro he
      have hp' := (List.mem_filter.mp hp).2
      simp [List.map_eq_nil_iff.mp he] at hp'
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    exact hM (p.1.map axis) hn (by simp only [List.length_map,m]; omega) (U (p.2.map axis))
  rw [Lp.norm_def,eLpNorm_congr_ae he,toReal_eLpNorm hBound.1.1]
  exact hBound.2

private theorem spatialOrderedMultiplier_eval_ae {Q : Space → L →L[ℝ] L}
    (hQ : ContDiff ℝ ∞ Q) (b : List Space → ℝ)
    (hB : ∀ l x, ‖orderedDerivative l Q x‖ ≤ b l) (l : List Space)
    (u : HilbertSpatialL2 L) :
    (spatialOrderedMultiplier hQ b hB l u : Space → L) =ᵐ[volume]
      fun x => orderedDerivative l Q x (u x) := by
  unfold spatialOrderedMultiplier
  exact spatialCoefficientL2_ae _ u

set_option maxHeartbeats 19000000 in
theorem exists_tame_orderedSpatialMultiplier_commutator_norm {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ L) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m →
    ∀ {Q : Space → L →L[ℝ] L} (hQ : ContDiff ℝ ∞ Q)
      (s : List Space → ℝ) (hs : ∀ l x, ‖orderedDerivative l Q x‖ ≤ s l)
      (Q₀ : Space → L →L[ℝ] L) (hQ₀ : ContDiff ℝ ∞ Q₀)
      (s₀ : List Space → ℝ) (hs₀ : ∀ l x, ‖orderedDerivative l Q₀ x‖ ≤ s₀ l)
      (U : List Space → HilbertSpatialL2 L),
    HasSpatialWeakDerivativesTo (m-1) U →
    let a (l : List Space) := orderedDerivative l (fun x => hilbertOperatorEntries B (Q x-Q₀ x))
    (∀ l : List Space, l.length ≤ m → MemLp (a l) 2 (volume : Measure Space)) →
    ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
    (∀ l : List (Fin 3), l.length ≤ b → lpNorm (a (l.map axis)) 2 volume ≤ A₀) →
    (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
    (∀ l : List (Fin 3), l.length ≤ m → lpNorm (a (l.map axis)) 2 volume ≤ A₁) →
    (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
    ∀ {D : ℝ}, 0 ≤ D →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → s₀ (l.map axis) ≤ D) →
    ‖spatialWeakCommutator (spatialOrderedMultiplier hQ s hs) U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁))+(2:ℝ)^m*D*U₁ := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_spatialMultiplier_commutator_norm
    (K := EuclideanSpace ℝ (ι × ι)) (L := L)
  refine ⟨C,hC,?_⟩
  intro I b m hb hbm Q hQ s hs Q₀ hQ₀ s₀ hs₀ U hU a hMem A₀ U₀ A₁ U₁ hA₀ hU₀
    hAlow hUlow hAhigh hUhigh D hD hD₀
  let Q₁ (x : Space) := Q x-Q₀ x
  have hQ₁ : ContDiff ℝ ∞ Q₁ := hQ.sub hQ₀
  let F (x : Space) := hilbertOperatorEntries B (Q₁ x)
  have hF : ContDiff ℝ ∞ F := (hilbertOperatorEntries B).contDiff.comp hQ₁
  have hDerivative (l : List Space) (x : Space) :
      orderedDerivative l Q₁ x = orderedDerivative l Q x-orderedDerivative l Q₀ x :=
    orderedDerivative_sub isOpen_univ l hQ.contDiffOn hQ₀.contDiffOn (mem_univ x)
  let s₁ (l : List Space) := s l+s₀ l
  have hs₁ (l : List Space) (x : Space) : ‖orderedDerivative l Q₁ x‖ ≤ s₁ l := by
    rw [hDerivative]
    exact (norm_sub_le _ _).trans (add_le_add (hs l x) (hs₀ l x))
  let M := spatialOrderedMultiplier hQ s hs
  let M₀ := spatialOrderedMultiplier hQ₀ s₀ hs₀
  let M₁ := spatialOrderedMultiplier hQ₁ s₁ hs₁
  have hSplit : M = M₁+M₀ := by
    refine funext fun l => ContinuousLinearMap.ext fun u => ?_
    change M l u = M₁ l u+M₀ l u
    apply Lp.ext
    filter_upwards [spatialOrderedMultiplier_eval_ae hQ s hs l u,
      spatialOrderedMultiplier_eval_ae hQ₁ s₁ hs₁ l u,
      spatialOrderedMultiplier_eval_ae hQ₀ s₀ hs₀ l u,Lp.coeFn_add (M₁ l u) (M₀ l u)]
      with x h h₁ h₀ hAdd
    change M l u x = _ at h
    change M₁ l u x = _ at h₁
    change M₀ l u x = _ at h₀
    change (M₁ l u+M₀ l u) x = M₁ l u x+M₀ l u x at hAdd
    rw [h,hAdd,h₁,h₀,hDerivative,sub_apply,sub_add_cancel]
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
  have hFixed := norm_spatialWeakCommutator_le_of_operatorBound M₀ U I hD hV
    (fun l hl hLen => (spatialOrderedMultiplier_norm_le hQ₀ s₀ hs₀ _).trans (hD₀ l hl hLen))
    (fun j hj => hUhigh j (Nat.le_sub_one_of_lt hj))
  have hVarying : ‖spatialWeakCommutator M₁ U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁)) := by
    apply hTame I b hb hbm a A U hsmooth (fun _ _ _ => rfl) hRep hA hU hA₀ hU₀
      (fun j hj => hMax j (hj.trans hbm.le) (fun l hl => hAlow l (hl.symm ▸ hj))) hUlow
      (fun j hj => hMax j hj (fun l hl => hAhigh l (hl.symm ▸ hj))) hUhigh (hilbertMatrixAction B) M₁
    intro l _ _ u
    filter_upwards [spatialOrderedMultiplier_eval_ae hQ₁ s₁ hs₁ l u] with x hx
    have hEntry := orderedDerivative_hilbertOperatorEntries_on B isOpen_univ l hQ₁.contDiffOn (mem_univ x)
    change a l x = hilbertOperatorEntries B (orderedDerivative l Q₁ x) at hEntry
    change M₁ l u x = _ at hx
    rw [hx,hEntry,hilbertMatrixAction_entries_apply]
  change ‖spatialWeakCommutator M U (I.map axis)‖ ≤ _
  rw [hSplit,spatialWeakCommutator_add_coefficient]
  exact (norm_add_le _ _).trans (add_le_add hVarying hFixed)

end ChaplyginBlowup
