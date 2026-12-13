import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.OrderedCoefficientInverse

/-! Finite sums and bounded bilinear products preserve continuity of
the actual spatial derivatives in the uniform norm. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Acoustic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : ℝ} {n : ℕ}

local notation "I" => Icc (0:ℝ) T

private def boundedCoefficientApply (p : (Space →ᵇ (E →L[ℝ] F)) × (Space →ᵇ E)) : Space →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => p.1 x (p.2 x))
    (p.1.continuous.clm_apply p.2.continuous) (‖p.1‖*‖p.2‖) (fun x =>
      ((p.1 x).le_opNorm _).trans (mul_le_mul (p.1.norm_coe_le_norm x)
        (p.2.norm_coe_le_norm x) (norm_nonneg (p.2 x)) (norm_nonneg p.1)))

private theorem boundedCoefficientApply_continuous :
    Continuous (boundedCoefficientApply (E := E) (F := F)) := by
  have hBounded : IsBoundedBilinearMap ℝ (boundedCoefficientApply (E := E) (F := F)) := by
    refine ⟨?_,?_,?_,?_,⟨1,zero_lt_one,?_⟩⟩
    · intro A B u
      ext x
      rfl
    · intro r A u
      ext x
      rfl
    · intro A u v
      ext x
      exact (A x).map_add (u x) (v x)
    · intro r A u
      ext x
      exact (A x).map_smul r (u x)
    · intro A u
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
        (fun x => ((A x).le_opNorm (u x)).trans (mul_le_mul (A.norm_coe_le_norm x)
          (u.norm_coe_le_norm x) (norm_nonneg (u x)) (norm_nonneg A)))
  exact hBounded.continuous

namespace HasContinuousBoundedSpatialDerivativesTo

theorem of_timeIndependent (f : Space → E) (hf : ContDiff ℝ ∞ f)
    (hBound : ∀ l : List Space, l.length ≤ n → ∃ C : ℝ, ∀ x, ‖orderedDerivative l f x‖ ≤ C) :
    HasContinuousBoundedSpatialDerivativesTo (T := T) n (fun _ => f) := by
  intro l hl
  obtain ⟨C,hC⟩ := hBound l hl
  let G := BoundedContinuousFunction.ofNormedAddCommGroup (orderedDerivative l f)
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)).continuous C hC
  exact ⟨fun _ => G,continuous_const,fun _ _ => rfl⟩

theorem const (z : E) : HasContinuousBoundedSpatialDerivativesTo (T := T) n (fun _ _ => z) := by
  apply of_timeIndependent (fun _ => z) contDiff_const
  intro l _
  refine ⟨‖z‖,fun x => ?_⟩
  cases l with
  | nil => exact le_rfl
  | cons d l =>
    simpa only [orderedDerivative_const_nonempty z (d::l) (by simp),Pi.zero_apply,norm_zero] using norm_nonneg z

theorem add {f g : I → Space → E}
    (hf : HasContinuousBoundedSpatialDerivativesTo n f) (hg : HasContinuousBoundedSpatialDerivativesTo n g)
    (hfDiff : ∀ t, ContDiff ℝ ∞ (f t)) (hgDiff : ∀ t, ContDiff ℝ ∞ (g t)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => f t x+g t x) := by
  intro l hl
  obtain ⟨A,hA,hA'⟩ := hf l hl
  obtain ⟨B,hB,hB'⟩ := hg l hl
  refine ⟨fun t => A t+B t,hA.add hB,fun t x => ?_⟩
  change A t x+B t x = _
  rw [hA',hB',orderedDerivative_add isOpen_univ l (hfDiff t).contDiffOn (hgDiff t).contDiffOn (mem_univ x)]

theorem sub {f g : I → Space → E}
    (hf : HasContinuousBoundedSpatialDerivativesTo n f) (hg : HasContinuousBoundedSpatialDerivativesTo n g)
    (hfDiff : ∀ t, ContDiff ℝ ∞ (f t)) (hgDiff : ∀ t, ContDiff ℝ ∞ (g t)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => f t x-g t x) := by
  intro l hl
  obtain ⟨A,hA,hA'⟩ := hf l hl
  obtain ⟨B,hB,hB'⟩ := hg l hl
  refine ⟨fun t => A t-B t,hA.sub hB,fun t x => ?_⟩
  change A t x-B t x = _
  rw [hA',hB',orderedDerivative_sub isOpen_univ l (hfDiff t).contDiffOn (hgDiff t).contDiffOn (mem_univ x)]

theorem map (L : E →L[ℝ] F) {f : I → Space → E}
    (hf : HasContinuousBoundedSpatialDerivativesTo n f) (hfDiff : ∀ t, ContDiff ℝ ∞ (f t)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => L (f t x)) := by
  intro l hl
  obtain ⟨A,hA,hA'⟩ := hf l hl
  refine ⟨fun t => L.compLeftContinuousBounded Space (A t),
    (L.compLeftContinuousBounded Space).continuous.comp hA,fun t x => ?_⟩
  rw [ContinuousLinearMap.compLeftContinuousBounded_apply,hA']
  exact (orderedDerivative_map isOpen_univ l L (hfDiff t).contDiffOn (mem_univ x)).symm

theorem clm_apply {K : I → Space → E →L[ℝ] F} {u : I → Space → E}
    (hK : HasContinuousBoundedSpatialDerivativesTo n K) (hu : HasContinuousBoundedSpatialDerivativesTo n u)
    (hKDiff : ∀ t, ContDiff ℝ ∞ (K t)) (huDiff : ∀ t, ContDiff ℝ ∞ (u t)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => K t x (u t x)) := by
  intro l hl
  have hTerm (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
      ∃ A : I → (Space →ᵇ F), Continuous A ∧ ∀ t x,
        A t x = orderedDerivative p.1 (K t) x (orderedDerivative p.2 (u t) x) := by
    have hLen := derivativePartitions_length hp
    obtain ⟨A,hA,hA'⟩ := hK p.1 (by omega)
    obtain ⟨B,hB,hB'⟩ := hu p.2 (by omega)
    refine ⟨fun t => boundedCoefficientApply (A t,B t),
      boundedCoefficientApply_continuous.comp (hA.prodMk hB),fun t x => ?_⟩
    change A t x (B t x) = _
    rw [hA',hB']
  have hList (L : List (List Space × List Space)) (hL : ∀ p ∈ L, p ∈ derivativePartitions l) :
      ∃ A : I → (Space →ᵇ F), Continuous A ∧ ∀ t x,
        A t x = (L.map (fun p => orderedDerivative p.1 (K t) x (orderedDerivative p.2 (u t) x))).sum := by
    induction L with
    | nil => exact ⟨fun _ => 0,continuous_const,fun _ _ => rfl⟩
    | cons p L ih =>
      obtain ⟨A,hA,hA'⟩ := hTerm p (hL p (List.mem_cons_self ..))
      obtain ⟨B,hB,hB'⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      refine ⟨fun t => A t+B t,hA.add hB,fun t x => ?_⟩
      change A t x+B t x = _
      rw [hA',hB',List.map_cons,List.sum_cons]
  obtain ⟨A,hA,hA'⟩ := hList (derivativePartitions l) fun _ hp => hp
  exact ⟨A,hA,fun t x => (hA' t x).trans
    (orderedDerivative_clm_apply isOpen_univ l (hKDiff t).contDiffOn (huDiff t).contDiffOn (mem_univ x)).symm⟩

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {f : I → Space → E} {g : I → Space → F}
    (hf : HasContinuousBoundedSpatialDerivativesTo n f) (hg : HasContinuousBoundedSpatialDerivativesTo n g)
    (hfDiff : ∀ t, ContDiff ℝ ∞ (f t)) (hgDiff : ∀ t, ContDiff ℝ ∞ (g t)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => L (f t x) (g t x)) :=
  (hf.map L hfDiff).clm_apply hg (fun t => L.contDiff.comp (hfDiff t)) hgDiff

set_option maxHeartbeats 6500000 in
theorem fderiv {f : I → Space → E}
    (hf : HasContinuousBoundedSpatialDerivativesTo (n+1) f)
    (hfDiff : ∀ t, ContDiff ℝ ∞ (f t)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t => _root_.fderiv ℝ (f t)) := by
  intro l hl
  let D (t : I) := _root_.fderiv ℝ (f t)
  have hD (t : I) : ContDiff ℝ ∞ (D t) := (hfDiff t).fderiv_right (by simp)
  have hCol (i : Fin 3) (t : I) (x : Space) :
      orderedDerivative l (D t) x (axis i) = orderedDerivative (axis i::l) (f t) x := by
    let L : (Space →L[ℝ] E) →L[ℝ] E := apply ℝ E (axis i)
    have hMap := orderedDerivative_map isOpen_univ l L ((hD t).contDiffOn) (mem_univ x)
    change orderedDerivative l (directional (axis i) (f t)) x = orderedDerivative l (D t) x (axis i) at hMap
    exact hMap.symm.trans (orderedDerivative_directional isOpen_univ l (axis i) (hfDiff t).contDiffOn (mem_univ x))
  have hRep (i : Fin 3) := hf (axis i::l) (by simpa only [List.length_cons] using Nat.succ_le_succ hl)
  choose A hA hA' using hRep
  let L (i : Fin 3) := smulRightL ℝ Space E (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let Q (t : I) := ∑ i : Fin 3, (L i).compLeftContinuousBounded Space (A i t)
  have hQ : Continuous Q := continuous_finsetSum _ fun i _ =>
    ((L i).compLeftContinuousBounded Space).continuous.comp (hA i)
  refine ⟨Q,hQ,fun t x => ?_⟩
  change (BoundedContinuousFunction.evalCLM ℝ x) (Q t) = orderedDerivative l (D t) x
  simp only [Q,map_sum,BoundedContinuousFunction.evalCLM_apply,compLeftContinuousBounded_apply,hA']
  apply ContinuousLinearMap.ext
  intro y
  have hBasis : ∑ i : Fin 3, y i • axis i = y := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  calc
    _ = ∑ i : Fin 3, y i • orderedDerivative l (D t) x (axis i) := by
      rw [ContinuousLinearMap.sum_apply]
      apply sum_congr rfl
      intro i _
      change y i • orderedDerivative (axis i::l) (f t) x = _
      rw [hCol]
    _ = orderedDerivative l (D t) x (∑ i : Fin 3, y i • axis i) := by rw [map_sum]; simp only [map_smul]
    _ = _ := by rw [hBasis]

set_option maxHeartbeats 10500000 in
theorem inv {f : I → Space → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : HasContinuousBoundedSpatialDerivativesTo n f) (hfDiff : ∀ t, ContDiff ℝ ∞ (f t))
    (hLow : ∀ t x, c ≤ f t x) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => (f t x)⁻¹) := by
  have hPos (t : I) (x : Space) : 0 < f t x := hc.trans_le (hLow t x)
  obtain ⟨F,hF,hF'⟩ := hf [] (Nat.zero_le _)
  let G (t : I) := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f t x)⁻¹)
    (((hfDiff t).inv (fun x => (hPos t x).ne')).continuous) c⁻¹
    (fun x => by rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos t x).le)];
                 exact (inv_le_inv₀ (hPos t x) hc).mpr (hLow t x))
  have hLip (t s : I) : dist (G t) (G s) ≤ (c^2)⁻¹*dist (F t) (F s) := by
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro x
    let a := f t x
    let b := f s x
    have ha : 0 < a := hPos t x
    have hb : 0 < b := hPos s x
    change dist a⁻¹ b⁻¹ ≤ _
    rw [Real.dist_eq,show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp [ha.ne',hb.ne'] <;> ring,
      abs_div,abs_sub_comm b a,abs_of_pos (mul_pos ha hb)]
    have hp : c^2 ≤ a*b := by
      rw [pow_two]
      exact mul_le_mul (hLow t x) (hLow s x) hc.le ha.le
    calc
      _ ≤ |a-b|/c^2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc) hp
      _ = (c^2)⁻¹*dist (F t x) (F s x) := by
        rw [Real.dist_eq,hF' t x,hF' s x,div_eq_mul_inv,mul_comm] <;> rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.dist_coe_le_dist (f := F t) (g := F s) x) (by positivity)
  have hG : Continuous G := by
    apply Metric.continuous_iff.mpr
    intro s ε hε
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuous_iff.mp hF s (ε*c^2) (by positivity)
    refine ⟨δ,hδ,fun t ht => (hLip t s).trans_lt ?_⟩
    exact (mul_lt_mul_of_pos_left (hNear t ht) (inv_pos.mpr (sq_pos_of_pos hc))).trans_eq (by
      rw [mul_comm ε,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_mul])
  suffices h : ∀ k ≤ n, ∀ l : List Space, l.length = k →
      ∃ W : I → (Space →ᵇ ℝ), Continuous W ∧ ∀ t x, W t x = orderedDerivative l (fun y => (f t y)⁻¹) x by
    intro l hl
    exact h l.length hl l rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk l hlen
    by_cases hNil : l = []
    · subst l
      exact ⟨G,hG,fun _ _ => rfl⟩
    have hTerm (p : List Space × List Space) (hp : p ∈ commutatorPartitions l) :
        ∃ W : I → (Space →ᵇ ℝ), Continuous W ∧ ∀ t x, W t x =
          orderedDerivative p.1 (f t) x*orderedDerivative p.2 (fun y => (f t y)⁻¹) x := by
      have hLength := derivativePartitions_length (List.mem_filter.mp hp).1
      have hRight := commutatorPartitions_right_length hp
      obtain ⟨U,hU,hU'⟩ := hf p.1 (by omega)
      obtain ⟨V,hV,hV'⟩ := ih p.2.length (by omega) (by omega) p.2 rfl
      refine ⟨fun t => U t*V t,hU.mul hV,fun t x => ?_⟩
      change U t x*V t x = _
      rw [hU',hV']
    have hList (L : List (List Space × List Space)) (hL : ∀ p ∈ L, p ∈ commutatorPartitions l) :
        ∃ W : I → (Space →ᵇ ℝ), Continuous W ∧ ∀ t x, W t x = (L.map (fun p =>
          orderedDerivative p.1 (f t) x*orderedDerivative p.2 (fun y => (f t y)⁻¹) x)).sum := by
      induction L with
      | nil => exact ⟨fun _ => 0,continuous_const,fun _ _ => rfl⟩
      | cons p L ih =>
        obtain ⟨U,hU,hU'⟩ := hTerm p (hL p (List.mem_cons_self ..))
        obtain ⟨V,hV,hV'⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
        refine ⟨fun t => U t+V t,hU.add hV,fun t x => ?_⟩
        change U t x+V t x = _
        rw [hU',hV',List.map_cons,List.sum_cons]
    obtain ⟨W,hW,hW'⟩ := hList (commutatorPartitions l) fun _ hp => hp
    refine ⟨fun t => -(G t)*W t,hG.neg.mul hW,fun t x => ?_⟩
    change -(f t x)⁻¹*W t x = _
    rw [hW',orderedDerivative_inv_eq_lowerSum l hNil (hfDiff t) (fun y => (hPos t y).ne') x]

end HasContinuousBoundedSpatialDerivativesTo

end ChaplyginBlowup.Acoustic
