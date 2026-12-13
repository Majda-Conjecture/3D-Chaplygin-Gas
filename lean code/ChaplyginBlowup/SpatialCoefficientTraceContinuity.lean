import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.AcousticFeedbackTimeL2Budget
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Two spatial derivatives promote the continuous L² traces of a smooth
coefficient to continuity in the uniform spatial norm. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

def HasContinuousBoundedSpatialDerivativesTo {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (f : Icc (0:ℝ) T → Space → E) : Prop :=
  ∀ l : List Space, l.length ≤ n →
    ∃ G : Icc (0:ℝ) T → (Space →ᵇ E), Continuous G ∧
      ∀ t x, G t x = orderedDerivative l (f t) x

set_option maxHeartbeats 9000000 in
theorem hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace
    {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hn : n+2 ≤ m)
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (f : Icc (0:ℝ) T → Space → E) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (h₀ : ∀ t, (U [] t : Space → E) =ᵐ[volume] f t) :
    HasContinuousBoundedSpatialDerivativesTo n f := by
  obtain ⟨C,hC,hSup⟩ := exists_twoDerivative_spatialCoefficient_sup_bound (E := E)
  have hRep (t : Icc (0:ℝ) T) (l : List Space) (hl : l.length ≤ m) :
      (U l t : Space → E) =ᵐ[volume] orderedDerivative l (f t) := by
    induction l with
    | nil => exact h₀ t
    | cons e l ih =>
      have hLen : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hf t).contDiffOn)
      exact (hU t l e hLen).ae_eq_fderiv_of_contDiff hSmooth (ih hLen.le)
  intro l hl
  have hNext (k : List (Fin 3)) (hk : k.length ≤ 2) : (k.map axis++l).length ≤ m := by
    simp only [List.length_append,List.length_map]
    omega
  have hRegular (g : Space → E) (hg : ContDiff ℝ ∞ g)
      (V : List Space → HilbertSpatialL2 E)
      (hV : ∀ k : List (Fin 3), k.length ≤ 2 →
        (V (k.map axis++l) : Space → E) =ᵐ[volume] coordinateJet (orderedDerivative l g) k) :
      ∀ x, ‖orderedDerivative l g x‖ ≤
        C*∑ i : Fin 3, (‖V l‖+2*‖V (axis i::l)‖+‖V (axis i::axis i::l)‖) := by
    have hMem (k : List (Fin 3)) (hk : k.length ≤ 2) :=
      (Lp.memLp (V (k.map axis++l))).ae_eq (hV k hk)
    have hNorm (k : List (Fin 3)) (hk : k.length ≤ 2) :
        lpNorm (coordinateJet (orderedDerivative l g) k) 2 volume = ‖V (k.map axis++l)‖ := by
      symm
      rw [Lp.norm_def,eLpNorm_congr_ae (hV k hk),toReal_eLpNorm (hMem k hk).1]
    have hN₀ : lpNorm (orderedDerivative l g) 2 volume = ‖V l‖ := hNorm [] (by simp)
    have hN₁ (i : Fin 3) : lpNorm (coordinateJet (orderedDerivative l g) [i]) 2 volume =
        ‖V (axis i::l)‖ := hNorm [i] (by simp)
    have hN₂ (i : Fin 3) : lpNorm (coordinateJet (orderedDerivative l g) [i,i]) 2 volume =
        ‖V (axis i::axis i::l)‖ := hNorm [i,i] (by simp)
    have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hg.contDiffOn)
    simpa only [hN₀,hN₁,hN₂] using hSup hSmooth (hMem [] (by simp))
      (fun i => hMem [i] (by simp)) (fun i => hMem [i,i] (by simp))
  let B (V : List Space → HilbertSpatialL2 E) : ℝ :=
    C*∑ i : Fin 3, (‖V l‖+2*‖V (axis i::l)‖+‖V (axis i::axis i::l)‖)
  have hPoint (t : Icc (0:ℝ) T) (x : Space) :
      ‖orderedDerivative l (f t) x‖ ≤ B (fun j => U j t) := by
    apply hRegular (f t) (hf t) (fun j => U j t) _ x
    intro k hk
    simpa only [coordinateJet,orderedDerivative_append_eq] using hRep t (k.map axis++l) (hNext k hk)
  let G (t : Icc (0:ℝ) T) : Space →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (orderedDerivative l (f t))
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hf t).contDiffOn)).continuous
    (B (fun j => U j t)) (hPoint t)
  refine ⟨G,?_,fun _ _ => rfl⟩
  apply Metric.continuous_iff.mpr
  intro s ε hε
  let M (t : Icc (0:ℝ) T) : ℝ := B (fun j => U j t-U j s)
  have hD (k : List Space) : Continuous (fun t => ‖U k t-U k s‖) :=
    (((U k).continuous).sub continuous_const).norm
  have hM : Continuous M := continuous_const.mul
    (continuous_finsetSum _ fun i _ =>
      ((hD l).add (continuous_const.mul (hD (axis i::l)))).add (hD (axis i::axis i::l)))
  have hMs : M s = 0 := by simp [M,B]
  have hMpos (t : Icc (0:ℝ) T) : 0 ≤ M t := by
    dsimp only [M,B]
    positivity
  have hAt : ContinuousAt M s := hM.continuousAt
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt ε hε
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have hSmall : M t < ε := by
    simpa only [Real.dist_eq,hMs,sub_zero,abs_of_nonneg (hMpos t)] using hNear ht
  apply lt_of_le_of_lt _ hSmall
  apply (BoundedContinuousFunction.dist_le (hMpos t)).2
  intro x
  change dist (orderedDerivative l (f t) x) (orderedDerivative l (f s) x) ≤ M t
  have hDiff : orderedDerivative l (fun y => f t y-f s y) x =
      orderedDerivative l (f t) x-orderedDerivative l (f s) x :=
    orderedDerivative_sub isOpen_univ l (hf t).contDiffOn (hf s).contDiffOn (mem_univ x)
  rw [dist_eq_norm,← hDiff]
  apply hRegular (fun y => f t y-f s y) ((hf t).sub (hf s)) (fun j => U j t-U j s) _ x
  intro k hk
  let j := k.map axis++l
  have hj : j.length ≤ m := hNext k hk
  rw [coordinateJet,← orderedDerivative_append_eq]
  filter_upwards [hRep t j hj,hRep s j hj,Lp.coeFn_sub (U j t) (U j s)] with y h₁ h₂ h₃
  change (U j t-U j s) y = orderedDerivative j (fun z => f t z-f s z) y
  rw [show (U j t-U j s) y = U j t y-U j s y from h₃,h₁,h₂,
    orderedDerivative_sub isOpen_univ j (hf t).contDiffOn (hf s).contDiffOn (mem_univ y)]

theorem HasContinuousBoundedSpatialDerivativesTo.continuous_spatialOrderedMultiplier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {n : ℕ} {A : Icc (0:ℝ) T → Space → E →L[ℝ] E}
    (h : HasContinuousBoundedSpatialDerivativesTo n A) (hA : ∀ t, ContDiff ℝ ∞ (A t))
    (b : List Space → ℝ) (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (l : List Space) (hl : l.length ≤ n) :
    Continuous (fun t => spatialOrderedMultiplier (hA t) b (hb t) l) := by
  obtain ⟨G,hG,hRep⟩ := h l hl
  apply continuous_spatialOrderedMultiplier_of_spatialModulus A hA b hb l
  intro s ε hε
  have hAt : ContinuousAt G s := hG.continuousAt
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt ε hε
  refine ⟨δ,hδ,fun t ht => Eventually.of_forall fun x => ?_⟩
  rw [← hRep t x,← hRep s x,← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := G t) (g := G s) x).trans (hNear ht).le

private theorem exists_leastSpatialDerivativeCaps
    {Y E : Type*} [Nonempty Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → Space → E}
    (h : ∀ l : List Space, ∃ C : ℝ, ∀ t x, ‖orderedDerivative l (f t) x‖ ≤ C) :
    ∃ B : List Space → ℝ, (∀ t l x, ‖orderedDerivative l (f t) x‖ ≤ B l) ∧
      ∀ l C, (∀ t x, ‖orderedDerivative l (f t) x‖ ≤ C) → B l ≤ C := by
  let R (l : List Space) := range (fun p : Y × Space => ‖orderedDerivative l (f p.1) p.2‖)
  have hBd (l : List Space) : BddAbove (R l) := by
    obtain ⟨M,hM⟩ := h l
    refine ⟨M,?_⟩
    rintro _ ⟨⟨t,x⟩,rfl⟩
    exact hM t x
  refine ⟨fun l => sSup (R l),fun t l x => le_csSup (hBd l) (mem_range_self (t,x)),?_⟩
  intro l C hC
  classical
  let t₀ : Y := Classical.choice inferInstance
  apply csSup_le ⟨_,mem_range_self (t₀,(0:Space))⟩
  rintro _ ⟨⟨t,x⟩,rfl⟩
  exact hC t x

theorem exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives
    {T : ℝ} (hT : 0 ≤ T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Icc (0:ℝ) T → Space → E} (hf : ∀ n, HasContinuousBoundedSpatialDerivativesTo n f) :
    ∃ B : List Space → ℝ, (∀ t l x, ‖orderedDerivative l (f t) x‖ ≤ B l) ∧
      ∀ l C, (∀ t x, ‖orderedDerivative l (f t) x‖ ≤ C) → B l ≤ C := by
  let _ : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
  apply exists_leastSpatialDerivativeCaps
  intro l
  obtain ⟨G,hG,hRep⟩ := hf l.length l le_rfl
  obtain ⟨M,hM⟩ := (isCompact_range hG.norm).bddAbove
  refine ⟨M,fun t x => ?_⟩
  rw [← hRep t x]
  exact ((G t).norm_coe_le_norm x).trans (hM (mem_range_self t))

theorem exists_uniformSpatialDerivativeCaps_of_coordinateCap
    {Y E : Type*} [Nonempty Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → Space → E} (hf : ∀ t, ContDiff ℝ ∞ (f t)) (C : ℕ → ℝ)
    (hC : ∀ (I : List (Fin 3)) t x, ‖orderedDerivative (I.map axis) (f t) x‖ ≤ C I.length) :
    ∃ B : List Space → ℝ, (∀ t l x, ‖orderedDerivative l (f t) x‖ ≤ B l) ∧
      ∀ l D, (∀ t x, ‖orderedDerivative l (f t) x‖ ≤ D) → B l ≤ D := by
  apply exists_leastSpatialDerivativeCaps
  intro l
  let n := l.length
  let v : Fin n → Space := l.get
  let D := (∑ _w : Fin n → Fin 3, C n)*(∏ i : Fin n, ‖v i‖)
  refine ⟨D,fun t x => ?_⟩
  have hv : List.ofFn v = l := List.ofFn_get l
  have hDer := iteratedFDeriv_apply_directionWord n v (hf t) x
  rw [hv] at hDer
  rw [← hDer]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (f t) x‖*(∏ i : Fin n, ‖v i‖) :=
      (iteratedFDeriv ℝ n (f t) x).le_opNorm v
    _ ≤ D := mul_le_mul_of_nonneg_right
      ((norm_iteratedFDeriv_le_sum_coordinateWord n (hf t) x).trans
        (sum_le_sum fun w _ => by simpa only [List.length_ofFn] using hC (List.ofFn w) t x)) (by positivity)

end ChaplyginBlowup.Acoustic
