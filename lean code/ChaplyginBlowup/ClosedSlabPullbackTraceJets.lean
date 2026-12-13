import ChaplyginBlowup.SpatialPullbackL2
import ChaplyginBlowup.SpatialWeakPullback
import ChaplyginBlowup.JacobiEulerianVelocityTrace
import ChaplyginBlowup.AcousticJacobiBesselTraceJets

/-! Pull back the continuous part of the two-source Jacobi force with
the same physical flow. The change of variables preserves the genuine
finite spatial derivative family and its left trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 35000000 in
theorem exists_closedSlabPullback_traceJets {T : ℝ} (hT : 0 < T)
    (X : ℝ → Space ≃ₜ Space)
    (hXC : ContinuousOn (fun z : SpaceTime => X z.1 z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hYC : ContinuousOn (fun z : SpaceTime => (X z.1).symm z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hX : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (X t : Space → Space))
    (hY : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space))
    (hQ : ∀ t ∈ Icc 0 T, Measure.QuasiMeasurePreserving (X t : Space → Space) volume volume)
    {m : ℝ} (hm : 0 < m)
    (hLo : ∀ t ∈ Icc 0 T, ∀ x, m ≤ (fderiv ℝ (X t : Space → Space) x).det)
    (hJ : ∀ t ∈ Icc 0 T, ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det)
    (b : Space → Fin 3 → List Space → ℝ) (L : Space → Fin 3 → List Space → ℝ≥0) :
    let A (e : Space) (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      ((fderiv ℝ (X t : Space → Space) x) e i) • ContinuousLinearMap.id ℝ Space
    (∀ e i t l x, ‖orderedDerivative l (A e i t) x‖ ≤ b e i l) →
    (∀ e i l (t s : Icc (0:ℝ) T) x,
      ‖orderedDerivative l (A e i t) x-orderedDerivative l (A e i s) x‖ ≤ L e i l*dist t s) →
    ∀ (n : ℕ) (U : List Space → Trace T SpatialL2),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
      ∃ V : List Space → Trace T SpatialL2,
        (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
        (∀ t, ∀ᵐ x ∂(volume : Measure Space), V [] t x = U [] t (X t x)) ∧
        (U [] (leftEndpoint hT.le) = 0 → V [] (leftEndpoint hT.le) = 0) := by
  intro A hB hL n U hU
  let I := Icc (0:ℝ) T
  have hp (t : I) := exists_spatialPullbackL2 (K := Space) (X t) (hX t t.property) hm (hLo t t.property)
  choose P hP hPRep using hp
  let C := Real.sqrt (m⁻¹)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let P' (t : ℝ) : SpatialL2 →L[ℝ] SpatialL2 := if ht : t ∈ I then P ⟨t,ht⟩ else 0
  have hp₀ (t : I) : P' t = P t := dif_pos t.property
  have hCont (u : Trace T SpatialL2) : Continuous (fun t : I => P t (u t)) := by
    have hu : ContinuousOn (traceExtension hT.le u) I :=
      (u.continuous.comp continuous_projIcc).continuousOn
    have h := continuousOn_eulerianVelocity_of_labelTrace
      (fun z : SpaceTime => (X z.1).symm z.2) (fun z : SpaceTime => X z.1 z.2)
      hYC hXC (a := fun _ => 1) continuousOn_const
      (fun t _ x => (X t).symm_apply_apply x) hQ P' hC
      (fun t ht => by
        have ht' : t ∈ I := ht
        rw [show P' t = P (⟨t,ht'⟩ : I) from dif_pos ht']
        exact hP ⟨t,ht'⟩)
      (fun t ht q => by
        have ht' : t ∈ I := ht
        rw [show P' t = P (⟨t,ht'⟩ : I) from dif_pos ht']
        have hOne : ((q : Space → Space) ∘ (X t : Space → Space)) =ᵐ[volume]
            (fun x => (1:ℝ) • q (X t x)) :=
          Eventually.of_forall fun x => (one_smul ℝ (q (X t x))).symm
        exact Filter.EventuallyEq.trans (hPRep ⟨t,ht'⟩ q) hOne)
      hu
    apply h.domRestrict.congr
    intro t
    change P' t (traceExtension hT.le u t) = P t (u t)
    rw [hp₀ t,traceExtension,projIcc_of_mem hT.le t.property]
  let Q (u : Trace T SpatialL2) : Trace T SpatialL2 := ⟨fun t => P t (u t),hCont u⟩
  have hA (e : Space) (i : Fin 3) (t : I) : ContDiff ℝ ∞ (A e i t) := by
    have hdt : ContDiff ℝ ∞ (fderiv ℝ (X t : Space → Space)) :=
      (hX t t.property).fderiv_right (m := ∞) (by simp)
    exact (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (hdt.clm_apply contDiff_const))).smul contDiff_const
  let B (e : Space) (i : Fin 3) (l : List Space) :=
    spatialOrderedMultiplierTrace (A e i) (hA e i) (b e i) (hB e i) l (L e i l) (hL e i l)
  have hFirst (e : Space) (t : I) (u : Trace T SpatialL2) (d : Fin 3 → Trace T SpatialL2)
      (hd : ∀ i, IsSpatialWeakDerivative (axis i) (u t) (d i t)) :
      IsSpatialWeakDerivative e (Q u t) (∑ i, B e i [] t (Q (d i) t)) := by
    let F (i : Fin 3) := B e i [] t (Q (d i) t)
    have hF (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        F i x = ((fderiv ℝ (X t : Space → Space) x) e i) • d i t (X t x) := by
      have hMem : MemLp (A e i t) ⊤ (volume : Measure Space) :=
        memLp_top_of_bound (hA e i t).continuous.aestronglyMeasurable (b e i [])
          (Eventually.of_forall (hB e i t []))
      change (spatialOrderedMultiplier (hA e i t) (b e i) (hB e i t) [] (Q (d i) t) :
        Space → Space) =ᵐ[volume] _
      rw [spatialOrderedMultiplier_nil _ _ _ hMem]
      filter_upwards [spatialCoefficientL2_ae hMem (Q (d i) t),hPRep t (d i t)] with x h₁ h₂
      rw [h₁,show Q (d i) t x = d i t (X t x) from h₂]
      simp only [A,smul_apply,id_apply]
    apply isSpatialWeakDerivative_pullback (X t) (hX t t.property) (hY t t.property)
      (hJ t t.property) e (u t) (fun i => d i t) hd (Q u t) (∑ i,F i) (hPRep t (u t))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ F,ae_all_iff.mpr hF] with x hx h
    rw [show (∑ i,F i) x = ∑ i,F i x from hx]
    exact Finset.sum_congr rfl fun i _ => h i
  have hBuild (k : ℕ) : ∀ u : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo k (fun l => u l t)) →
      ∃ v : List Space → Trace T SpatialL2, v [] = Q (u []) ∧
        ∀ t, HasSpatialWeakDerivativesTo k (fun l => v l t) := by
    induction k with
    | zero =>
      intro u _
      exact ⟨fun l => Q (u l),rfl,fun _ l _ hl => (Nat.not_lt_zero _ hl).elim⟩
    | succ k ih =>
      intro u hu
      have hTail (i : Fin 3) (t : I) :
          HasSpatialWeakDerivativesTo k (fun l => u (l++[axis i]) t) := by
        intro l e hl
        apply hu t (l++[axis i]) e
        simp only [List.length_append,List.length_singleton]
        omega
      choose F hF₀ hF using fun i => ih (fun l => u (l++[axis i])) (hTail i)
      let G (e : Space) (i : Fin 3) (l : List Space) : Trace T SpatialL2 :=
        ⟨fun t => spatialWeakOrderedProduct (fun j => B e i j t) (fun j => F i j t) l,
          continuous_spatialWeakOrderedProduct (B e i) (F i) l⟩
      let D (e : Space) (l : List Space) : Trace T SpatialL2 :=
        ⟨fun t => ∑ i,G e i l t,continuous_finsetSum _ (fun i _ => (G e i l).continuous)⟩
      have hD (e : Space) (t : I) : HasSpatialWeakDerivativesTo k (fun l => D e l t) := by
        intro l d hl φ
        have hEach (i : Fin 3) : IsSpatialWeakDerivative d (G e i l t) (G e i (d::l) t) := by
          apply spatialWeakOrderedProduct_hasDerivative
          intro j p hp
          exact (hF i t p d (hp.trans_lt hl)).spatialOrderedMultiplier (hA e i t) (b e i) (hB e i t) j
        change ⟪∑ i,G e i (d::l) t,spatialTestL2 φ⟫ =
          -⟪∑ i,G e i l t,spatialTestL2 (TestFunction.lineDerivCLM ℝ d φ)⟫
        rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hEach i φ
      let v (l : List Space) : Trace T SpatialL2 :=
        match l.reverse with
        | [] => Q (u [])
        | e::r => D e r.reverse
      have hv (e : Space) (l : List Space) : v (l++[e]) = D e l := by
        simp [v,List.reverse_append]
      refine ⟨v,rfl,?_⟩
      intro t l e hl
      rcases List.eq_nil_or_concat' l with rfl | ⟨l,d,rfl⟩
      · change IsSpatialWeakDerivative e (Q (u []) t) (v ([]++[e]) t)
        rw [hv]
        have hde : D e [] t = ∑ i,B e i [] t (Q (u [axis i]) t) := by
          change (∑ i, spatialWeakOrderedProduct (fun j => B e i j t) (fun j => F i j t) []) = _
          simp only [spatialWeakOrderedProduct_nil,hF₀,List.nil_append]
        rw [hde]
        exact hFirst e t (u []) (fun i => u [axis i]) (fun i => hu t [] (axis i) (by simp))
      · change IsSpatialWeakDerivative e (v (l++[d]) t) (v ((e::l)++[d]) t)
        rw [hv d l,hv d (e::l)]
        have hl' : l.length < k := by
          simp only [List.length_append,List.length_singleton,List.length_cons] at hl
          omega
        exact hD d t l e hl'
  obtain ⟨V,hV₀,hV⟩ := hBuild n U hU
  refine ⟨V,hV,fun t => ?_,fun h₀ => ?_⟩
  · rw [hV₀]
    exact hPRep t (U [] t)
  · rw [hV₀]
    change P (leftEndpoint hT.le) (U [] (leftEndpoint hT.le)) = 0
    rw [h₀,map_zero]

end ChaplyginBlowup.Acoustic
