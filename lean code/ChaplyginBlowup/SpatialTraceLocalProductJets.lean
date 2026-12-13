import ChaplyginBlowup.SpatialTraceLocalCoefficientProduct
import ChaplyginBlowup.SpatialWeakLocalProduct
import ChaplyginBlowup.SpatialL2ListSumPointwise

/-! The finite Leibniz sums for a continuous Sobolev trace. A top
coefficient derivative can use only its actual continuous L² trace.
The lower derivative of the input field then gives the spatial supremum. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "μ" => (volume : Measure Space)
local notation "L²" => HilbertSpatialL2 E
local notation "OpL²" => Lp (E →L[ℝ] E) 2 (volume : Measure Space)

set_option maxHeartbeats 17000000 in
theorem exists_spatialTrace_jets_of_localCoefficient {T : ℝ} {m : ℕ} (hm : 4 ≤ m)
    (A : List Space → Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hSmooth : ∀ p t, ContDiff ℝ ∞ (A p t))
    (hDiff : ∀ p t e x, fderiv ℝ (A p t) x e = A (e::p) t x)
    (hLow : ∀ p : List Space, p.length ≤ m-2 → ∃ P : Trace T (L² →L[ℝ] L²),
      ∀ t u, ∀ᵐ x ∂μ, P t u x = A p t x (u x))
    (hHigh : ∀ p : List Space, m-2 < p.length → p.length ≤ m → ∃ P : Trace T OpL²,
      ∀ t, ∀ᵐ x ∂μ, P t x = A p t x)
    (U : List Space → Trace T L²) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ V : List Space → Trace T L²,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      ∀ (l : List Space), l.length ≤ m → ∀ t, ∀ᵐ x ∂μ, V l t x =
        ((derivativePartitions l).map (fun p => A p.1 t x (U p.2 t x))).sum := by
  classical
  have hTerm (p q : List Space) (h : p.length+q.length ≤ m) :
      ∃ W : Trace T L², ∀ t, ∀ᵐ x ∂μ, W t x = A p t x (U q t x) := by
    by_cases hp : p.length ≤ m-2
    · obtain ⟨M,hM⟩ := hLow p hp
      exact ⟨⟨fun t => M t (U q t),M.continuous.clm_apply (U q).continuous⟩,fun t => hM t (U q t)⟩
    · obtain ⟨M,hM⟩ := hHigh p (by omega) (by omega)
      obtain ⟨W,hW⟩ := exists_spatialTrace_product_of_L2_coefficient M U hU q (by omega)
      refine ⟨W,fun t => ?_⟩
      filter_upwards [hM t,hW t] with x hM hW
      rw [hW,hM]
  let W (p q : List Space) : Trace T L² := if h : p.length+q.length ≤ m then (hTerm p q h).choose else 0
  have hW (p q : List Space) (h : p.length+q.length ≤ m) (t : Icc (0:ℝ) T) :
      ∀ᵐ x ∂μ, W p q t x = A p t x (U q t x) := by
    simpa only [W,dif_pos h] using (hTerm p q h).choose_spec t
  let V (l : List Space) := ((derivativePartitions l).map (fun p => W p.1 p.2)).sum
  have hV (l : List Space) (t : Icc (0:ℝ) T) : V l t =
      ((derivativePartitions l).map (fun p => W p.1 p.2 t)).sum := by
    change ContinuousMap.evalCLM ℝ t (V l) = _
    simp only [V,map_list_sum,List.map_map,Function.comp_def,ContinuousMap.evalCLM_apply]
  refine ⟨V,?_,?_⟩
  · intro t l e hl
    change IsSpatialWeakDerivative e (V l t) (V (e::l) t)
    rw [hV l t,hV (e::l) t]
    let P (p : List Space × List Space) := W p.1 p.2 t
    let Q (p : List Space × List Space) := W (e::p.1) p.2 t
    let R (p : List Space × List Space) := W p.1 (e::p.2) t
    have hProduct (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
        IsSpatialWeakDerivative e (P p) (Q p+R p) := by
      have hLen := derivativePartitions_length hp
      have hP : p.1.length+p.2.length ≤ m := by omega
      have hQ : (e::p.1).length+p.2.length ≤ m := by simp only [List.length_cons]; omega
      have hR : p.1.length+(e::p.2).length ≤ m := by simp only [List.length_cons]; omega
      have h₁ := hW _ _ hP t
      have h₂ := hW _ _ hQ t
      have h₃ := hW _ _ hR t
      have hLp₁ := (memLp_congr_ae h₁).mp (Lp.memLp (P p))
      have hLp₂ := (memLp_congr_ae h₂).mp (Lp.memLp (Q p))
      have hLp₃ := (memLp_congr_ae h₃).mp (Lp.memLp (R p))
      have hder : (fun x => fderiv ℝ (A p.1 t) x e (U p.2 t x)) =
          fun x => A (e::p.1) t x (U p.2 t x) := by funext x; rw [hDiff]
      have h := (hU t p.2 e (by omega)).local_coefficient (hSmooth p.1 t)
        hLp₁ hLp₃ (hder.symm ▸ hLp₂)
      have he₁ : hLp₁.toLp _ = P p := Lp.ext (hLp₁.coeFn_toLp.trans (Filter.EventuallyEq.symm h₁))
      have he₂ : (hder.symm ▸ hLp₂).toLp _ = Q p := by
        apply Lp.ext
        have hderAE : (fun x => fderiv ℝ (A p.1 t) x e (U p.2 t x)) =ᵐ[μ]
            fun x => A (e::p.1) t x (U p.2 t x) := Eventually.of_forall (congrFun hder)
        exact (MemLp.coeFn_toLp (hder.symm ▸ hLp₂)).trans
          (Filter.EventuallyEq.trans hderAE (Filter.EventuallyEq.symm h₂))
      have he₃ : hLp₃.toLp _ = R p := Lp.ext (hLp₃.coeFn_toLp.trans (Filter.EventuallyEq.symm h₃))
      rw [he₁,he₂,he₃] at h
      simpa only [add_comm (R p) (Q p)] using h
    have hSum (s : List (List Space × List Space)) (hs : ∀ p ∈ s, p ∈ derivativePartitions l) :
        IsSpatialWeakDerivative e (s.map P).sum (s.map (fun p => Q p+R p)).sum := by
      induction s with
      | nil => intro φ; simp
      | cons p s ih =>
        exact (hProduct p (hs p List.mem_cons_self)).add
          (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
    have hNext : ((derivativePartitions (e::l)).map (fun p => W p.1 p.2 t)).sum =
        ((derivativePartitions l).map (fun p => Q p+R p)).sum := by
      simp only [derivativePartitions,List.map_append,List.map_map,List.sum_append,Function.comp_def]
      change ((derivativePartitions l).map Q).sum+((derivativePartitions l).map R).sum = _
      rw [List.sum_map_add]
    rw [hNext]
    exact hSum (derivativePartitions l) (fun _ hp => hp)
  · intro l hl t
    rw [hV l t]
    exact spatialL2_coe_listSum_apply (derivativePartitions l) (fun p => W p.1 p.2 t)
      (fun p x => A p.1 t x (U p.2 t x))
      (fun p hp => hW p.1 p.2 ((derivativePartitions_length hp).trans_le hl) t)

end ChaplyginBlowup.Acoustic
