import ChaplyginBlowup.SpatialWeakProduct
import ChaplyginBlowup.TimeL2SourceApproximation
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Continuous time approximation in the closed graph of all the
retained spatial derivatives. The approximation preserves derivatives
and converges in the original time L² norm of each word. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

private abbrev CoordWord (N : ℕ) := {l : List (Fin 3) // l.length ≤ N}

private instance (N : ℕ) : Fintype (CoordWord N) := by
  let enc (l : CoordWord N) : Σ m : Fin (N+1), Fin (m:ℕ) → Fin 3 :=
    ⟨⟨l.1.length,Nat.lt_succ_of_le l.2⟩,l.1.get⟩
  have hEnc : Function.Injective enc := by
    intro l m h
    apply Subtype.ext
    simpa only [enc,List.ofFn_get] using
      congrArg (fun p : Σ j : Fin (N+1), Fin (j:ℕ) → Fin 3 => List.ofFn p.2) h
  letI := Finite.of_injective enc hEnc
  exact Fintype.ofFinite _

private abbrev FiniteJet (N : ℕ) (K : Type*) [NormedAddCommGroup K] :=
  PiLp 2 (fun _ : CoordWord N => HilbertSpatialL2 K)

private def coordinateWeakJetGraph (N : ℕ) : Submodule ℝ (FiniteJet N K) where
  carrier := {u | ∀ (l : List (Fin 3)) (hl : l.length < N) (i : Fin 3),
    IsSpatialWeakDerivative (axis i) (u ⟨l,hl.le⟩) (u ⟨i::l,Nat.succ_le_of_lt hl⟩)}
  zero_mem' := by
    intro l hl i φ
    simp
  add_mem' := by
    intro u v hu hv l hl i
    exact (hu l hl i).add (hv l hl i)
  smul_mem' := by
    intro a u hu l hl i φ
    change ⟪a • u ⟨i::l,Nat.succ_le_of_lt hl⟩,spatialTestL2 φ⟫_ℝ =
      -⟪a • u ⟨l,hl.le⟩,spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ)⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_left,hu l hl i φ,mul_neg]

private theorem coordinateWeakJetGraph_closed (N : ℕ) :
    IsClosed (coordinateWeakJetGraph (K := K) N : Set (FiniteJet N K)) := by
  let E := FiniteJet N K
  let p (j : CoordWord N) : E →L[ℝ] L² := PiLp.proj 2 (fun _ => L²) j
  let B (l : List (Fin 3)) (hl : l.length < N) (i : Fin 3) (φ : SpatialTest K) : Set E :=
    {u | ⟪p ⟨i::l,Nat.succ_le_of_lt hl⟩ u,spatialTestL2 φ⟫_ℝ =
      -⟪p ⟨l,hl.le⟩ u,spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ)⟫_ℝ}
  have hGraph : (coordinateWeakJetGraph (K := K) N : Set E) = ⋂ l, ⋂ hl, ⋂ i, ⋂ φ, B l hl i φ := by
    ext u
    simp only [mem_iInter]
    rfl
  rw [hGraph]
  exact isClosed_iInter fun l => isClosed_iInter fun hl => isClosed_iInter fun i =>
    isClosed_iInter fun φ => isClosed_eq ((p _).continuous.inner continuous_const)
      (((p _).continuous.inner continuous_const).neg)

set_option maxHeartbeats 12000000 in
theorem exists_continuousTimeSpatialJet_approximation {T : ℝ} (N : ℕ)
    (F : List (Fin 3) → TimeL2 T L²)
    (hF : ∀ᵐ t ∂timeMeasure T, ∀ (l : List (Fin 3)), l.length < N → ∀ i,
      IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t)) :
    ∃ (G : ℕ → List (Fin 3) → ℝ → L²) (hG : ∀ n l, ContinuousOn (G n l) (Icc 0 T)),
      (∀ n t (l : List (Fin 3)), l.length < N → ∀ i,
        IsSpatialWeakDerivative (axis i) (G n l t) (G n (i::l) t)) ∧
      ∀ l, l.length ≤ N →
        Tendsto (fun n => continuousTimeL2 (hG n l)) atTop (𝓝 (F l)) := by
  let E := FiniteJet N K
  let μ := timeMeasure T
  let J := coordinateWeakJetGraph (K := K) N
  let _ : CompleteSpace J := (coordinateWeakJetGraph_closed (K := K) N).completeSpace_coe
  let P := J.starProjection
  let f (t : ℝ) : E := WithLp.toLp 2 (fun l : CoordWord N => F l.1 t)
  have hf : MemLp f 2 μ := MemLp.of_eval_piLp fun l => Lp.memLp (F l.1)
  let z : TimeL2 T E := hf.toLp f
  have hz : (z : ℝ → E) =ᵐ[μ] f := MemLp.coeFn_toLp hf
  have hP : P.compLpL 2 μ z = z := by
    apply Lp.ext
    filter_upwards [P.coeFn_compLpL z,hz,hF] with t hPt hzt hFt
    rw [hPt]
    apply J.starProjection_eq_self_iff.mpr
    rw [show z t = f t from hzt]
    exact hFt
  obtain ⟨V,hVc,hV,_⟩ := exists_continuousTimeL2_approximation z
  let W (n : ℕ) (t : ℝ) := P (V n t)
  have hWc (n : ℕ) : ContinuousOn (W n) (Icc 0 T) :=
    P.continuous.comp_continuousOn (hVc n)
  have hW (t : ℝ) (n : ℕ) : W n t ∈ J :=
    J.starProjection_apply_mem _
  have hL : Tendsto (fun n => continuousTimeL2 (hWc n)) atTop (𝓝 z) := by
    have h := ((P.compLpL 2 μ).continuous.tendsto z).comp hV
    rw [hP] at h
    exact h.congr' (Eventually.of_forall fun n => (continuousTimeL2_comp (hVc n) P).symm)
  let p (j : CoordWord N) : E →L[ℝ] L² := PiLp.proj 2 (fun _ => L²) j
  let G (n : ℕ) (l : List (Fin 3)) (t : ℝ) : L² :=
    if hl : l.length ≤ N then p ⟨l,hl⟩ (W n t) else 0
  have hG (n : ℕ) (l : List (Fin 3)) : ContinuousOn (G n l) (Icc 0 T) := by
    by_cases hl : l.length ≤ N
    · simpa only [G,dif_pos hl] using (p ⟨l,hl⟩).continuous.comp_continuousOn' (hWc n)
    · simpa only [G,dif_neg hl] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : L²)) (Icc 0 T))
  refine ⟨G,hG,?_,?_⟩
  · intro n t l hl i
    have hw := hW t n
    change ∀ (l : List (Fin 3)) (hl : l.length < N) (i : Fin 3),
      IsSpatialWeakDerivative (axis i) (W n t ⟨l,hl.le⟩) (W n t ⟨i::l,Nat.succ_le_of_lt hl⟩) at hw
    have hl' : (i::l).length ≤ N := Nat.succ_le_of_lt hl
    have h₁ : G n l t = p ⟨l,hl.le⟩ (W n t) := dif_pos hl.le
    have h₂ : G n (i::l) t = p ⟨i::l,hl'⟩ (W n t) := dif_pos hl'
    rw [h₁,h₂]
    exact hw l hl i
  · intro l hl
    let q := p ⟨l,hl⟩
    have hq : q.compLpL 2 μ z = F l := by
      apply Lp.ext
      filter_upwards [q.coeFn_compLpL z,hz] with t h₁ h₂
      rw [h₁,show z t = f t from h₂]
      rfl
    have h := ((q.compLpL 2 μ).continuous.tendsto z).comp hL
    rw [hq] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by
      change q.compLpL 2 μ (continuousTimeL2 (hWc n)) = continuousTimeL2 (hG n l)
      apply Lp.ext
      filter_upwards [q.coeFn_compLpL (continuousTimeL2 (hWc n)),
        continuousTimeL2_ae (hWc n),continuousTimeL2_ae (hG n l)] with t h₁ h₂ h₃
      rw [h₁,h₂,h₃]
      simp only [G,dif_pos hl,q]

end ChaplyginBlowup
