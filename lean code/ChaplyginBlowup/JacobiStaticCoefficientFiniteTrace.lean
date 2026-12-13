import ChaplyginBlowup.FiniteTraceSpatialMultiplier
import ChaplyginBlowup.JacobiBesselValueFiniteRegularity
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.JacobiRegularVelocityFromBackground

/-! The static Jacobi row has the actual continuous high-order spatial
trace. Its skew part is a spatial derivative of the velocity, and its
weight part is multiplication by the fixed logarithmic weight. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
local notation "μ" => (volume : Measure Space)
local notation "L²v" => HilbertSpatialL2 Space

set_option maxHeartbeats 16000000 in
theorem exists_jacobiStaticCoefficient_finiteTrace_slices {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x))))
    (m : ℕ) (V : List Space → Trace T L²v)
    (hV : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => V l t))
    (hV₀ : ∀ t, ∀ᵐ x ∂μ, V [] t x = v (t,x)) :
    ∃ C : Fin 3 → Fin 3 → List Space → Trace T ScalarL2,
      (∀ i j t, HasSpatialWeakDerivativesTo m (fun l => C i j l t)) ∧
      ∀ i j t (l : List Space), l.length ≤ m →
        (C i j l t : Space → ℝ) =ᵐ[μ] orderedDerivative l
          (fun x => jacobiBesselValueCoefficient a R v i (true,j) (t,x)) := by
  let I := Icc (0:ℝ) T
  let g := conjugatingLogGradient a R
  let p (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  let U (i : Fin 3) (l : List Space) : Trace T ScalarL2 :=
    ((p i).compLpL 2 μ).compLeftContinuous ℝ _ (V l)
  have hVs (t : I) := hv t
  have hVrep (t : I) (l : List Space) (hl : l.length ≤ m+1) :
      (V l t : Space → Space) =ᵐ[μ] orderedDerivative l (fun x : Space => v (t,x)) := by
    induction l with
    | nil => exact hV₀ t
    | cons e l ih =>
      have hlen : l.length < m+1 := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      have hd := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hVs t).contDiffOn)
      exact (hV t l e hlen).ae_eq_fderiv_of_contDiff hd (ih hlen.le)
  have hU (i : Fin 3) (t : I) : HasSpatialWeakDerivativesTo (m+1) (fun l => U i l t) :=
    fun l e hl => (hV t l e hl).compLpL (p i)
  have hUrep (i : Fin 3) (t : I) (l : List Space) (hl : l.length ≤ m+1) :
      (U i l t : Space → ℝ) =ᵐ[μ] fun x => orderedDerivative l (fun x : Space => v (t,x)) x i := by
    filter_upwards [(p i).coeFn_compLpL (V l t),hVrep t l hl] with x hu hvx
    change U i l t x = p i (V l t x) at hu
    rw [hu,hvx]
    rfl
  let L (i : Fin 3) : Space →L[ℝ] ℝ →L[ℝ] ℝ :=
    (toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ)).comp (p i)
  let A (i : Fin 3) (_ : I) := L i ∘ g
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hA (i : Fin 3) (t : I) : ContDiff ℝ ∞ (A i t) := (L i).contDiff.comp hg
  obtain ⟨B,hB,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hCap (i : Fin 3) (l : List Space) (x : Space) :
      ‖orderedDerivative l (L i ∘ g) x‖ ≤ ‖L i‖*B l := by
    rw [orderedDerivative_map isOpen_univ l (L i) hg.contDiffOn (mem_univ x)]
    exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB l x) (norm_nonneg _))
  have hAcont (i : Fin 3) : HasContinuousBoundedSpatialDerivativesTo m (A i) :=
    HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent (L i ∘ g)
      ((L i).contDiff.comp hg) (fun l _ => ⟨‖L i‖*B l,hCap i l⟩)
  choose P hP hP₀ using fun i : Fin 3 =>
    exists_finite_trace_spatialJets_of_continuousMultiplier m (A i) (hA i) (hAcont i)
      (U i) (fun t l e hl => hU i t l e (hl.trans_le (Nat.le_succ m)))
  let Q (l : List Space) : Trace T ScalarL2 := ∑ k,P k l
  have hQ (t : I) : HasSpatialWeakDerivativesTo m (fun l => Q l t) := by
    intro l e hl φ
    simp only [Q,ContinuousMap.sum_apply,sum_inner,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => hP k t l e hl φ)
  have hQrep (t : I) : (Q [] t : Space → ℝ) =ᵐ[μ] fun x => ⟪v (t,x),g x⟫ := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k => P k [] t),
      ae_all_iff.mpr (fun k => hP₀ k t),ae_all_iff.mpr (fun k => hUrep k t [] (Nat.zero_le _))]
      with x hs hp hu
    change Q [] t x = ∑ k,P k [] t x at hs
    rw [hs,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp k,hu k]
    simp only [A,L,Function.comp_apply,comp_apply,toSpanSingleton_apply,smul_apply,id_apply,
      orderedDerivative,Real.inner_apply,smul_eq_mul,mul_comm] <;> rfl
  let C (i j : Fin 3) (l : List Space) : Trace T ScalarL2 :=
    U i (l++[axis j])-U j (l++[axis i])-(axis j i) • Q l
  have hC (i j : Fin 3) (t : I) : HasSpatialWeakDerivativesTo m (fun l => C i j l t) := by
    intro l e hl
    change IsSpatialWeakDerivative e
      (U i (l++[axis j]) t-U j (l++[axis i]) t-(axis j i) • Q l t)
      (U i ((e::l)++[axis j]) t-U j ((e::l)++[axis i]) t-(axis j i) • Q (e::l) t)
    have hScale : IsSpatialWeakDerivative e ((axis j i) • Q l t) ((axis j i) • Q (e::l) t) := by
      intro φ
      simp only [real_inner_smul_left,hQ t l e hl φ,mul_neg]
    exact ((hU i t (l++[axis j]) e (by simp only [List.length_append,List.length_singleton]; omega)).sub
      (hU j t (l++[axis i]) e (by simp only [List.length_append,List.length_singleton]; omega))).sub hScale
  have hC₀ (i j : Fin 3) (t : I) : (C i j [] t : Space → ℝ) =ᵐ[μ]
      fun x => jacobiBesselValueCoefficient a R v i (true,j) (t,x) := by
    filter_upwards [hUrep i t [axis j] (by simp),hUrep j t [axis i] (by simp),hQrep t,
      Lp.coeFn_sub (U i [axis j] t) (U j [axis i] t),
      Lp.coeFn_smul (axis j i) (Q [] t),
      Lp.coeFn_sub (U i [axis j] t-U j [axis i] t) ((axis j i) • Q [] t)]
      with x h₁ h₂ hq hs hsm hs'
    change (U i [axis j] t-U j [axis i] t-(axis j i) • Q [] t) x = _
    have hAdj : ((velocityJacobian v (t,x)).adjoint (axis j)) i =
        (velocityJacobian v (t,x) (axis i)) j := by
      rw [← Newtonian.inner_axis,adjoint_inner_left,real_inner_comm,Newtonian.inner_axis]
    rw [show (U i [axis j] t-U j [axis i] t-(axis j i) • Q [] t) x =
      (U i [axis j] t-U j [axis i] t) x-((axis j i) • Q [] t) x from hs',
      show (U i [axis j] t-U j [axis i] t) x = U i [axis j] t x-U j [axis i] t x from hs,
      show ((axis j i) • Q [] t) x = (axis j i) • (Q [] t x) from hsm,h₁,h₂,hq]
    simp only [velocityJacobian] at hAdj
    simp only [jacobiBesselValueCoefficient,velocitySkew,if_true,sub_apply,PiLp.sub_apply,
      orderedDerivative,directional,velocityJacobian,g,smul_eq_mul,mul_comm,hAdj]
  refine ⟨C,hC,?_⟩
  intro i j t l hl
  let f (x : Space) := jacobiBesselValueCoefficient a R v i (true,j) (t,x)
  have hf : ContDiff ℝ ∞ f :=
    jacobiBesselValueCoefficient_contDiff_slice (hVs t) a hR i (true,j)
  induction l with
  | nil => exact hC₀ i j t
  | cons e l ih =>
    have hlen : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    have hd := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
    exact (hC i j t l e hlen).ae_eq_fderiv_of_contDiff hd (ih hlen.le)

set_option maxHeartbeats 2000000 in
theorem exists_jacobiStaticCoefficient_finiteTrace {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (m : ℕ) (V : List Space → Trace T L²v)
    (hV : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => V l t))
    (hV₀ : ∀ t, ∀ᵐ x ∂μ, V [] t x = v (t,x)) :
    ∃ C : Fin 3 → Fin 3 → List Space → Trace T ScalarL2,
      (∀ i j t, HasSpatialWeakDerivativesTo m (fun l => C i j l t)) ∧
      ∀ i j t (l : List Space), l.length ≤ m →
        (C i j l t : Space → ℝ) =ᵐ[μ] orderedDerivative l
          (fun x => jacobiBesselValueCoefficient a R v i (true,j) (t,x)) := by
  have hVs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact exists_jacobiStaticCoefficient_finiteTrace_slices (a := a) hT hR hVs m V hV hV₀

end ChaplyginBlowup.Acoustic
