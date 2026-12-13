import ChaplyginBlowup.FiniteJacobiBesselValueGraph
import ChaplyginBlowup.JacobiBesselClosedPathGraph

/-! Read the finite Bessel source graph using the true first time
derivatives of its closed-slab coefficients. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 14500000 in
theorem exists_finiteJacobiBesselValueGraph_readout_of_closedPaths {T a R : ℝ} (hT : 0 < T)
    {v : SpaceTime → Space} (i : Fin 3)
    (X Q : Fin 3 → H1 (E := L²c) T)
    (hX₀ : ∀ j, trace hT (X j) (leftEndpoint hT.le) = 0)
    (hQ₀ : ∀ j, trace hT (Q j) (leftEndpoint hT.le) = 0)
    (F D : (Bool × Fin 3) → Icc (0:ℝ) T → Space →ᵇ (ℂ →L[ℝ] ℂ))
    (hF : ∀ j, Continuous (F j)) (hD : ∀ j, Continuous (D j)) :
    let τ := timeMeasure T
    let f := jacobiBesselValueCoefficient a R v i
    let A (j : Bool × Fin 3) (y : SpaceTime) := f j y • ContinuousLinearMap.id ℝ ℂ
    let C (t : ℝ) (j : Fin 3) (x : Space) := (f (true,j) (t,x) : ℂ)
    let g (t : ℝ) (x : Space) := (f (false,0) (t,x) : ℂ)
    let Ct (t : ℝ) (j : Fin 3) (x : Space) := ((directional (1,0) (f (true,j)) (t,x) : ℝ) : ℂ)
    let gt (t : ℝ) (x : Space) := ((directional (1,0) (f (false,0)) (t,x) : ℝ) : ℂ)
    ∀ (B : (Bool × Fin 3) → SpaceTime → ℂ →L[ℝ] ℂ),
    (∀ j t x, F j t x = A j (t,x)) → (∀ j t x, D j t x = B j (t,x)) →
    (∀ j (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => A j (s,x))
      (B j (t,x)) (Icc 0 T) (t:ℝ)) →
    (∀ j, ContDiffOn ℝ 1 (f j) (Ioo 0 T ×ˢ (univ : Set Space))) →
    ∀ (hC : ∀ t j, MemLp (C t j) ⊤ (volume : Measure Space))
      (hCt : ∀ t j, MemLp (Ct t j) ⊤ (volume : Measure Space))
      (hg : ∀ t, MemLp (g t) ⊤ (volume : Measure Space))
      (hgt : ∀ t, MemLp (gt t) ⊤ (volume : Measure Space)),
    ∃ W : H1 (E := L²c) T, trace hT W (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂τ,
        (W : Graph T L²c).fst t =
          (∑ j, scalarCoefficientL2 (hC t j) ((X j : Graph T L²c).fst t))+
            scalarCoefficientL2 (hg t) (∑ j, (Q j : Graph T L²c).fst t) ∧
        (W : Graph T L²c).snd t =
          (∑ j, (scalarCoefficientL2 (hCt t j) ((X j : Graph T L²c).fst t)+
            scalarCoefficientL2 (hC t j) ((X j : Graph T L²c).snd t)))+
          (scalarCoefficientL2 (hgt t) (∑ j, (Q j : Graph T L²c).fst t)+
            scalarCoefficientL2 (hg t) (∑ j, (Q j : Graph T L²c).snd t)) := by
  intro τ f A C g Ct gt B hFrep hDrep hRate hSmooth hC hCt hg hgt
  obtain ⟨W,hW,hDW,hW₀⟩ := exists_jacobiBesselValue_graph_of_closedPaths hT A B X Q hX₀ hQ₀
    F D hF hD hFrep hDrep hRate
  refine ⟨W,hW₀,?_⟩
  filter_upwards [ae_timeInterior T,hW,hDW] with t ht hVal hDer
  have hAVal (j : Bool × Fin 3) (x : Space) (u : ℂ) :
      A j (t,x) u = (if j.1 then C t j.2 x else g t x)*u := by
    rcases j with ⟨b,j⟩
    cases b with
    | false =>
      change (f (false,j) (t,x) • ContinuousLinearMap.id ℝ ℂ) u = g t x*u
      rw [smul_apply,id_apply,Complex.real_smul] <;> rfl
    | true =>
      change (f (true,j) (t,x) • ContinuousLinearMap.id ℝ ℂ) u = C t j x*u
      rw [smul_apply,id_apply,Complex.real_smul]
  have hADer (j : Bool × Fin 3) (x : Space) (u : ℂ) :
      B j (t,x) u = (if j.1 then Ct t j.2 x else gt t x)*u := by
    have hO : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
    have hx : (t,x) ∈ Ioo 0 T ×ˢ (univ : Set Space) := ⟨ht,mem_univ x⟩
    have hD := ((hSmooth j).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
    have hRate' : HasDerivAt (fun s => A j (s,x)) (B j (t,x)) t :=
      (hRate j ⟨t,Ioo_subset_Icc_self ht⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hAt : DifferentiableAt ℝ (A j) (t,x) :=
      (hD.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).differentiableAt
    have hEq := hRate'.unique (hasDerivAt_timeSlice (z := (t,x)) hAt)
    have he : B j (t,x) = directional (1,0) (f j) (t,x) • ContinuousLinearMap.id ℝ ℂ := by
      rw [hEq]
      change fderiv ℝ (fun y => f j y • ContinuousLinearMap.id ℝ ℂ) (t,x) (1,0) = _
      have hAD := hD.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)
      exact congrArg (fun L : SpaceTime →L[ℝ] (ℂ →L[ℝ] ℂ) => L (1,0)) hAD.fderiv
    rw [he,smul_apply,id_apply,Complex.real_smul]
    rcases j with ⟨b,j⟩
    cases b
    · have hg' : f (false,j) = f (false,0) := rfl
      simp only [hg',gt,Bool.false_eq_true,ite_false]
    · rfl
  let U (j : Bool × Fin 3) := if j.1 then X j.2 else Q j.2
  have hValueGraph (j : Bool × Fin 3) (x : Space) :
      A j (t,x) ((U j : Graph T L²c).fst t x) =
        (if j.1 then C t j.2 x*(X j.2 : Graph T L²c).fst t x
          else g t x*(Q j.2 : Graph T L²c).fst t x) := by
    rw [hAVal]
    cases h : j.1 <;> simp only [h,U,Bool.false_eq_true,ite_false,ite_true]
  have hDerivativesGraph (j : Bool × Fin 3) (x : Space) :
      B j (t,x) ((U j : Graph T L²c).fst t x)+
        A j (t,x) ((U j : Graph T L²c).snd t x) =
      (if j.1 then Ct t j.2 x*(X j.2 : Graph T L²c).fst t x+C t j.2 x*(X j.2 : Graph T L²c).snd t x
        else gt t x*(Q j.2 : Graph T L²c).fst t x+g t x*(Q j.2 : Graph T L²c).snd t x) := by
    rw [hADer,hAVal]
    cases h : j.1 <;> simp only [h,U,Bool.false_eq_true,ite_false,ite_true]
  exact finiteJacobiBesselGraph_slice (C t) (Ct t) (g t) (gt t) (hC t) (hCt t) (hg t) (hgt t)
    (fun j => (X j : Graph T L²c).fst t) (fun j => (Q j : Graph T L²c).fst t)
    (fun j => (X j : Graph T L²c).snd t) (fun j => (Q j : Graph T L²c).snd t)
    ((W : Graph T L²c).fst t) ((W : Graph T L²c).snd t)
    (hVal.mono fun x hx => by
      change (W : Graph T L²c).fst t x = ∑ j : Bool × Fin 3,
        A j (t,x) ((U j : Graph T L²c).fst t x) at hx
      rw [hx]
      simp only [hValueGraph,Fintype.sum_prod_type,Fintype.sum_bool,Prod.fst,Prod.snd,
        Bool.false_eq_true,ite_false,ite_true] <;> abel)
    (hDer.mono fun x hx => by
      change (W : Graph T L²c).snd t x = ∑ j : Bool × Fin 3,
        (B j (t,x) ((U j : Graph T L²c).fst t x)+
          A j (t,x) ((U j : Graph T L²c).snd t x)) at hx
      rw [hx]
      simp only [hDerivativesGraph,Fintype.sum_prod_type,Fintype.sum_bool,Prod.fst,Prod.snd,
        Bool.false_eq_true,ite_false,ite_true] <;> abel)

end ChaplyginBlowup.Acoustic
