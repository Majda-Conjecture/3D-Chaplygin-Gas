import ChaplyginBlowup.AcousticJacobiBesselReadout

/-! Two-source graph products with finite coefficient data. The exact
L² equalities expose both the value and its weak time derivative. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 11500000 in
theorem finiteJacobiBesselGraph_slice (C Ct : Fin 3 → Space → ℂ) (g gt : Space → ℂ)
    (hC : ∀ j, MemLp (C j) ⊤ (volume : Measure Space))
    (hCt : ∀ j, MemLp (Ct j) ⊤ (volume : Measure Space))
    (hg : MemLp g ⊤ (volume : Measure Space)) (hgt : MemLp gt ⊤ (volume : Measure Space))
    (X Q Xd Qd : Fin 3 → L²c) (W Wd : L²c)
    (hW : ∀ᵐ x ∂(volume : Measure Space), W x =
      (∑ j, C j x*X j x)+(∑ j, g x*Q j x))
    (hWd : ∀ᵐ x ∂(volume : Measure Space), Wd x =
      (∑ j, (Ct j x*X j x+C j x*Xd j x))+(∑ j, (gt x*Q j x+g x*Qd j x))) :
    W = (∑ j, scalarCoefficientL2 (hC j) (X j))+scalarCoefficientL2 hg (∑ j, Q j) ∧
    Wd = (∑ j, (scalarCoefficientL2 (hCt j) (X j)+scalarCoefficientL2 (hC j) (Xd j)))+
      (scalarCoefficientL2 hgt (∑ j, Q j)+scalarCoefficientL2 hg (∑ j, Qd j)) := by
  constructor
  · let P (j : Fin 3) := scalarCoefficientL2 (hC j) (X j)
    let R := scalarCoefficientL2 hg (∑ j, Q j)
    change W = (∑ j, P j)+R
    apply Lp.ext
    filter_upwards [hW,Lp.coeFn_add (∑ j, P j) R,Lp.coeFn_fun_finsetSum Finset.univ P,
      ae_all_iff.mpr (fun j : Fin 3 => scalarCoefficientL2_ae (hC j) (X j)),
      scalarCoefficientL2_ae hg (∑ j, Q j),Lp.coeFn_fun_finsetSum Finset.univ Q] with x h hAdd hSum hp hR hQ
    change ((∑ j, P j)+R) x = (∑ j, P j) x+R x at hAdd
    rw [h,hAdd,hSum,show R x = _ from hR,hQ,Finset.mul_sum]
    exact congrArg (fun q : ℂ => q+∑ j, g x*Q j x) (Finset.sum_congr rfl (fun j _ => (hp j).symm))
  · let P (j : Fin 3) := scalarCoefficientL2 (hCt j) (X j)+scalarCoefficientL2 (hC j) (Xd j)
    let R := scalarCoefficientL2 hgt (∑ j, Q j)
    let S := scalarCoefficientL2 hg (∑ j, Qd j)
    change Wd = (∑ j, P j)+(R+S)
    apply Lp.ext
    have hP (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), P j x = Ct j x*X j x+C j x*Xd j x := by
      filter_upwards [Lp.coeFn_add (scalarCoefficientL2 (hCt j) (X j)) (scalarCoefficientL2 (hC j) (Xd j)),
        scalarCoefficientL2_ae (hCt j) (X j),scalarCoefficientL2_ae (hC j) (Xd j)] with x hA h₀ h₁
      change P j x = scalarCoefficientL2 (hCt j) (X j) x+scalarCoefficientL2 (hC j) (Xd j) x at hA
      rw [hA,h₀,h₁]
    filter_upwards [hWd,Lp.coeFn_add (∑ j, P j) (R+S),Lp.coeFn_add R S,Lp.coeFn_fun_finsetSum Finset.univ P,
      ae_all_iff.mpr hP,scalarCoefficientL2_ae hgt (∑ j, Q j),scalarCoefficientL2_ae hg (∑ j, Qd j),
      Lp.coeFn_fun_finsetSum Finset.univ Q,Lp.coeFn_fun_finsetSum Finset.univ Qd] with x h hAdd hRS hSum hp hR hS hQ hQd
    change ((∑ j, P j)+(R+S)) x = (∑ j, P j) x+(R+S) x at hAdd
    change (R+S) x = R x+S x at hRS
    rw [h,hAdd,hRS,hSum,show R x = _ from hR,show S x = _ from hS,hQ,hQd,Finset.mul_sum,Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun j _ => (hp j).symm)) Finset.sum_add_distrib

set_option maxHeartbeats 14500000 in
theorem exists_finiteJacobiBesselValueGraph_readout {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (i : Fin 3)
    (X Q : Fin 3 → H1 (E := L²c) T)
    (hX₀ : ∀ j, trace hT (X j) (leftEndpoint hT.le) = 0)
    (hQ₀ : ∀ j, trace hT (Q j) (leftEndpoint hT.le) = 0)
    {B B₁ : ℝ} (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) :
    let τ := timeMeasure T
    let f := jacobiBesselValueCoefficient a R v i
    let A (j : Bool × Fin 3) (y : SpaceTime) := f j y • ContinuousLinearMap.id ℝ ℂ
    let C (t : ℝ) (j : Fin 3) (x : Space) := (f (true,j) (t,x) : ℂ)
    let g (t : ℝ) (x : Space) := (f (false,0) (t,x) : ℂ)
    let Ct (t : ℝ) (j : Fin 3) (x : Space) := ((directional (1,0) (f (true,j)) (t,x) : ℝ) : ℂ)
    let gt (t : ℝ) (x : Space) := ((directional (1,0) (f (false,0)) (t,x) : ℝ) : ℂ)
    (∀ j y, y ∈ Icc 0 T ×ˢ (univ : Set Space) → ‖A j y‖ ≤ B) →
    (∀ j y, y ∈ Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A j) y‖ ≤ B₁) →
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
  intro τ f A C g Ct gt hA hA₁ hC hCt hg hgt
  obtain ⟨W,hW,hDW,hW₀⟩ := exists_jacobiBesselValue_graph hT hR hv i X Q hX₀ hQ₀ hB hB₁ hA hA₁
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
      directional (1,0) (A j) (t,x) u = (if j.1 then Ct t j.2 x else gt t x)*u := by
    have hSmooth : ContDiffOn ℝ ∞ (f j) (Ioo 0 T ×ˢ (univ : Set Space)) :=
      (jacobiBesselValueCoefficient_contDiffOn_cylinder
      (uniqueDiffOn_Icc hT) hv a hR i j).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hO : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
    have hx : (t,x) ∈ Ioo 0 T ×ˢ (univ : Set Space) := ⟨ht,mem_univ x⟩
    have hD := (hSmooth.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have he : directional (1,0) (A j) (t,x) = directional (1,0) (f j) (t,x) • ContinuousLinearMap.id ℝ ℂ := by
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
      directional (1,0) (A j) (t,x) ((U j : Graph T L²c).fst t x)+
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
        (directional (1,0) (A j) (t,x) ((U j : Graph T L²c).fst t x)+
          A j (t,x) ((U j : Graph T L²c).snd t x)) at hx
      rw [hx]
      simp only [hDerivativesGraph,Fintype.sum_prod_type,Fintype.sum_bool,Prod.fst,Prod.snd,
        Bool.false_eq_true,ite_false,ite_true] <;> abel)

end ChaplyginBlowup.Acoustic
