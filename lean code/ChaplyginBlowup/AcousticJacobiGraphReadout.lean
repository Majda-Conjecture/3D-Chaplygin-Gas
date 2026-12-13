import ChaplyginBlowup.AcousticBesselRemainderL2

/-! The products giving the Jacobi time graph are read in the exact
two-source distributional identity from the same acoustic fields. -/

noncomputable section

open Filter MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv ENNReal

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "L²" => SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

private theorem besselGradient_sum_smul (a : Space → ℂ) (q : Fin 3 → Dist) :
    (∑ j : Fin 3, smulLeftCLM ℂ a (∂_{axis j} (physicalBesselDist (q j)))) =
      smulLeftCLM ℂ a (physicalBesselDist (∑ j : Fin 3, ∂_{axis j} (q j))) := by
  simp only [map_sum,physicalBesselDist_lineDeriv_comm]

set_option maxHeartbeats 10000000 in
theorem weightedJacobiValueSource_read_graph
    (C dC : Fin 3 → Space → ℂ) (g dg : Space → ℂ)
    (hC : ∀ j, boundedSobolevCoefficient 0 (C j))
    (hdC : ∀ j, boundedSobolevCoefficient 0 (dC j))
    (hg : boundedSobolevCoefficient 0 g) (hdg : boundedSobolevCoefficient 0 dg)
    (X Q dX dQ : Fin 3 → L²) (z dz : Dist) (q dq : Fin 3 → Dist)
    (hX : ∀ j, D (X j) = ∂_{axis j} (physicalBesselDist z))
    (hdX : ∀ j, D (dX j) = ∂_{axis j} (physicalBesselDist dz))
    (hQ : ∀ j, D (Q j) = ∂_{axis j} (physicalBesselDist (q j)))
    (hdQ : ∀ j, D (dQ j) = ∂_{axis j} (physicalBesselDist (dq j)))
    (W dW : L²) :
    let a (j : Bool × Fin 3) := if j.1 then C j.2 else g
    let da (j : Bool × Fin 3) := if j.1 then dC j.2 else dg
    let U (j : Bool × Fin 3) := if j.1 then X j.2 else Q j.2
    let dU (j : Bool × Fin 3) := if j.1 then dX j.2 else dQ j.2
    (∀ᵐ x ∂(volume : Measure Space), W x = ∑ j, a j x*U j x) →
    (∀ᵐ x ∂(volume : Measure Space), dW x = ∑ j, (da j x*U j x+a j x*dU j x)) →
    D W = (∑ j, smulLeftCLM ℂ (C j) (∂_{axis j} (physicalBesselDist z)))+
      smulLeftCLM ℂ g (physicalBesselDist (∑ j, ∂_{axis j} (q j))) ∧
      D dW = (∑ j, (smulLeftCLM ℂ (dC j) (∂_{axis j} (physicalBesselDist z))+
        smulLeftCLM ℂ (C j) (∂_{axis j} (physicalBesselDist dz))))+
      (smulLeftCLM ℂ dg (physicalBesselDist (∑ j, ∂_{axis j} (q j)))+
        smulLeftCLM ℂ g (physicalBesselDist (∑ j, ∂_{axis j} (dq j)))) := by
  intro a da U dU hW hdW
  have ha (j : Bool × Fin 3) : boundedSobolevCoefficient 0 (a j) := by
    rcases j with ⟨b,j⟩
    cases b
    · exact hg
    · exact hC j
  have hda (j : Bool × Fin 3) : boundedSobolevCoefficient 0 (da j) := by
    rcases j with ⟨b,j⟩
    cases b
    · exact hdg
    · exact hdC j
  have hD := finiteCoefficientL2_toDist_of_ae a U W (fun j => (ha j [] (by decide)).1)
    (fun j => (ha j [] (by decide)).2) hW
  let b (k : Bool × (Bool × Fin 3)) := if k.1 then da k.2 else a k.2
  let J (k : Bool × (Bool × Fin 3)) := if k.1 then U k.2 else dU k.2
  have hb (k : Bool × (Bool × Fin 3)) : boundedSobolevCoefficient 0 (b k) := by
    rcases k with ⟨p,k⟩
    cases p
    · exact ha k
    · exact hda k
  have hW' : ∀ᵐ x ∂(volume : Measure Space), dW x = ∑ k, b k x*J k x := by
    filter_upwards [hdW] with x hx
    rw [hx,Finset.sum_add_distrib]
    conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [b,J,ite_true,ite_false,Bool.false_eq_true] <;> abel
  have hD' := finiteCoefficientL2_toDist_of_ae b J dW (fun k => (hb k [] (by decide)).1)
    (fun k => (hb k [] (by decide)).2) hW'
  constructor
  · rw [hD,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [a,U,ite_true,ite_false,Bool.false_eq_true,hX,hQ,besselGradient_sum_smul]
  · rw [hD',Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [b,J,ite_true,ite_false,Bool.false_eq_true]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,a,da,U,dU,ite_true,ite_false,Bool.false_eq_true,
      hX,hdX,hQ,hdQ,besselGradient_sum_smul,Finset.sum_add_distrib]
    abel

set_option maxHeartbeats 8200000 in
theorem weightedJacobiForce_toDist_of_slice (C : Fin 3 → Space → ℂ) (g : Space → ℂ)
    (hC : ∀ j, boundedSobolevCoefficient 0 (C j)) (hg : boundedSobolevCoefficient 0 g)
    (G F y : L²) (q : Fin 3 → L²)
    (hG : ∀ᵐ x ∂(volume : Measure Space),
      G x = F x-(∑ j, C j x*q j x)-g x*y x) :
    D G = D F-(∑ j, smulLeftCLM ℂ (C j) (D (q j)))-smulLeftCLM ℂ g (D y) := by
  let P := scalarCoefficientL2 (hg [] (by decide)).2 y
  let A := F-G-P
  have hA : ∀ᵐ x ∂(volume : Measure Space), A x = ∑ j, C j x*q j x := by
    filter_upwards [hG,Lp.coeFn_sub F G,Lp.coeFn_sub (F-G) P,scalarCoefficientL2_ae (hg [] (by decide)).2 y]
      with x ht hFG hA hP
    change (F-G) x = F x-G x at hFG
    rw [show A x = (F-G) x-P x from hA,hFG,ht,show P x = g x*y x from hP]
    abel
  have he := finiteCoefficientL2_toDist_of_ae C q A
    (fun j => (hC j [] (by decide)).1) (fun j => (hC j [] (by decide)).2) hA
  change D (F-G-P) = _ at he
  have hP : D P = smulLeftCLM ℂ g (D y) :=
    scalarCoefficientL2_toDist (hg [] (by decide)).1 (hg [] (by decide)).2 y
  rw [map_sub,map_sub,hP] at he
  rw [← he]
  abel

set_option maxHeartbeats 11000000 in
theorem weightedJacobiForce_slice_eq_materialGraph
    {v : Fin 3 → Space → ℂ} {C dC : Fin 3 → Fin 3 → Space → ℂ}
    {g dg : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hv' : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (hC : ∀ i j, (C i j).HasTemperateGrowth)
    (hdC : ∀ i j, (dC i j).HasTemperateGrowth)
    (hCx : ∀ i j k : Fin 3, (partialCoeff (axis k) (C i j)).HasTemperateGrowth)
    (hg : ∀ i, (g i).HasTemperateGrowth)
    (hdg : ∀ i, (dg i).HasTemperateGrowth)
    (hgx : ∀ i k : Fin 3, (partialCoeff (axis k) (g i)).HasTemperateGrowth)
    (z dz r y : Dist) (q dq F H : Fin 3 → Dist)
    (hMass : dz+advectionDist v z = (∑ j, ∂_{axis j} (q j))+r)
    (hCurl : ∀ i j, ∂_{axis i} (q j) = ∂_{axis j} (q i))
    (hMomentum : ∀ i, dq i+advectionDist v (q i) = ∂_{axis i} y+H i)
    (i : Fin 3) (W dW G G₀ : L²)
    (hW : D W = weightedJacobiValueSource C g z q i)
    (hdW : D dW =
      (∑ j, (smulLeftCLM ℂ (dC i j) (∂_{axis j} (physicalBesselDist z))+
        smulLeftCLM ℂ (C i j) (∂_{axis j} (physicalBesselDist dz))))+
      (smulLeftCLM ℂ (dg i) (physicalBesselDist (∑ j, ∂_{axis j} (q j)))+
        smulLeftCLM ℂ (g i) (physicalBesselDist (∑ j, ∂_{axis j} (dq j)))))
    (hF : D G = F i-(∑ j, smulLeftCLM ℂ (C i j) (q j))-smulLeftCLM ℂ (g i) y)
    (hF₀ : D G₀ = weightedJacobiRegularSource v C
        (fun j k => dC j k+∑ l, partialCoeff (axis l) (C j k)*(v l))
        g (fun j => dg j+∑ l, partialCoeff (axis l) (g j)*(v l)) z r y q F H i) :
    D (G-G₀) = D dW+advectionDist v (D W) := by
  have h := weightedJacobiForce_material_split hv hv' hC hdC hCx hg hdg hgx z dz r y q dq F H
    hMass hCurl hMomentum i
  dsimp only at h
  let DC (j k : Fin 3) (x : Space) :=
    dC j k x+∑ l, partialCoeff (axis l) (C j k) x*v l x
  let Dg (j : Fin 3) (x : Space) := dg j x+∑ l, partialCoeff (axis l) (g j) x*v l x
  conv at h =>
    rhs
    arg 1
    change weightedJacobiRegularSource v C DC g Dg z r y q F H i
  have hDC : (fun j k => dC j k+∑ l, partialCoeff (axis l) (C j k)*(v l)) = DC := by
    funext j k x
    simp only [DC,Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
  have hDg : (fun j => dg j+∑ l, partialCoeff (axis l) (g j)*(v l)) = Dg := by
    funext j x
    simp only [Dg,Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
  rw [hDC,hDg] at hF₀
  change D G = _ at hF
  rw [map_sub,hF,h,hW,hdW,hF₀]
  abel

end ChaplyginBlowup.Sobolev
