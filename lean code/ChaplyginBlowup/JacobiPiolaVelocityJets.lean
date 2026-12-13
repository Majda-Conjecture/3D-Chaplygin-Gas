import ChaplyginBlowup.PiolaJacobiOriginalRegularity
import ChaplyginBlowup.SlabOrderedSpatialCoefficients
import ChaplyginBlowup.JacobiLabelFixedEquation
import ChaplyginBlowup.LagrangianCoefficientSmoothness

/-! All finite label derivatives are taken on the same physical Jacobi
solution. The coefficient and source multipliers are the actual
kinetic, drift and mass-scaled Jacobian fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 22000000 in
theorem exists_jacobiPiolaVelocity_spatialJets {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (n : ℕ) {O V : Set SpaceTime} (hO : IsOpen O) (hV : IsOpen V)
    (hS : (slabInterior T : Set SpaceTime) ⊆ O)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hb : ContDiffOn ℝ ∞ b V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2) (y : TimeL2 T SpatialL2) :
    let S : Set SpaceTime := slabInterior T
    let M := massScaledFlowJacobian X ρ
    let C (z : SpaceTime) := (M z).adjoint
    let E (z : SpaceTime) := (M z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z) (velocityJacobian X z)
      (velocityJacobian v (flowLift X z)) (b (flowLift X z))
    let derivative (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    ActsAsSlabCoefficient U M →
    ActsAsSlabCoefficient U.adjoint C →
    ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) E →
    ActsAsSlabCoefficient (U.adjoint.comp U) G →
    ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint-J+B).comp U)) D →
    (∀ F ∈ ({M,C,E,G,D} : Set (SpaceTime → Space →L[ℝ] Space)),
      (∀ l : List Space, l.length ≤ n → ∃ M₀ : ℝ≥0, ∀ z ∈ S, ‖derivative F l z‖ ≤ M₀) ∧
      (∀ l : List Space, l.length < n → ∃ M₁ : ℝ≥0,
        ∀ z ∈ S, ‖(fderiv ℝ (derivative F l) z).comp (inr ℝ ℝ Space)‖ ≤ M₁)) →
    let W := meanZeroTimeSubspace hT.le PiolaSolenoidal
    (∀ z ∈ W, κ*‖z‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B z,z⟫) →
    y ∈ W → W.starProjection (piolaJacobiOperator hT.le U J B y) =
      W.starProjection (piolaJacobiSource hT.le U J g₀ g₁) →
    ∀ (f₀ f₁ : List Space → spaceFirstL2 T),
    f₀ [] = slabSpatialSlices T g₀ → f₁ [] = slabSpatialSlices T g₁ →
    HasSpatialWeakDerivativesTo n f₀ → HasSpatialWeakDerivativesTo n f₁ →
    ∃ (p u : List Space → spaceFirstL2 T),
      p [] = slabSpatialSlices T y ∧ u [] = slabSpatialSlices T (U y) ∧
      HasSpatialWeakDerivativesTo n p ∧ HasSpatialWeakDerivativesTo n u ∧
      (∀ l : List Space, l.length ≤ n → p l ∈ slabSpatialPiolaSubspace hT) ∧
      ∃ (G' D' : List Space → SpaceTime → Space →L[ℝ] Space)
        (hG' : ∀ l : List Space, l.length ≤ n → MemLp (G' l) ∞ (labelSlabMeasure T))
        (hD' : ∀ l : List Space, l.length ≤ n → MemLp (D' l) ∞ (labelSlabMeasure T))
        (d₀ d₁ : List Space → spaceFirstL2 T),
        (∀ l, EqOn (G' l) (derivative G l) S) ∧
        (∀ l, EqOn (D' l) (derivative D l) S) ∧
        d₀ [] = slabSpatialSlices T (U.adjoint g₁) ∧
        d₁ [] = slabSpatialSlices T ((U.adjoint.comp J.adjoint) g₁-U.adjoint g₀) ∧
        HasSpatialWeakDerivativesTo n d₀ ∧ HasSpatialWeakDerivativesTo n d₁ ∧
        (∀ l : List Space, l.length ≤ n →
          let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
          let W := slabSpatialPiolaSubspace hT
          let A := piolaSpatialOperatorsTo hT.le n hG' hD'
          W.starProjection (A [] (p l)) =
            W.starProjection (d₀ l+I (d₁ l)-spatialWeakCommutator A p l)) ∧
        ∀ l : List Space, l.length ≤ n →
          κ*‖p l‖ ≤ ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG') p l‖+
            (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD') p l‖ := by
  intro S M C E G D derivative hM hC hE hG hD hReg W hCo hy hEq f₀ f₁ hf₀ hf₁ hf₀r hf₁r
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hAdj {F : SpaceTime → Space →L[ℝ] Space} (hF : ContDiffOn ℝ ∞ F O) :
      ContDiffOn ℝ ∞ (fun z => (F z).adjoint) O :=
    adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF
  have hMs : ContDiffOn ℝ ∞ M O := massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw
  have hCs : ContDiffOn ℝ ∞ C O := hAdj hMs
  have hZ : ContDiffOn ℝ ∞ (flowLift X) O := contDiff_fst.contDiffOn.prodMk hX
  have hJx := velocityJacobian_contDiffOn hO hX
  have hJv := (velocityJacobian_contDiffOn hV hv).comp hZ hMap
  have hE'₀ : ContDiffOn ℝ ∞ E O := hCs.clm_comp (hAdj hJv)
  have hρInv := (lagrangianMass_contDiffOn hO hX hρ hMap).inv (fun z hz => (hw z hz).ne')
  have hG'₀ : ContDiffOn ℝ ∞ G O := hρInv.smul ((hAdj hJx).mul hJx)
  have hb' := (hb.comp hZ hMap).smul
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceTime => (1 : Space →L[ℝ] Space)) O)
  have hD'₀ : ContDiffOn ℝ ∞ D O := hρInv.smul (hAdj (((hAdj hJx).mul
    ((hJv.sub (hAdj hJv)).add hb')).mul hJx))
  have hSmooth (F : SpaceTime → Space →L[ℝ] Space)
      (hF : F ∈ ({M,C,E,G,D} : Set (SpaceTime → Space →L[ℝ] Space))) : ContDiffOn ℝ ∞ F O := by
    simp only [mem_insert_iff,mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    exacts [hMs,hCs,hE'₀,hG'₀,hD'₀]
  have hPrepare (F : SpaceTime → Space →L[ℝ] Space)
      (hF : F ∈ ({M,C,E,G,D} : Set (SpaceTime → Space →L[ℝ] Space))) :=
    exists_orderedSpatialSlabCoefficients n hO hS (hSmooth F hF) (hReg F hF).1 (hReg F hF).2
  have hMCoefficients := hPrepare M (by simp)
  rcases hMCoefficients with ⟨M',hM',hMm,hMb,hMd⟩
  have hCCoefficients := hPrepare C (by simp)
  rcases hCCoefficients with ⟨C',hC',hCm,hCb,hCd⟩
  have hECoefficients := hPrepare E (by simp)
  rcases hECoefficients with ⟨E',hE',hEm,hEb,hEd⟩
  have hGCoefficients := hPrepare G (by simp)
  rcases hGCoefficients with ⟨G',hG',hGm,hGb,hGd⟩
  have hDCoefficients := hPrepare D (by simp)
  rcases hDCoefficients with ⟨D',hD',hDm,hDb,hDd⟩
  have hCRep := actsAsSlabCoefficient_of_eqOn_slabInterior hC (hC' [])
  have hERep := actsAsSlabCoefficient_of_eqOn_slabInterior hE (hE' [])
  have hGRep := actsAsSlabCoefficient_of_eqOn_slabInterior hG (hG' [])
  have hDRep := actsAsSlabCoefficient_of_eqOn_slabInterior hD (hD' [])
  have hMRep := actsAsSlabCoefficient_of_eqOn_slabInterior hM (hM' [])
  have hPMultipliers := exists_slabCoefficientDerivativeMultipliers n C' hCb
    (fun l _ => hCm l) hCd
  rcases hPMultipliers with ⟨P,hP,hPderiv⟩
  have hQMultipliers := exists_slabCoefficientDerivativeMultipliers n E' hEb
    (fun l _ => hEm l) hEd
  rcases hQMultipliers with ⟨Q,hQ,hQderiv⟩
  have hRMultipliers := exists_slabCoefficientDerivativeMultipliers n M' hMb
    (fun l _ => hMm l) hMd
  rcases hRMultipliers with ⟨R,hR,hRderiv⟩
  have hGD (l : List Space) (hl : l.length < n) (e : Space) :
      ∃ CG CD : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, LipschitzWith CG (fun a : Space => G' l (t,a))) ∧
        (∀ᵐ t ∂timeMeasure T, LipschitzWith CD (fun a : Space => D' l (t,a))) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          G' (e::l) (t,a) = fderiv ℝ (fun x : Space => G' l (t,x)) a e) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          D' (e::l) (t,a) = fderiv ℝ (fun x : Space => D' l (t,x)) a e) := by
    obtain ⟨Cg,hLg,hg⟩ := hGd l hl e
    obtain ⟨Cd,hLd,hd⟩ := hDd l hl e
    exact ⟨Cg,Cd,hLg,hLd,hg,hd⟩
  have hPQ (A : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (hA : A ∈ ({P,Q} : Set (List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)))
      (l : List Space) (hl : l.length < n) (e : Space) (z : spaceFirstL2 T) :
      Tendsto (fun k => spatialDifferenceCommutator e (differenceStep k) (A l) z)
        atTop (𝓝 (A (e::l) z)) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact hPderiv l hl e z
    · exact hQderiv l hl e z
  have hJets := exists_piolaJacobiDerivatives_of_projectedEquation hT U J B g₀ g₁
    n G' D' hGb hDb hGRep hDRep (fun l _ => hGm l) (fun l _ => hDm l) hGD
    (hCb [] (Nat.zero_le _)) (hEb [] (Nat.zero_le _)) hCRep hERep P Q
    (hP [] (Nat.zero_le _)) (hQ [] (Nat.zero_le _)) hPQ f₀ f₁ hf₀r hf₁r hf₀ hf₁
    hκ hCo hy hEq
  rcases hJets with ⟨p,hp₀,hp,hFixed⟩
  let product (A : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (g : List Space → spaceFirstL2 T) (l : List Space) :=
    A [] (g l)+spatialWeakCommutator A g l
  let u := product R p
  let d₀ := product P f₁
  let d₁ (l : List Space) := product Q f₁ l-product P f₀ l
  have hd₀ : HasSpatialWeakDerivativesTo n d₀ := hf₁r.operatorProduct P hPderiv
  have hd₁ : HasSpatialWeakDerivativesTo n d₁ := by
    intro l e hl
    exact ((hf₁r.operatorProduct Q hQderiv) l e hl).sub ((hf₀r.operatorProduct P hPderiv) l e hl)
  refine ⟨p,u,hp₀,?_,hp,hp.operatorProduct R hRderiv,fun l hl => (hFixed l hl).1,
    G',D',hGb,hDb,d₀,d₁,hG',hD',?_,?_,hd₀,hd₁,
    fun l hl => (hFixed l hl).2.1,fun l hl => (hFixed l hl).2.2.2⟩
  · simp only [u,product,spatialWeakCommutator_nil,add_zero,hp₀,hR [] (Nat.zero_le _)]
    exact (slabSpatialSlices_coefficient (hMb [] (Nat.zero_le _)) U hMRep y).symm
  · simp only [d₀,product,spatialWeakCommutator_nil,add_zero,hf₁,hP [] (Nat.zero_le _)]
    exact (slabSpatialSlices_coefficient (hCb [] (Nat.zero_le _)) U.adjoint hCRep g₁).symm
  · simp only [d₁,product,spatialWeakCommutator_nil,add_zero,hf₀,hf₁,hP [] (Nat.zero_le _),
      hQ [] (Nat.zero_le _), map_sub]
    rw [slabSpatialSlices_coefficient (hEb [] (Nat.zero_le _)) (U.adjoint.comp J.adjoint) hERep g₁,
      slabSpatialSlices_coefficient (hCb [] (Nat.zero_le _)) U.adjoint hCRep g₀]

end ChaplyginBlowup.Acoustic
