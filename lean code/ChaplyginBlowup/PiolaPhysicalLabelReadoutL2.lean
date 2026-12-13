import ChaplyginBlowup.JacobiPiolaDisplacementJets
import ChaplyginBlowup.AcousticPressureCommutatorIdentity
import ChaplyginBlowup.JacobiMaterialMatrixProduct
import ChaplyginBlowup.CorrectedMaterialSobolevSum
import ChaplyginBlowup.PiolaLabelNormBounds

/-! Physical velocity and displacement before taking the time trace.
The label velocity is square integrable in time. Its time primitive comes
from the same displacement and retains the Poincaré factor T/π. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz

theorem labelTimeSobolevNorm_le_of_scaled_words {T K : ℝ} (hK : 0 ≤ K) (j : ℕ)
    (V W : List Space → spaceFirstL2 T)
    (h : ∀ l : List Space, l.length ≤ j → ‖V l‖ ≤ K*‖W l‖) :
    labelTimeSobolevNorm V j ≤ K*labelTimeSobolevNorm W j := by
  unfold labelTimeSobolevNorm
  rw [← Real.sqrt_sq hK,← Real.sqrt_mul (sq_nonneg K)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [mul_left_comm (K^2)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 2

set_option maxHeartbeats 2200000 in
theorem exists_piolaPhysicalLabel_L2_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (A : SpaceTime → Space →L[ℝ] Space) (p : List Space → spaceFirstL2 T) (u : SpaceTime → Space),
    HasSpatialWeakDerivativesTo m p →
    MemLp (fun y => A y-1) ⊤ (labelSlabMeasure T) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      A (t,x) ((slabSpatialSlices T).symm (p []) t x) = u (t,x)) →
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ →
    (∀ᵐ t ∂timeMeasure T, let f (x : Space) := spatialOperatorEntries (A (t,x)-1)
      ContDiff ℝ ∞ (fun x : Space => A (t,x)) ∧ CoordinateL2Bound f b N₀ ∧ CoordinateL2Bound f m N₁) →
    let k (n : ℕ) := (2:ℝ)^n*((2:ℝ)^n*C)*(3:ℝ)^(n+1)
    let L := labelTimeSobolevNorm p b
    let H := labelTimeSobolevNorm p m
    ∃ V : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = u (t,x)) ∧
      labelTimeSobolevNorm V b ≤ (2:ℝ)^b*(L+k b*(2*N₀*L)) ∧
      labelTimeSobolevNorm V m ≤ (2:ℝ)^m*(H+k m*(N₁*L+N₀*H)) := by
  obtain ⟨C,hC,hProd⟩ := exists_materialMatrix_slab_product_bounds
  refine ⟨C,hC,?_⟩
  intro T b m hb hbm A p u hp hM hId N₀ N₁ hN₀ hN₁ hCoeff k L H
  let e := slabSpatialSlices T
  let X := e.symm (p [])
  let B (y : SpaceTime) := A y-1
  let Y := e.symm (spaceFirstSlabMultiplier hM (p []))
  have hY := spaceFirstSlabMultiplier_slices_ae hM (p [])
  obtain ⟨W,hW₀,hW,hlo,hhi⟩ := hProd hb hbm B p Y hN₀ hN₁ hp hY (by
    filter_upwards [hCoeff] with t ht
    exact ⟨ht.1.sub contDiff_const,fun i hi => (ht.2.2 i hi).1,
      fun i hi => (ht.2.1 i hi).2,fun i hi => (ht.2.2 i hi).2⟩)
  have hP : HasSlabSobolevBounds b m X L H := ⟨p,(e.apply_symm_apply _).symm,hp,le_rfl,le_rfl⟩
  obtain ⟨V,hV₀,hV,hl,hh⟩ := hP.add ⟨W,hW₀,hW,hlo,hhi⟩
  refine ⟨V,hV,?_,hl.trans_eq (by dsimp only [k,L]; ring),hh.trans_eq (by dsimp only [k,L,H]; ring)⟩
  change V [] = e (X+Y) at hV₀
  rw [hV₀,e.symm_apply_apply]
  filter_upwards [Lp.coeFn_add X Y,hY,hId] with t ht ht' hid
  change (X+Y) t = X t+Y t at ht
  rw [ht]
  filter_upwards [Lp.coeFn_add (X t) (Y t),ht',hid] with x hx hy hu
  change (X t+Y t) x = X t x+Y t x at hx
  change Y t x = (A (t,x)-1) (X t x) at hy
  rw [hx,hy,sub_apply,one_apply_eq_self,← hu]
  abel

set_option maxHeartbeats 4000000 in
theorem OrdinaryJacobiSolution.exists_velocity_displacement_labelL2_from_same_piola :
    ∃ D : ℝ, 0 < D ∧ ∀ {T C : ℝ}
    (hT : 0 < T) {X v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (sol : OrdinaryJacobiSolution X v ρ βseed G)
    (hPres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hWp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (hw : ∀ t ∈ Icc 0 T, ∀ x, 0 < lagrangianMass X ρ (t,x))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ g : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      L g t x = pullNormalised X ρ g (t,x))
    (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ)
    {U J : SlabEndomorphism T} (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hCap : ∀ q : TimeL2 T SpatialL2, ‖q‖ ≤ C*‖U q‖)
    (hv : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ)) {G₀ G₁ : SpaceTime → Space}
    (hSol : solvesJacobiLabel X v ρ β G₀ G₁ sol.displacement)
    {b m : ℕ} (hb : 5 ≤ b) (hbm : b ≤ m) (p : List Space → spaceFirstL2 T)
    (hp : HasSpatialWeakDerivativesTo m p) (hFix : ∀ l : List Space, l.length ≤ m → p l ∈ slabSpatialPiolaSubspace hT)
    (hEq : U ((slabSpatialSlices T).symm (p [])) = sol.massScaling sol.displacement.snd-J (sol.massScaling sol.displacement.fst)),
    let A (y : SpaceTime) := (lagrangianMass X ρ y)⁻¹ • velocityJacobian X y
    MemLp (fun y => A y-1) ⊤ (labelSlabMeasure T) →
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ →
    (∀ᵐ t ∂timeMeasure T, let f (x : Space) := spatialOperatorEntries (A (t,x)-1)
      ContDiff ℝ ∞ (fun x : Space => A (t,x)) ∧ CoordinateL2Bound f b N₀ ∧ CoordinateL2Bound f m N₁) →
    let k (n : ℕ) := (2:ℝ)^n*((2:ℝ)^n*D)*(3:ℝ)^(n+1)
    let l := labelTimeSobolevNorm p b
    let h := labelTimeSobolevNorm p m
    let lo := (2:ℝ)^b*(l+k b*(2*N₀*l))
    let hi := (2:ℝ)^m*(h+k m*(N₁*l+N₀*h))
    ∃ V Z : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧ HasSpatialWeakDerivativesTo m Z ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = sol.velocity (flowLift X (t,x))) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Z []) t x = sol.kinematics.ξ (flowLift X (t,x))) ∧
      labelTimeSobolevNorm V b ≤ lo ∧ labelTimeSobolevNorm V m ≤ hi ∧
      labelTimeSobolevNorm Z b ≤ (T/Real.pi)*lo ∧ labelTimeSobolevNorm Z m ≤ (T/Real.pi)*hi := by
  obtain ⟨D,hD,hMul⟩ := exists_piolaPhysicalLabel_L2_bounds
  refine ⟨D,hD,?_⟩
  intro T C hT X v ρ β βseed G sol hPres hWm hWp hw L hL flow mass U J hU hJ hCap hv
    G₀ G₁ hSol b m hb hbm p hp hFix hEq A hM N₀ N₁ hN₀ hN₁ hA k l h lo hi
  have hVel := sol.piolaVelocity_pullback_eq hPres hWm hWp hw L hL hU hJ hv _ hEq
  obtain ⟨pξ,W,hξ,_,hId,hTrace,hSize⟩ := sol.exists_piolaDisplacement_labelJets hT flow mass hw U J
    hU hJ hCap hSol m p hp hFix hEq
  have hξId : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      A (t,x) ((slabSpatialSlices T).symm (pξ []) t x) = sol.kinematics.ξ (flowLift X (t,x)) := by
    rw [← (hTrace []).1,LinearIsometryEquiv.symm_apply_apply]
    filter_upwards [hId,ae_timeInterior T] with t ht hin
    have hs : (projIcc 0 T hT.le t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self hin))
    simpa only [A,hs] using ht
  obtain ⟨V,hV,hV₀,hVl,hVh⟩ := hMul hb hbm A p (sol.velocity ∘ flowLift X) hp hM hVel hN₀ hN₁ hA
  obtain ⟨Z,hZ,hZ₀,hZl,hZh⟩ := hMul hb hbm A pξ (sol.kinematics.ξ ∘ flowLift X) hξ hM hξId hN₀ hN₁ hA
  have hc : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
  have hSize' (j : ℕ) (hj : j ≤ m) := labelTimeSobolevNorm_le_of_scaled_words hc j pξ p
    (fun w hw => hSize w (hw.trans hj))
  have hk (j : ℕ) : 0 ≤ k j := by dsimp only [k]; positivity
  refine ⟨V,Z,hV,hZ,hV₀,hZ₀,hVl,hVh,hZl.trans ?_,hZh.trans ?_⟩
  · calc
      _ ≤ (2:ℝ)^b*((T/Real.pi)*l+k b*(2*N₀*((T/Real.pi)*l))) := by
        gcongr <;> exact hSize' b hbm
      _ = _ := by dsimp only [lo]; ring
  · calc
      _ ≤ (2:ℝ)^m*((T/Real.pi)*h+k m*(N₁*((T/Real.pi)*l)+N₀*((T/Real.pi)*h))) := by
        gcongr <;> first | exact hSize' m le_rfl | exact hSize' b hbm
      _ = _ := by dsimp only [hi]; ring

end ChaplyginBlowup.Acoustic
