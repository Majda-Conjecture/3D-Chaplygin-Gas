import ChaplyginBlowup.FirstPacketClosedInverseCoefficientClass
import ChaplyginBlowup.FirstPacketClosedSpatialFlow
import ChaplyginBlowup.ProfileTotalJetSpatialWords
import ChaplyginBlowup.SoundProfileStageInputWidening
import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight

/-! One derivative class for the actual parent coefficients and the
same closed particle maps, including the coordinate arrays consumed by
the finite profile constructor. -/

noncomputable section
open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 8000000 in
theorem exists_first_ray_closed_inverse_derivative_inputs (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
      (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
        (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v))
      (Φ : ℝ → Space ≃ₜ Space),
      EqOn Φ ray.maps (Icc 0 (S/μ)) → 1 ≤ K → 1 ≤ R →
      S/μ ≤ Tparent → SolvesOn u Tparent → WeightedSeedStateClass u (S/μ) (5/4) R B →
      (∀ (t : Icc (0:ℝ) (S/μ)) x,
        coeff.C (t,x) ≤ 5/4 ∧ ‖coeff.V (t,x)‖ ≤ (1/2)*coeff.C (t,x)) →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let W (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      let Z (w : SpaceTime) := energyPairMap (coeff.C w,coeff.V w)
      let X (w : SpaceTime) := Φ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
      let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
      let inv (w : SpaceTime) := (⟪normal w,normal w⟫:ℝ)⁻¹
      ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        let budget j := H*profileTimeFactor L j
        ProfileTotalJetBound T coeff.V N 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T coeff.C (N+1) 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T (soundFibreEquiv ∘ W) (N+1) 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T normal (N+1) 0 A r budget ∧
        ProfileTotalJetBound T inv (N+1) 0 A r budget ∧
        ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r budget ∧
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r budget ∧
        ProfileTotalJetBound T (coeff.V ∘ flowLift X) (N+1) 0 A r budget ∧
        (∀ (t : I) j, j ≤ N+1 → ∀ x m,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) ∧
        (∀ (t : I) j, j ≤ N+1 → ∀ x m,
          ‖orderedWordJet transverseLabelAngleAxis
            (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
              budget j*weight (m+j) A r) ∧
        (∀ (t : I) x,
          ‖X (t,x)-x‖ ≤ T ∧ ‖Y (t,x)-x‖ ≤ T ∧
          |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ 6*K^3 ∧
          |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ 6*K^3) ∧
        ∀ (t : I) j, 0 < j → ∀ x,
          ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ H*weight j A r ∧
          ‖iteratedFDeriv ℝ j (fun y => Y (t,y)) x‖ ≤ H*weight j A r := by
  obtain ⟨Cc,hCc,coefficients⟩ := exists_first_ray_closed_inverse_coefficient_class N
  obtain ⟨Cs,hCs,spatial⟩ := exists_first_ray_closed_inverse_spatial_class
  refine ⟨Cc+Cs+1,by positivity,?_⟩
  intro μ S ℓ K R B Tparent u ray coeff Φ same hK hR hParent sol state range
    T I W Z X Y Y₀ normal inv
  obtain ⟨Hc,rc,Ac,L,hHc,hrc,hAc,hL,costc,hV,hC,hState,hNormal,hInv,hDX,hDY,hVX⟩ :=
    coefficients ray coeff Φ same hK hR hParent sol state
  obtain ⟨Hs,rs,As,hHs,hrs,hAs,costs,caps,maps⟩ := spatial ray coeff Φ same hK hR state range
  let H := Hc*Hs
  let r := 2*rc*rs
  let A := Ac+As
  let Λ := 1+Real.log (1+T)+Real.log K+B
  have common : 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Hc ≤ H ∧ Hs ≤ H ∧
      2*rc ≤ r ∧ rs ≤ r ∧ Ac ≤ A ∧ As ≤ A :=
    ⟨one_le_mul_of_one_le_of_one_le hHc hHs,
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hrc) hrs,
      add_nonneg hAc hAs,
      le_mul_of_one_le_right (zero_le_one.trans hHc) hHs,
      le_mul_of_one_le_left (zero_le_one.trans hHs) hHc,
      le_mul_of_one_le_right (by positivity) hrs,
      le_mul_of_one_le_left (zero_le_one.trans hrs)
        (one_le_mul_of_one_le_of_one_le (by norm_num) hrc),
      le_add_of_nonneg_right hAs,le_add_of_nonneg_left hAc⟩
  obtain ⟨hH,hr,hA,hHcH,hHsH,h2rc,hrsR,hAcA,hAsA⟩ := common
  have hB : 0 ≤ B := by
    obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hLog,_⟩ := state
    exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hLog
  have hΛ : 1 ≤ Λ :=
    ((le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le))).trans
      (le_add_of_nonneg_right (Real.log_nonneg hK))).trans (le_add_of_nonneg_right hB)
  have cost : Real.log H+Real.log r+A+Real.log L ≤ (Cc+Cs+1)*Λ := by
    simp only [H,r,A,Real.log_mul (by positivity : Hc ≠ 0) (by positivity : Hs ≠ 0),
      Real.log_mul (by positivity : 2*rc ≠ 0) (by positivity : rs ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : rc ≠ 0)]
    linarith only [costc,costs,hΛ,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have liftJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : SpaceTime → E} {q : ℕ} {D E' : ℕ → ℝ}
      (h : ProfileTotalJetBound T f q 0 Ac rc D)
      (hD : ∀ j, 0 ≤ D j) (hDE : ∀ j, D j ≤ E' j) : ProfileTotalJetBound T f q 0 A r E' :=
    (h.mono_weight hAcA (zero_le_one.trans hrc)
      ((le_mul_of_one_le_left (zero_le_one.trans hrc) (by norm_num)).trans h2rc)
      le_rfl (fun j _ => hD j)).mono_budget (zero_le_one.trans hr) (fun j _ => hDE j)
  have positive (j : ℕ) := mul_nonneg (zero_le_one.trans hHc)
    (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
  have grows (j : ℕ) := mul_le_mul_of_nonneg_right hHcH
    (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
  refine ⟨H,r,A,L,hH,hr,hA,hL,cost,
    liftJets hV (fun _ => zero_le_one.trans hHc) (fun _ => hHcH),
    liftJets hC (fun _ => zero_le_one.trans hHc) (fun _ => hHcH),
    liftJets hState (fun _ => zero_le_one.trans hHc) (fun _ => hHcH),
    liftJets hNormal positive grows,liftJets hInv positive grows,
    liftJets hDX positive grows,liftJets hDY positive grows,liftJets hVX positive grows,
    ?_,?_,caps,?_⟩
  case refine_1 =>
    intro t j hj x m
    have h := hState.spatialWords ray.time_pos (zero_le_one.trans hrc)
      (fun _ => zero_le_one.trans hHc)
      (soundFibreEquiv.contDiff.comp_contDiffOn (coeff.velocity_closed.prodMk coeff.sound_closed)) t j hj x m
    have h' : ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤
        Hc*weight (m+j) Ac (2*rc) := by
      simpa only [Nat.add_zero,Z,T,Function.comp_def,soundFibreEquiv_apply] using h
    exact h'.trans (mul_le_mul hHcH
      (weight_le_of_parameters hAcA (by positivity) h2rc (m+j))
      (by unfold weight; positivity) (zero_le_one.trans hH))
  case refine_2 =>
    intro t j hj x m
    have h := hNormal.labelAngleLift ray.time_pos (zero_le_one.trans hrc) positive
      (ray.closed_material_phase n₀).2.1 t j hj x m
    have h' : ‖orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
          (Hc*profileTimeFactor L j)*weight (m+j) Ac (2*rc) := by
      change ‖orderedWordJet transverseLabelAngleAxis
        (fun y : Space × ℝ => iteratedDerivWithin j (fun s => normal (s,y.1)) (Icc 0 T) t) x m‖ ≤ _
      simpa only [Nat.add_zero] using h
    exact h'.trans (mul_le_mul (grows j)
      (weight_le_of_parameters hAcA (by positivity) h2rc (m+j))
      (by unfold weight; positivity) ((positive j).trans (grows j)))
  intro t j hj x
  have hCap := mul_le_mul hHsH (weight_le_of_parameters hAsA (zero_le_one.trans hrs) hrsR j)
    (by unfold weight; positivity) (zero_le_one.trans hH)
  exact ⟨((maps t j hj x).1).trans hCap,((maps t j hj x).2).trans hCap⟩

end ChaplyginBlowup.Seed
