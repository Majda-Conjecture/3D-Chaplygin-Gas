import ChaplyginBlowup.PiolaFixedVelocitySobolevTrace
import ChaplyginBlowup.PiolaCommutatorTrace
import ChaplyginBlowup.PiolaVelocitySobolevCost
import ChaplyginBlowup.PiolaKineticTraceFromCoefficients
import ChaplyginBlowup.PiolaActualLabelSobolev
import ChaplyginBlowup.PiolaKineticTimeBounds
import ChaplyginBlowup.PiolaCoefficientTraceInputs

/-! Bound the continuous trace of the given fixed projected velocity.
The two forcing terms are those in that equation. The high drift and
Gram bounds are paired with the low norm of that same velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

private theorem piolaTraceOrdinary_bounds
    {z S I M N q f R u F : ℝ} (hz : 2 ≤ z) (a k : ℕ) (hF : 0 ≤ F)
    (hS : 0 ≤ S) (hI : 0 ≤ I) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hq₀ : 0 ≤ q) (hf : 0 ≤ f) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hS' : S ≤ z^a) (hI' : I ≤ z^a) (hM' : M ≤ z^a) (hN' : N ≤ z^a)
    (hq : q ≤ z^k*F) (hf' : f ≤ z^k*F) (hR' : R ≤ z^k*F) (hu' : u ≤ z^k*F) :
    0 ≤ 2*(q+S*(f+R+M*u))+(I*S)*(N*u) ∧
    2*(q+S*(f+R+M*u))+(I*S)*(N*u) ≤ z^(k+3*a+4)*F := by
  refine ⟨add_nonneg (mul_nonneg zero_le_two (add_nonneg hq₀
    (mul_nonneg hS (add_nonneg (add_nonneg hf hR) (mul_nonneg hM hu)))))
    (mul_nonneg (mul_nonneg hI hS) (mul_nonneg hN hu)), ?_⟩
  have hz₀ : 0 ≤ z := zero_le_two.trans hz
  have hz₁ : 1 ≤ z := one_le_two.trans hz
  have hs (j : ℕ) : 0 ≤ z^j*F := mul_nonneg (pow_nonneg hz₀ j) hF
  have hmon {j l : ℕ} (hjl : j ≤ l) : z^j*F ≤ z^l*F :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ hjl) hF
  have hMu : M*u ≤ z^(k+a)*F :=
    (mul_le_mul hM' hu' hu (pow_nonneg hz₀ _)).trans_eq (by rw [pow_add]; ring)
  have hNu : N*u ≤ z^(k+a)*F :=
    (mul_le_mul hN' hu' hu (pow_nonneg hz₀ _)).trans_eq (by rw [pow_add]; ring)
  have hFirst : S*(f+R+M*u) ≤ 3*(z^(k+2*a)*F) := calc
    _ ≤ z^a*(z^(k+a)*F+z^(k+a)*F+z^(k+a)*F) :=
      mul_le_mul hS' (add_le_add (add_le_add
        (hf'.trans (hmon (Nat.le_add_right k a))) (hR'.trans (hmon (Nat.le_add_right k a)))) hMu)
        (add_nonneg (add_nonneg hf hR) (mul_nonneg hM hu)) (pow_nonneg hz₀ _)
    _ = _ := by rw [show k+2*a = a+(k+a) by omega,pow_add z a (k+a)]; ring
  have hSecond : (I*S)*(N*u) ≤ z^(k+3*a)*F := calc
    _ ≤ (z^a*z^a)*(z^(k+a)*F) :=
      mul_le_mul (mul_le_mul hI' hS' hS (pow_nonneg hz₀ _)) hNu (mul_nonneg hN hu) (by positivity)
    _ = _ := by
      rw [show k+3*a = a+a+(k+a) by omega,pow_add z (a+a) (k+a),pow_add z a a]
      ring
  have hNine : (9:ℝ) ≤ z^4 :=
    (by norm_num : (9:ℝ) ≤ (2:ℝ)^4).trans (pow_le_pow_left₀ zero_le_two hz 4)
  calc
    _ ≤ 2*(z^(k+3*a)*F+3*(z^(k+3*a)*F))+z^(k+3*a)*F :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (hq.trans (hmon (by omega))) (hFirst.trans
          (mul_le_mul_of_nonneg_left (hmon (by omega)) (by norm_num)))) (by norm_num)) hSecond
    _ = 9*(z^(k+3*a)*F) := by ring
    _ ≤ z^4*(z^(k+3*a)*F) := mul_le_mul_of_nonneg_right hNine (hs _)
    _ = _ := by rw [pow_add z (k+3*a) 4]; ring

set_option maxHeartbeats 29500000 in
theorem exists_piolaVelocity_traceSobolev_bound_of_projectedSources
    (b a : ℕ) (hb : 4 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P κ : ℝ} (hT : 0 < T) (hP : 2 ≤ P) (hκ : 0 < κ)
      {m : ℕ}, b < m → κ⁻¹ ≤ P^a → 1+T/Real.pi ≤ P^a → Real.sqrt T ≤ P^a → T⁻¹ ≤ P^a →
    ∀ (G D Dpert : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : ∀ l : List Space, l.length ≤ m → MemLp (G l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ m → MemLp (D l) ∞ (labelSlabMeasure T)),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ∀ {O V : Set SpaceTime}, IsOpen O → IsOpen V → (I ×ˢ (univ : Set Space)) ⊆ O →
    ∀ {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ},
    ContDiffOn ℝ ∞ X O → ContDiffOn ℝ ∞ v V → ContDiffOn ℝ ∞ ρ V →
    ContDiffOn ℝ ∞ β V → MapsTo (flowLift X) O V →
    (∀ z ∈ O, 0 < lagrangianMass X ρ z) →
    (∀ z ∈ V, 0 < ρ z) →
    EqOn (directional (1,0) X) (v ∘ flowLift X) O →
    ∀ (f : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ) {Cinv : ℝ},
    0 < Cinv → κ ≤ (Cinv^2)⁻¹ →
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cinv) →
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let J (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) H
    let g (t : I) (l : List Space) := orderedDerivative l (fun x => spatialOperatorEntries (H (t,x)-1))
    (∀ l, EqOn (G l) (J l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D l) (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) R)
      (slabInterior T : Set SpaceTime)) →
    let Bounds (F : SpaceTime → Space →L[ℝ] Space) := ∀ l : List Space, l.length ≤ m →
      ∃ B : ℝ, ∀ z ∈ I ×ˢ (univ : Set Space),
        ‖orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F z‖ ≤ B
    Bounds (massScaledFlowJacobian X ρ) →
    Bounds (halfResidualVelocityJacobian v (relativeMassResidual ρ v) ∘ flowLift X) →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ b → ∀ᵐ z ∂labelSlabMeasure T, ‖G (l.map axis) z‖ ≤ P^a) →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ b → ∀ᵐ z ∂labelSlabMeasure T, ‖D (l.map axis) z‖ ≤ P^a) →
    (∀ t (l : List (Fin 3)), l.length ≤ m → MemLp (g t (l.map axis)) 2 (volume : Measure Space)) →
    ∀ (p d₀ d₁ : List Space → spaceFirstL2 T) (Q : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m p →
    (∀ l : List Space, l.length ≤ m → slabSpatialSlices T (traceToLp hT.le (Q l)) = d₀ l) →
    (∀ l : List Space, l.length ≤ m →
      let B := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
      let W := slabSpatialPiolaSubspace hT
      let A := piolaSpatialOperatorsTo hT.le m hG hD
      p l ∈ W ∧ W.starProjection (A [] (p l)) =
        W.starProjection (d₀ l+B (d₁ l)-spatialWeakCommutator A p l)) →
    (∀ l : List Space, l.length ≤ m → κ*‖p l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo m hG) p l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo m hD) p l‖) →
    ∀ {Γ₀ Γ₁ B₀ B₁ A₀ A₁ B F₀ F : ℝ}, 0 < Γ₀ → 0 ≤ Γ₁ → 0 < B₀ → 0 ≤ B₁ →
    0 < A₀ → 0 ≤ A₁ → 1 ≤ B → 0 ≤ F₀ → 0 ≤ F →
    (∀ t (l : List (Fin 3)), l.length ≤ b → lpNorm (g t (l.map axis)) 2 volume ≤ Γ₀) →
    (∀ t (l : List (Fin 3)), l.length ≤ m → lpNorm (g t (l.map axis)) 2 volume ≤ Γ₁) →
    Γ₀ ≤ P^a → B₀ ≤ P^a → A₀ ≤ P^a →
    let C (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*((m:ℝ)+1)^4)
    Γ₁ ≤ C a*B → B₁ ≤ C a*B → A₁ ≤ C a*B →
    (∀ᵐ t ∂τ,
      let W (x : Space) := spatialOperatorEntries (massScaledFlowJacobian X ρ (t,x)-1)
      let L (x : Space) := spatialOperatorEntries (velocityJacobian v (flowLift X (t,x))-
        (velocityJacobian v (flowLift X (t,x))).adjoint+β (flowLift X (t,x)) • 1)
      let Bound (j : ℕ) (E : ℝ) := ∀ l : List (Fin 3), l.length ≤ j →
        MemLp (orderedDerivative (l.map axis) W) 2 (volume : Measure Space) ∧
        MemLp (orderedDerivative (l.map axis) L) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) W) 2 volume ≤ E ∧
        lpNorm (orderedDerivative (l.map axis) L) 2 volume ≤ E
      Bound b A₀ ∧ Bound m A₁) →
    let N := piolaSlabMultiplierTo m hG
    let M := piolaSlabMultiplierTo m hD
    ‖N []‖ ≤ P^a → ‖M []‖ ≤ P^a →
    (∀ᵐ t ∂τ,
      let w (j : List Space) (x : Space) := spatialOperatorEntries (Dpert j (t,x))
      (∀ l ≠ [], ∀ x, Dpert l (t,x) = D l (t,x)) ∧
      (∀ l, ContDiff ℝ ∞ (w l)) ∧
      (∀ l e x, fderiv ℝ (w l) x e = w (e::l) x) ∧
      (∀ l : List Space, l.length ≤ m → MemLp (w l) 2 (volume : Measure Space)) ∧
      (∀ l : List (Fin 3), l.length ≤ b → lpNorm (w (l.map axis)) 2 volume ≤ B₀) ∧
      ∀ l : List (Fin 3), l.length ≤ m → lpNorm (w (l.map axis)) 2 volume ≤ B₁) →
    ‖spatialSobolevTraceSize Q b‖ ≤ P^a*F₀ →
    ‖spatialSobolevTraceSize Q m‖ ≤ C a*(F+B*F₀) →
    labelTimeSobolevNorm d₀ b+labelTimeSobolevNorm d₁ b ≤ P^a*F₀ →
    labelTimeSobolevNorm d₀ m+labelTimeSobolevNorm d₁ m ≤ C a*(F+B*F₀) →
    ∃ Y : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) ∧
      (∀ l : List Space, l.length ≤ m → slabSpatialSlices T (traceToLp hT.le (Y l)) = p l) ∧
      ‖spatialSobolevTraceSize Y b‖+labelTimeSobolevNorm p b ≤ P^dFixed*F₀ ∧
      ‖spatialSobolevTraceSize Y m‖+labelTimeSobolevNorm p m ≤ C d*(F+B*F₀) := by
  obtain ⟨C₀,hC₀,hRhs⟩ := exists_piolaTraceRhs_Sobolev_bound
  obtain ⟨C₁,hC₁,hTrace⟩ := exists_piolaVelocity_SobolevTrace_bound
  obtain ⟨k₀,k₁,hLabel⟩ := exists_piolaActualLabelTimeSobolev_twoOrders b a hb
  obtain ⟨c₀,hc₀⟩ := pow_unbounded_of_one_lt C₀ (by norm_num : (1:ℝ) < 2)
  obtain ⟨c₁,hc₁⟩ := pow_unbounded_of_one_lt C₁ (by norm_num : (1:ℝ) < 2)
  let k := a+k₀+k₁
  let s := a+k+b+c₀+5
  let e := s+3*a+4+c₁
  let d₀Cost := (2+3*b+2*e)*(1+2*b)+2*b+2*e
  let dCost := 10*e+d₀Cost+19
  refine ⟨d₀Cost+b+k+1,dCost+2,?_⟩
  intro T P κ hT hP hκ m hbm hκP hTP hTsize hTinv G D Dpert hG hD I τ O V hO hV hSlab X v ρ β
    hX hv hρ hβ hMap hMass hPos hFlow f mass Cinv hCinv hCκ hInv hBound H R J g hGform hDform
    Bounds hMbound hAbound hGcap hDcap hGLp p d₀ d₁ Q hp hQ hEq hCoL2 Γ₀ Γ₁ B₀ B₁ A₀ A₁ B F₀ F hΓ₀ hΓ₁ hB₀ hB₁
    hA₀ hA₁ hB hF₀ hF hLp₀ hLp₁ hΓ₀P hB₀P hA₀P C hΓ₁P hB₁P hA₁P hRaw N M hN hM
    hDrift hQ₀ hQ₁ hSource₀ hSource₁
  have hInterior : (slabInterior T : Set SpaceTime) ⊆ O :=
    fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  obtain ⟨hp₀,hp₁⟩ := hLabel (T := T) (P := P) (κ := κ) hT hP hκ hκP hTP
    (O := O) (V := V) hO hV hInterior (X := X) (v := v) (ρ := ρ) (β := β)
    hX hv hρ hβ hMap hMass (m := m) hbm.le (B₀ := A₀) (B₁ := A₁) (Bsup := P^a) (B := B)
    hA₀ hA₁ (pow_nonneg (zero_le_two.trans hP) a) hB hA₀P le_rfl hA₁P hRaw
    G D hG hD hGform hDform hGcap hDcap p d₀ d₁ hp hCoL2
    (F₀ := F₀) (F := F) hF₀ hF hSource₀ hSource₁
  have hGtime := exists_piolaKinetic_time_bounds_from_spatial_jets m hO hV hSlab
    hX hv hρ hMap hPos hMass hFlow hMbound hAbound
  obtain ⟨K,A,hK,hPhys,hCo,hg,hDiff,hA,hAder,hKg,hKlow,hGram₀,hGram₁⟩ :=
    exists_piolaKinetic_traceData_of_coefficients (B := P^a) (Γ₀ := Γ₀) (Γ₁ := Γ₁)
      hT hCinv hCκ (pow_nonneg (zero_le_two.trans hP) a) (b := b) (m := m)
      hbm.le hO hSlab hX hρ hMap hMass f mass hInv hBound G (fun l _ => hGform l)
      hGtime hGcap hGLp hLp₀ hLp₁
  obtain ⟨Y,hY,hYeq⟩ := exists_piolaSpatialKineticTrace_with_commutators hT hκ m
    (G := G) (D := D) hG hD K hK hPhys hCo p d₀ d₁ Q hp hQ hEq
  have hYbound (l : List Space) (hl : l.length ≤ m) := (hYeq l hl).2
  have hMpos : 0 ≤ ‖M []‖ := norm_nonneg _
  have hNpos : 0 ≤ ‖N []‖ := norm_nonneg _
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hMlow (l : List (Fin 3)) (hl₀ : l ≠ []) (hl : l.length ≤ b) :
      ‖M (l.map axis)‖ ≤ P^a := by
    have hlm : (l.map axis).length ≤ m := by simpa only [List.length_map] using hl.trans hbm.le
    change ‖piolaSlabMultiplierTo m hD (l.map axis)‖ ≤ P^a
    rw [piolaSlabMultiplierTo,dif_pos hlm]
    apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hP₀ _)
    intro u
    obtain ⟨w,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier (hD _ hlm)).le_of_opNorm_le
      (boundedL2Multiplier_norm_le (hD _ hlm) (pow_nonneg hP₀ a) (hDcap l hl₀ hl)) w
  have hTinv₀ : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  let z := P^(m+1)*Real.exp (((m:ℝ)+1)^4)
  have hPz : P ≤ z := calc
    _ ≤ P^(m+1) := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega)
    _ ≤ z := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hz₂ : 2 ≤ z := hP.trans hPz
  have hz₁ : 1 ≤ z := one_le_two.trans hz₂
  have hz₀ : 0 ≤ z := zero_le_two.trans hz₂
  have hPow (k : ℕ) : z^k = C k := by
    dsimp only [z,C]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (m+1) k]
  let F₁ := F+B*F₀
  have hB₀' : 0 ≤ B := zero_le_one.trans hB
  have hBF : B*F₀ ≤ F₁ := le_add_of_nonneg_left hF
  have hFF : F₀ ≤ F₁ := (le_mul_of_one_le_left hF₀ hB).trans hBF
  have hF₁ := hF₀.trans hFF
  have haK : a ≤ k := by dsimp only [k]; omega
  have hk₀K : k₀ ≤ k := by dsimp only [k]; omega
  have hk₁K : k₁ ≤ k := by dsimp only [k]; omega
  have hWidenBase {i : ℕ} (hi : i ≤ k) {x : ℝ} (hx : x ≤ P^i*F₀) : x ≤ P^k*F₀ :=
    hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ hi) hF₀)
  have hWidenTop {i : ℕ} (hi : i ≤ k) {x : ℝ} (hx : x ≤ z^i*F₁) : x ≤ z^k*F₁ :=
    hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ hi) hF₁)
  have hLowBounds :
      ‖spatialSobolevTraceSize Q b‖ ≤ P^k*F₀ ∧ labelTimeSobolevNorm d₁ b ≤ P^k*F₀ ∧
        labelTimeSobolevNorm p b ≤ P^k*F₀ :=
    ⟨hWidenBase haK hQ₀, hWidenBase haK ((le_add_of_nonneg_left
      (labelTimeSobolevNorm_nonneg d₀ b)).trans hSource₀), hWidenBase hk₀K hp₀⟩
  change labelTimeSobolevNorm p m ≤ C k₁*F₁ at hp₁
  rw [← hPow k₁] at hp₁
  rw [← hPow a] at hQ₁ hSource₁
  have hHighBounds :
      ‖spatialSobolevTraceSize Q m‖ ≤ z^k*F₁ ∧ labelTimeSobolevNorm d₁ m ≤ z^k*F₁ ∧
        labelTimeSobolevNorm p m ≤ z^k*F₁ :=
    ⟨hWidenTop haK hQ₁, hWidenTop haK ((le_add_of_nonneg_left
      (labelTimeSobolevNorm_nonneg d₀ m)).trans hSource₁), hWidenTop hk₁K hp₁⟩
  have hLower {x : ℝ} (hx : x ≤ P^a) : x ≤ z^a := hx.trans (pow_le_pow_left₀ hP₀ hPz _)
  have hFixLift {x : ℝ} (hx : x ≤ P^k*F₀) : x ≤ P^s*F₀ :=
    hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)) hF₀)
  have hHighLift {x : ℝ} (hx : x ≤ z^k*F₁) : x ≤ z^s*F₁ :=
    hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by dsimp only [s]; omega)) hF₁)
  let R₀ := (2:ℝ)^b*P^a*labelTimeSobolevNorm p b
  have hR₀ : R₀ ≤ P^s*F₀ := calc
    _ ≤ P^b*P^a*(P^k*F₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hP _) (pow_nonneg hP₀ _))
        hLowBounds.2.2 (labelTimeSobolevNorm_nonneg _ _) (by positivity)
    _ = P^(b+a+k)*F₀ := by simp only [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)) hF₀
  have hTwo : (2:ℝ)^m ≤ z := calc
    _ ≤ P^m := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ P^(m+1) := pow_le_pow_right₀ hP₁ (Nat.le_succ _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hThree (k : ℕ) (hk : k ≤ m+1) : (3:ℝ)^k ≤ z^2 := calc
    _ ≤ (P^2)^k := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
    _ ≤ (P^2)^(m+1) := pow_le_pow_right₀ (one_le_pow₀ hP₁) hk
    _ = (P^(m+1))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (m+1)]
    _ ≤ z^2 := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) _
  have hThree₀ : (0:ℝ) ≤ 3 := by norm_num
  have hLow₃ := mul_nonneg (pow_nonneg hThree₀ (b+1)) (labelTimeSobolevNorm_nonneg p b)
  have hHigh₃ := mul_nonneg (pow_nonneg hThree₀ m) (labelTimeSobolevNorm_nonneg p m)
  let R₁ := C₀*(2:ℝ)^m*(B₁*((3:ℝ)^(b+1)*labelTimeSobolevNorm p b)+B₀*((3:ℝ)^m*labelTimeSobolevNorm p m))
  have hR₁ : R₁ ≤ z^s*F₁ := by
    have hPbase : labelTimeSobolevNorm p b ≤ z^k*F₀ :=
      hLowBounds.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP₀ hPz _) hF₀)
    have hFirst : B₁*((3:ℝ)^(b+1)*labelTimeSobolevNorm p b) ≤ z^(a+k+2)*F₁ := calc
      _ ≤ (z^a*B)*(z^2*(z^k*F₀)) := mul_le_mul
        (hB₁P.trans_eq (by rw [hPow a])) (mul_le_mul (hThree (b+1) (by omega))
          hPbase (labelTimeSobolevNorm_nonneg p b) (pow_nonneg hz₀ 2)) hLow₃
        (mul_nonneg (pow_nonneg hz₀ a) hB₀')
      _ = z^(a+k+2)*(B*F₀) := by simp only [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBF (pow_nonneg hz₀ _)
    have hSecond : B₀*((3:ℝ)^m*labelTimeSobolevNorm p m) ≤ z^(a+k+2)*F₁ := calc
      _ ≤ z^a*(z^2*(z^k*F₁)) := mul_le_mul (hLower hB₀P)
        (mul_le_mul (hThree m (by omega)) hHighBounds.2.2
          (labelTimeSobolevNorm_nonneg p m) (pow_nonneg hz₀ 2)) hHigh₃ (pow_nonneg hz₀ a)
      _ = _ := by simp only [pow_add]; ring
    have hC₀z : C₀ ≤ z^c₀ := hc₀.le.trans (pow_le_pow_left₀ zero_le_two hz₂ _)
    calc
      _ ≤ (z^c₀*z)*(z^(a+k+2)*F₁+z^(a+k+2)*F₁) :=
        mul_le_mul (mul_le_mul hC₀z hTwo (pow_nonneg zero_le_two m) (pow_nonneg hz₀ c₀))
          (add_le_add hFirst hSecond) (add_nonneg (mul_nonneg hB₁ hLow₃) (mul_nonneg hB₀.le hHigh₃))
          (mul_nonneg (pow_nonneg hz₀ c₀) hz₀)
      _ = 2*(z^(c₀+1+(a+k+2))*F₁) := by
        rw [pow_add z (c₀+1) (a+k+2),pow_succ' z c₀]
        ring
      _ ≤ z*(z^(c₀+1+(a+k+2))*F₁) := mul_le_mul_of_nonneg_right hz₂ (by positivity)
      _ = z^(c₀+1+(a+k+2)+1)*F₁ := by rw [pow_succ' z (c₀+1+(a+k+2))]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by dsimp only [s]; omega)) hF₁
  let E₀ := 2*(‖spatialSobolevTraceSize Q b‖+Real.sqrt T*(labelTimeSobolevNorm d₁ b+R₀+‖M []‖*labelTimeSobolevNorm p b))+
    (T⁻¹*Real.sqrt T)*(‖N []‖*labelTimeSobolevNorm p b)
  let E₁ := 2*(‖spatialSobolevTraceSize Q m‖+Real.sqrt T*(labelTimeSobolevNorm d₁ m+R₁+‖M []‖*labelTimeSobolevNorm p m))+
    (T⁻¹*Real.sqrt T)*(‖N []‖*labelTimeSobolevNorm p m)
  have hR₀pos : 0 ≤ R₀ := mul_nonneg
    (mul_nonneg (pow_nonneg zero_le_two b) (pow_nonneg hP₀ a)) (labelTimeSobolevNorm_nonneg p b)
  have hR₁pos : 0 ≤ R₁ := mul_nonneg (mul_nonneg hC₀.le (pow_nonneg zero_le_two m))
    (add_nonneg (mul_nonneg hB₁ (mul_nonneg (pow_nonneg hThree₀ (b+1)) (labelTimeSobolevNorm_nonneg p b)))
      (mul_nonneg hB₀.le (mul_nonneg (pow_nonneg hThree₀ m) (labelTimeSobolevNorm_nonneg p m))))
  have hFixedRhs : 0 ≤ E₀ ∧ E₀ ≤ P^(s+3*a+4)*F₀ :=
    piolaTraceOrdinary_bounds (S := Real.sqrt T) (I := T⁻¹) (M := ‖M []‖) (N := ‖N []‖)
      (q := ‖spatialSobolevTraceSize Q b‖) (f := labelTimeSobolevNorm d₁ b)
      (R := R₀) (u := labelTimeSobolevNorm p b) hP a s hF₀ (Real.sqrt_nonneg T)
      hTinv₀ hMpos hNpos (norm_nonneg _) (labelTimeSobolevNorm_nonneg d₁ b)
      hR₀pos (labelTimeSobolevNorm_nonneg p b)
      hTsize hTinv hM hN (hFixLift hLowBounds.1) (hFixLift hLowBounds.2.1) hR₀ (hFixLift hLowBounds.2.2)
  have hHighRhs : 0 ≤ E₁ ∧ E₁ ≤ z^(s+3*a+4)*F₁ :=
    piolaTraceOrdinary_bounds (S := Real.sqrt T) (I := T⁻¹) (M := ‖M []‖) (N := ‖N []‖)
      (q := ‖spatialSobolevTraceSize Q m‖) (f := labelTimeSobolevNorm d₁ m)
      (R := R₁) (u := labelTimeSobolevNorm p m) hz₂ a s hF₁ (Real.sqrt_nonneg T)
      hTinv₀ hMpos hNpos (norm_nonneg _) (labelTimeSobolevNorm_nonneg d₁ m)
      hR₁pos (labelTimeSobolevNorm_nonneg p m)
      (hLower hTsize) (hLower hTinv) (hLower hM) (hLower hN) (hHighLift hHighBounds.1)
      (hHighLift hHighBounds.2.1) hR₁ (hHighLift hHighBounds.2.2)
  have hse : s+3*a+4 ≤ e := Nat.le_add_right _ c₁
  have hE₀ : E₀ ≤ P^e*F₀ := hFixedRhs.2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ hse) hF₀)
  have hE₁ : E₁ ≤ z^e*F₁ := hHighRhs.2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ hse) hF₁)
  have hRight₀ := piolaTraceRhs_le_of_operatorBound hT (pow_nonneg hP₀ a) b p d₁ Q (N []) M hMlow
  have hRight₁ (l : List (Fin 3)) (hbl : b < l.length) (hlm : l.length ≤ m) :
      let w := l.map axis
      2*(‖Q w‖+Real.sqrt T*(‖d₁ w‖+‖spatialWeakCommutator M p w‖+‖M []‖*‖p w‖))+
        (T⁻¹*Real.sqrt T)*(‖N []‖*‖p w‖) ≤ E₁ := by
    have h := hRhs hT (b := b) (m := m) (n := m) hb hbm le_rfl D Dpert hD
      p d₁ hp Q (N []) (B₀ := B₀) (B₁ := B₁) hB₀ hB₁ hDrift (k := l.length) hbl hlm l.get
    simpa only [List.ofFn_get] using h
  have hEstimate := hTrace hT hκ (b := b) (m := m) (n := m) hb hbm.le le_rfl
    (fun t => K t) Y Q p d₁ N M g A hg hDiff hA hAder hY hKg (fun l hl => hYbound l hl)
    (B := P^a) (A₀ := Γ₀) (A₁ := Γ₁) (E₀ := E₀) (E₁ := E₁)
    (pow_nonneg hP₀ a) hΓ₀ hΓ₁ hFixedRhs.1 hHighRhs.1
    (fun t => hKlow t) hGram₀ hGram₁ hRight₀ hRight₁
  have hLiftP {x : ℝ} (hx : x ≤ P^a) : x ≤ P^e :=
    hx.trans (pow_le_pow_right₀ hP₁ (by dsimp only [e,s]; omega))
  have hC₁P : C₁ ≤ P^e := hc₁.le.trans ((pow_le_pow_left₀ zero_le_two hP _).trans
    (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega)))
  have hΓ₁E : Γ₁ ≤ C e*B := calc
    _ ≤ z^a*B := by rw [hPow a]; exact hΓ₁P
    _ ≤ z^e*B := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hz₁ (by dsimp only [e,s]; omega)) hB₀'
    _ = C e*B := by rw [hPow e]
  have hOrder := piolaVelocity_SobolevTrace_coefficientGrowth hP hκ hC₁.le (pow_nonneg hP₀ a)
    hΓ₀.le hΓ₁ hFixedRhs.1 hHighRhs.1 hF₀ hFF hB₀' e b m (hLiftP hκP) hC₁P
    (hLiftP le_rfl) (hLiftP hΓ₀P) hE₀ (hE₁.trans_eq (congrArg (fun x : ℝ => x*F₁) (hPow e))) hΓ₁E
  refine ⟨Y,hY,fun l hl => (hYeq l hl).1,?_⟩
  have hLowY : ‖spatialSobolevTraceSize Y b‖ ≤ P^(b+d₀Cost)*F₀ := calc
    _ ≤ (2:ℝ)^b*(P^d₀Cost*F₀) :=
      spatialSobolevTraceSize_le_of_wordBounds b Y (by positivity) (fun k hk l =>
        (norm_coordinateWord_le_spatialWordNormSum Y hk l).trans (hEstimate.1.trans hOrder.1))
    _ ≤ P^b*(P^d₀Cost*F₀) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hP _) (by positivity)
    _ = _ := by rw [pow_add P b d₀Cost,mul_assoc]
  have hHighY : ‖spatialSobolevTraceSize Y m‖ ≤ z^(dCost+1)*F₁ := calc
    _ ≤ z^dCost*(F₁+B*F₀) := (hEstimate.2.trans hOrder.2).trans_eq (by rw [hPow dCost])
    _ ≤ z^dCost*(F₁+F₁) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hBF) (pow_nonneg hz₀ _)
    _ = 2*(z^dCost*F₁) := by ring
    _ ≤ z*(z^dCost*F₁) := mul_le_mul_of_nonneg_right hz₂ (by positivity)
    _ = _ := (mul_assoc z (z^dCost) F₁).symm.trans
      (congrArg (fun x : ℝ => x*F₁) (pow_succ' z dCost).symm)
  constructor
  · let cap := d₀Cost+b+k
    have hSum : ‖spatialSobolevTraceSize Y b‖+labelTimeSobolevNorm p b ≤ P^cap*F₀+P^cap*F₀ :=
      add_le_add (hLowY.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hP₁ (by dsimp only [cap]; omega)) hF₀))
        (hLowBounds.2.2.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hP₁ (by dsimp only [cap]; omega)) hF₀))
    calc
      _ ≤ _ := hSum
      _ = 2*(P^cap*F₀) := by ring
      _ ≤ P*(P^cap*F₀) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by
        change P*(P^cap*F₀) = P^(cap+1)*F₀
        rw [pow_succ' P cap,mul_assoc]
  · rw [← hPow]
    have hk : k ≤ dCost+1 := by dsimp only [dCost,e,s]; omega
    calc
      _ ≤ z^(dCost+1)*F₁+z^(dCost+1)*F₁ := add_le_add hHighY
        (hHighBounds.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ hk) hF₁))
      _ = 2*(z^(dCost+1)*F₁) := by ring
      _ ≤ z*(z^(dCost+1)*F₁) := mul_le_mul_of_nonneg_right hz₂ (by positivity)
      _ = _ := by
        change z*(z^(dCost+1)*F₁) = z^(dCost+1+1)*F₁
        exact (mul_assoc z (z^(dCost+1)) F₁).symm.trans
          (congrArg (fun x : ℝ => x*F₁) (pow_succ' z (dCost+1)).symm)

set_option maxHeartbeats 23000000 in
/-- The time-trace step for the actual fixed coefficients. All of the
coefficient norms in the projected velocity estimate are read from the
mass-scaled flow and the physical drift on the same slab. -/
theorem exists_piolaVelocity_traceSobolev_bound_of_actualCoefficients
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P κ : ℝ} (hT : 0 < T) (hP : 2 ≤ P) (hκ : 0 < κ)
      {m : ℕ}, b < m → κ⁻¹ ≤ P^a₀ → 1+T/Real.pi ≤ P^a₀ → Real.sqrt T ≤ P^a₀ → T⁻¹ ≤ P^a₀ →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : ∀ l : List Space, l.length ≤ m → MemLp (G l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ m → MemLp (D l) ∞ (labelSlabMeasure T)),
    let I := Icc (0:ℝ) T
    ∀ {O V : Set SpaceTime}, IsOpen O → IsOpen V → (I ×ˢ (univ : Set Space)) ⊆ O →
    ∀ {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ},
    ContDiffOn ℝ ∞ X O → ContDiffOn ℝ ∞ v V → ContDiffOn ℝ ∞ ρ V →
    ContDiffOn ℝ ∞ β V → MapsTo (flowLift X) O V →
    (∀ z ∈ O, 0 < lagrangianMass X ρ z) → (∀ z ∈ V, 0 < ρ z) →
    EqOn (directional (1,0) X) (v ∘ flowLift X) O →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ) {Cinv : ℝ},
    0 < Cinv → κ ≤ (Cinv^2)⁻¹ →
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cinv) →
    let M := massScaledFlowJacobian X ρ
    let J := velocityJacobian v ∘ flowLift X
    let L (z : SpaceTime) := J z-(J z).adjoint+β (flowLift X z) • 1
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (J z) (β (flowLift X z))
    let DJ (U : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) U
    (∀ l, EqOn (G l) (DJ H l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D l) (DJ R l) (slabInterior T : Set SpaceTime)) →
    let Bounds (U : SpaceTime → Space →L[ℝ] Space) := ∀ l : List Space, l.length ≤ m →
      ∃ B : ℝ, ∀ z ∈ I ×ˢ (univ : Set Space), ‖DJ U l z‖ ≤ B
    Bounds M → Bounds (halfResidualVelocityJacobian v (relativeMassResidual ρ v) ∘ flowLift X) →
    ∀ (p d₀ d₁ : List Space → spaceFirstL2 T) (Q : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m p →
    (∀ l : List Space, l.length ≤ m → slabSpatialSlices T (traceToLp hT.le (Q l)) = d₀ l) →
    (∀ l : List Space, l.length ≤ m →
      let I' := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
      let W := slabSpatialPiolaSubspace hT
      let A := piolaSpatialOperatorsTo hT.le m hG hD
      p l ∈ W ∧ W.starProjection (A [] (p l)) =
        W.starProjection (d₀ l+I' (d₁ l)-spatialWeakCommutator A p l)) →
    (∀ l : List Space, l.length ≤ m → κ*‖p l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo m hG) p l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo m hD) p l‖) →
    ∀ {A₀ A₁ B F₀ F : ℝ}, 0 < A₀ → 0 ≤ A₁ → 1 ≤ B → 0 ≤ F₀ → 0 ≤ F →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*((m:ℝ)+1)^4)
    A₀ ≤ P^a₀ → A₁ ≤ Z a₀*B →
    let Raw (t : I) (j : ℕ) (A : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) j A ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) j A
    (∀ t, Raw t (b+2) A₀) → (∀ t, Raw t m A₁) →
    ‖spatialSobolevTraceSize Q b‖ ≤ P^a₀*F₀ →
    ‖spatialSobolevTraceSize Q m‖ ≤ Z a₀*(F+B*F₀) →
    labelTimeSobolevNorm d₀ b+labelTimeSobolevNorm d₁ b ≤ P^a₀*F₀ →
    labelTimeSobolevNorm d₀ m+labelTimeSobolevNorm d₁ m ≤ Z a₀*(F+B*F₀) →
    ∃ Y : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) ∧
      (∀ l : List Space, l.length ≤ m → slabSpatialSlices T (traceToLp hT.le (Y l)) = p l) ∧
      ‖spatialSobolevTraceSize Y b‖+labelTimeSobolevNorm p b ≤ P^dFixed*F₀ ∧
      ‖spatialSobolevTraceSize Y m‖+labelTimeSobolevNorm p m ≤ Z d*(F+B*F₀) := by
  obtain ⟨K,C,hK,hC,hCoefficients⟩ := exists_piolaCoefficient_traceInputs_of_primitive
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let r := k+2*(b+3+a₀)+a₀
  let s := k+2*(a₀+2)+a₀
  let a := max (c+r+1) (max a₀ s)
  obtain ⟨dFixed,d,hTrace⟩ := exists_piolaVelocity_traceSobolev_bound_of_projectedSources b a hb
  refine ⟨dFixed,d,?_⟩
  intro T P κ hT hP hκ m hbm hκP hTp hTs hTi G D hG hD I O V hO hV hSlab X v ρ β
    hX hv hρ hβ hMap hw hPos hFlow flow mass Cinv hCinv hMargin hInv hInvBound M J L H R DJ
    hGform hDform Bounds hM hJ p d₀ d₁ Q hp hQ hEq hCo A₀ A₁ B F₀ F hA₀ hA₁ hB hF₀ hF Z
    hA₀P hA₁P Raw hLow hHigh hQ₀ hQ₁ hS₀ hS₁
  obtain ⟨hGhigh,hGlow,hGcap,hDcap,hGop,hDop,Dpert,hDpert⟩ :=
    hCoefficients hO hV hSlab hX hv hρ hβ hMap hw hb hbm.le hA₀ hLow hHigh G D hG hD hGform hDform
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hKa : K ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hCa : C ≤ P^c := hc.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hPower {x y : ℝ} (hx : 1 ≤ x) (hy : 2 ≤ y) : x+1 ≤ y*x := calc
    _ ≤ x+x := add_le_add le_rfl hx
    _ = 2*x := (two_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hy (zero_le_one.trans hx)
  have hPfixed {n : ℕ} (hn : n ≤ b+2) : K*((2:ℝ)^n*A₀+1)^2*A₀ ≤ P^r := by
    let j := b+2+a₀
    have hj : 1 ≤ P^j := one_le_pow₀ hP₁
    have hMul : (2:ℝ)^n*A₀ ≤ P^j := by
      rw [show j = b+2+a₀ from rfl,pow_add]
      exact mul_le_mul ((pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ hn))
        hA₀P hA₀.le (by positivity)
    have hSum : (2:ℝ)^n*A₀+1 ≤ P^(j+1) :=
      (add_le_add hMul (le_refl (1:ℝ))).trans ((hPower hj hP).trans_eq (pow_succ' P j).symm)
    calc
      _ ≤ P^k*(P^(j+1))^2*P^a₀ :=
        mul_le_mul (mul_le_mul hKa (pow_le_pow_left₀ (by positivity) hSum _) (by positivity)
          (by positivity)) hA₀P hA₀.le (by positivity)
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact congrArg (fun i : ℕ => P^i) (by dsimp only [r,j]; omega)
  have hFixed : K*((2:ℝ)^b*A₀+1)^2*A₀ ≤ P^a :=
    (hPfixed (by omega)).trans (pow_le_pow_right₀ hP₁ (by dsimp only [a]; omega))
  have hOperator : 1+C*(K*((2:ℝ)^(b+2)*A₀+1)^2*A₀) ≤ P^a := by
    have hProduct : C*(K*((2:ℝ)^(b+2)*A₀+1)^2*A₀) ≤ P^(c+r) := by
      rw [pow_add P c r]
      exact mul_le_mul hCa (hPfixed le_rfl) (by positivity) (by positivity)
    calc
      _ ≤ P^(c+r)+1 := by simpa only [add_comm (1:ℝ)] using (add_le_add (le_refl (1:ℝ)) hProduct)
      _ ≤ P^(c+r+1) := (hPower (one_le_pow₀ hP₁) hP).trans_eq (pow_succ' P (c+r)).symm
      _ ≤ P^a := pow_le_pow_right₀ hP₁ (le_max_left _ _)
  let z := P^(m+1)*Real.exp (((m:ℝ)+1)^4)
  have hPz : P ≤ z := calc
    _ ≤ P^(m+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hz₂ := hP.trans hPz
  have hz₁ := one_le_two.trans hz₂
  have hz₀ := zero_le_one.trans hz₁
  have hPow (j : ℕ) : z^j = Z j := by
    dsimp only [z,Z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (m+1) j]
  have hTwo : (2:ℝ)^m ≤ z := calc
    _ ≤ P^m := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ P^(m+1) := pow_le_pow_right₀ hP₁ (Nat.le_succ _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hS : (2:ℝ)^m*A₀+1 ≤ z^(a₀+2) := by
    have h := mul_le_mul hTwo (hA₀P.trans (pow_le_pow_left₀ hP₀ hPz _)) hA₀.le hz₀
    rw [← pow_succ' z a₀] at h
    exact (add_le_add h (le_refl (1:ℝ))).trans
      ((hPower (one_le_pow₀ hz₁) hz₂).trans_eq (pow_succ' z (a₀+1)).symm)
  have hHighCost : K*((2:ℝ)^m*A₀+1)^2*A₁ ≤ Z a*B := calc
    _ ≤ z^k*(z^(a₀+2))^2*(z^a₀*B) :=
      mul_le_mul (mul_le_mul (hKa.trans (pow_le_pow_left₀ hP₀ hPz _))
        (pow_le_pow_left₀ (by positivity) hS _) (by positivity) (by positivity))
        (hA₁P.trans_eq (by rw [hPow])) hA₁ (by positivity)
    _ = z^s*B := by
      rw [← pow_mul,← mul_assoc,← pow_add,← pow_add]
      exact congrArg (fun i : ℕ => z^i*B) (by dsimp only [s]; omega)
    _ ≤ z^a*B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁
      (le_trans (le_max_right a₀ s) (le_max_right (c+r+1) _))) (zero_le_one.trans hB)
    _ = Z a*B := by rw [hPow]
  have hWide : a₀ ≤ a := le_trans (le_max_left a₀ s) (le_max_right (c+r+1) _)
  have hPle : P^a₀ ≤ P^a := pow_le_pow_right₀ hP₁ hWide
  have hZle : Z a₀ ≤ Z a := by rw [← hPow,← hPow]; exact pow_le_pow_right₀ hz₁ hWide
  have hRaw : ∀ᵐ t ∂timeMeasure T,
      let Bound (j : ℕ) (A : ℝ) := ∀ l : List (Fin 3), l.length ≤ j →
        let U := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (M (t,x)-1))
        let W := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (L (t,x)))
        MemLp U 2 (volume : Measure Space) ∧ MemLp W 2 (volume : Measure Space) ∧
          lpNorm U 2 volume ≤ A ∧ lpNorm W 2 volume ≤ A
      Bound b A₀ ∧ Bound m A₁ := by
    filter_upwards [ae_timeInterior T] with t ht
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hBoth {n : ℕ} {A : ℝ} (h : Raw t₀ n A) (l : List (Fin 3)) (hl : l.length ≤ n) :
        let U := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (M (t,x)-1))
        let W := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (L (t,x)))
        MemLp U 2 (volume : Measure Space) ∧ MemLp W 2 (volume : Measure Space) ∧
          lpNorm U 2 volume ≤ A ∧ lpNorm W 2 volume ≤ A :=
      ⟨(h.1 l hl).1,(h.2 l hl).1,(h.1 l hl).2,(h.2 l hl).2⟩
    exact ⟨fun l hl => hBoth (hLow t₀) l (by omega),hBoth (hHigh t₀)⟩
  let N₀ := K*((2:ℝ)^b*A₀+1)^2*A₀
  let N₁ := K*((2:ℝ)^m*A₀+1)^2*A₁
  have hN₀ : 0 < N₀ := by dsimp only [N₀]; positivity
  have hN₁ : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  have hScale₀ := mul_le_mul_of_nonneg_right hPle hF₀
  have hScale₁ := mul_le_mul_of_nonneg_right hZle (add_nonneg hF (mul_nonneg (zero_le_one.trans hB) hF₀))
  exact hTrace (T := T) (P := P) (κ := κ) hT hP hκ (m := m) hbm
    (hκP.trans hPle) (hTp.trans hPle) (hTs.trans hPle) (hTi.trans hPle)
    G D Dpert hG hD (O := O) (V := V) hO hV hSlab (X := X) (v := v) (ρ := ρ) (β := β)
    hX hv hρ hβ hMap hw hPos hFlow flow mass hCinv hMargin hInv hInvBound
    hGform hDform hM hJ
    (fun l _ hl => (hGcap l hl).mono fun _ hz => hz.trans hOperator)
    (fun l _ hl => (hDcap l hl).mono fun _ hz => hz.trans hOperator)
    (fun t l hl => (hGhigh t l hl).1) p d₀ d₁ Q hp hQ hEq hCo
    (Γ₀ := N₀) (Γ₁ := N₁) (B₀ := N₀) (B₁ := N₁) (A₀ := A₀) (A₁ := A₁)
    (B := B) (F₀ := F₀) (F := F)
    hN₀ hN₁ hN₀ hN₁ hA₀ hA₁ hB hF₀ hF hGlow (fun t l hl => (hGhigh t l hl).2)
    hFixed hFixed (hA₀P.trans hPle) hHighCost hHighCost (hA₁P.trans (mul_le_mul_of_nonneg_right hZle
      (zero_le_one.trans hB))) hRaw (hGop.trans hOperator) (hDop.trans hOperator) hDpert
    (hQ₀.trans hScale₀) (hQ₁.trans hScale₁) (hS₀.trans hScale₀) (hS₁.trans hScale₁)

end ChaplyginBlowup.Acoustic
