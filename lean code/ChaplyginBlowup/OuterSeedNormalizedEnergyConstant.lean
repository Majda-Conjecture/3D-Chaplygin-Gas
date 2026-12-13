import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry

/-! Keep the physical time power of the zero-order energy constant at the
seed. Each velocity-gradient and mass-residual factor occurs with a time
factor; the only remaining overall time scale is the square root. -/
noncomputable section
open MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz Variational

private theorem normalizeEnergy (T A D B C k V Γ E L : ℝ) (hT : 0 ≤ T) :
    let S := C*Real.sqrt T
    let J := A*(2*(Real.sqrt T/k*E*(1+T*V)*(1+T*(V+Γ/2))))
    let M := 2*V+Γ
    let ell := T*L
    S+(J+S*(M*D*((1+M*ell)*(ell/k))))*(2*(B+(B*(2*V)*Real.sqrt T)*S)) =
      Real.sqrt T*(C+(A*(2*(k⁻¹*E*(1+T*V)*(1+(T*V+T*Γ/2))))+
        C*((2*(T*V)+T*Γ)*D*((1+(2*(T*V)+T*Γ)*L)*(L/k))))*(2*(B+B*(2*(T*V))*C))) := by
  dsimp only
  generalize hx : Real.sqrt T = x
  have h : x^2 = T := by rw [← hx,Real.sq_sqrt hT]
  rw [← h]
  ring

set_option maxHeartbeats 8000000 in
/-- The constant multiplying sqrt T is fixed before the gradient size,
the physical slab, the Mach number and the truncation order are selected. -/
theorem ManuscriptNewtonTrialLowGeometry.exists_sqrt_time_energy_bound
    {d D C κmin E : ℝ} (hd : 0 < d) (_hD : 0 ≤ D) (hC : 0 ≤ C) (hκ : 0 < κmin) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T κ : ℝ}, 0 ≤ T → κmin ≤ κ → ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
      Real.exp (massIntegral T c v) ≤ E →
      let V := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
      let Γ := lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T)
      energyConstant T d D C κ c v ≤ K*Real.sqrt T*(1+T*(V+Γ))^3 := by
  let A := Real.sqrt D
  let B := Real.sqrt d⁻¹
  let S := 2*C*((d^2)⁻¹+massEstimateConstant)*(D^2+1)
  let l := (1+E)/Real.pi
  let j := A*(2*(κmin⁻¹*E))
  let z := (2*A)*((1+2*l)*(l/κmin))
  let w := 2*(B+B*2*S)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have S0 : 0 ≤ S := by dsimp only [S]; have := massEstimateConstant_pos; positivity
  have l0 : 0 ≤ l := div_nonneg (add_nonneg zero_le_one hE) Real.pi_pos.le
  have j0 : 0 ≤ j := by dsimp only [j]; positivity
  have z0 : 0 ≤ z := by dsimp only [z]; positivity
  have w0 : 0 ≤ w := by dsimp only [w]; positivity
  refine ⟨1+S+(j+S*z)*w,by positivity,?_⟩
  intro T κ hT hk c v he V Γ
  let R := massIntegral T c v
  let L := Real.exp (R/2)/Real.pi
  let M := 2*(T*V)+T*Γ
  let H := 1+T*(V+Γ)
  have v0 : 0 ≤ V := lpNorm_nonneg
  have γ0 : 0 ≤ Γ := lpNorm_nonneg
  have h1 : 1 ≤ H := le_add_of_nonneg_right (mul_nonneg hT (add_nonneg v0 γ0))
  have h0 := zero_le_one.trans h1
  have hk0 := hκ.trans_le hk
  have hi := inv_anti₀ hκ hk
  have half : Real.exp (R/2) ≤ 1+E := by
    by_cases hr : 0 ≤ R
    · exact ((Real.exp_le_exp.mpr (by linarith only [hr] : R/2 ≤ R)).trans he).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.exp_le_one_iff.mpr (by linarith only [le_of_not_ge hr] : R/2 ≤ 0)).trans
        (le_add_of_nonneg_right hE)
  have hl : L ≤ l := div_le_div_of_nonneg_right half Real.pi_pos.le
  have hl0 : 0 ≤ L := div_nonneg (Real.exp_nonneg _) Real.pi_pos.le
  have m0 : 0 ≤ M := by dsimp only [M]; positivity
  have mH : M ≤ 2*H := by dsimp only [M,H]; linarith only [mul_nonneg hT γ0]
  have bV : 1+T*V ≤ H := by dsimp only [H]; linarith only [mul_nonneg hT γ0]
  have bG : 1+(T*V+T*Γ/2) ≤ H := by dsimp only [H]; linarith only [mul_nonneg hT γ0]
  have vH : T*V ≤ H := by linarith only [bV]
  let J := A*(2*(κ⁻¹*Real.exp R*(1+T*V)*(1+(T*V+T*Γ/2))))
  let Z := M*A*((1+M*L)*(L/κ))
  let W := 2*(B+B*(2*(T*V))*S)
  have hJ : J ≤ j*H^2 := calc
    _ ≤ A*(2*(κmin⁻¹*E*H*H)) := by dsimp only [J]; gcongr
    _ = _ := by dsimp only [j]; ring
  have hML : 1+M*L ≤ (1+2*l)*H := calc
    _ ≤ H+(2*H)*l := add_le_add h1 (mul_le_mul mH hl hl0 (by positivity))
    _ = _ := by ring
  have hLk : L/κ ≤ l/κmin := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul hl hi (inv_nonneg.mpr hk0.le) l0
  have hZ : Z ≤ z*H^2 := calc
    _ ≤ (2*H)*A*(((1+2*l)*H)*(l/κmin)) := by dsimp only [Z]; gcongr
    _ = _ := by dsimp only [z]; ring
  have hW : W ≤ w*H := calc
    _ ≤ 2*(B*H+B*(2*H)*S) := by
      dsimp only [W]
      gcongr
      exact le_mul_of_one_le_right B0 h1
    _ = _ := by dsimp only [w]; ring
  have form : energyConstant T d D C κ c v = Real.sqrt T*(S+(J+S*Z)*W) := by
    have hn := normalizeEnergy T A A B S κ V Γ (Real.exp R) L hT
    refine Eq.trans ?_ hn
    have first : (Real.sqrt D⁻¹)⁻¹ = A := by simp only [A,Real.sqrt_inv,inv_inv]
    have second : Real.sqrt (D⁻¹)⁻¹ = A := by simp only [A,inv_inv]
    have scale : (2*C*((d^2)⁻¹+massEstimateConstant)*Real.sqrt T)*(D^2+1) = S*Real.sqrt T := by
      dsimp only [S]
      ring
    have length : T/Real.pi*Real.exp (R/2) = T*L := by dsimp only [L]; ring
    unfold energyConstant
    dsimp only
    rw [first,second,scale,length]
    congr 12
  have W0 : 0 ≤ W := by dsimp only [W]; positivity
  have hJW : (J+S*Z)*W ≤ ((j+S*z)*H^2)*(w*H) :=
    mul_le_mul (by calc
      _ ≤ j*H^2+S*(z*H^2) := add_le_add hJ (mul_le_mul_of_nonneg_left hZ S0)
      _ = _ := by ring) hW W0 (by positivity)
  have hsmall : S ≤ S*H^3 := le_mul_of_one_le_right S0 (one_le_pow₀ h1)
  rw [form]
  calc
    _ ≤ Real.sqrt T*(S*H^3+((j+S*z)*H^2)*(w*H)) := mul_le_mul_of_nonneg_left (add_le_add hsmall hJW) (Real.sqrt_nonneg _)
    _ = (S+(j+S*z)*w)*Real.sqrt T*H^3 := by ring
    _ ≤ (1+S+(j+S*z)*w)*Real.sqrt T*H^3 := by gcongr; linarith

end ChaplyginBlowup.Acoustic
