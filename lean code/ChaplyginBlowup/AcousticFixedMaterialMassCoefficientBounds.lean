import ChaplyginBlowup.AcousticMaterialMassCoefficientBounds
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! Fixed-order bounds for the decaying coefficients in the scalar
material residual, on the physical closed time slab. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 18000000 in
theorem exists_fixedMaterialMassSliceCoefficient_pointwise_bounds (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ}, 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ P^a₀ →
    let A (i : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ :=
      match i with
      | .inl j => (-((c (t,x))⁻¹)*(gradient (fun y : Space => c (t,y)) x) j : ℝ)
      | .inr false => ((c (t,x))⁻¹-1 : ℝ)
      | .inr true => (⟪v (t,x),conjugatingLogGradient a R x⟫_ℝ+γ (t,x) : ℝ)
    (∀ i t, ContDiff ℝ ∞ (A i t)) ∧
    ∀ i (w : List (Fin 3)), w.length < b →
      ∀ t x, ‖orderedDerivative (w.map axis) (A i t) x‖ ≤ P^d := by
  obtain ⟨C,hC,hCoefficient⟩ := exists_materialMassCoefficient_wordLp_bounds
  obtain ⟨S,hS,hSup⟩ := exists_twoDerivative_spatialCoefficient_sup_bound (E := ℂ)
  let m := b+1
  let E := Real.exp (8*((m:ℝ)+1)^3)
  let W := (3:ℝ)/2*(2:ℝ)^((m+1)^2)
  let U := (2:ℝ)^m
  let L := ‖ContinuousLinearMap.mul ℝ ℝ‖
  let Jcost := ‖innerSL ℝ (E := Space)‖
  let K := E+(1+U*Jcost*W)+(1+U*C*L*(E+E))
  let e := 4*(m+1)+2*a₀
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (12*S*K) (by norm_num : (1:ℝ)<2)
  refine ⟨k+e,?_⟩
  intro T P a R hP hR ha c γ v I hRange hc hv hγ G Γ B hG hΓ hG₀ hΓ₀ hLow A
  let N := (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hBackground := pressureBackground_derivative_norms_of_SobolevTrace (b+2) G Γ B hG hΓ hG₀ hΓ₀ hv hc hγ
  have hN : 0 < N := mul_pos (by positivity) (zero_lt_one.trans_le hBackground.1)
  have hAt (t : I) := by
    let cₜ (z : SpaceTime) := c (t,z.2)
    have hSmooth : ContDiff ℝ ∞ cₜ := (hc t).comp contDiff_snd
    have hD (x : Space) : DifferentiableAt ℝ cₜ ((t:ℝ),x) :=
      hSmooth.differentiable (by simp) _
    have hGrad (x : Space) : spatialGradient cₜ ((t:ℝ),x) = gradient (fun y : Space => c (t,y)) x :=
      spatialGradient_slice (hD x)
    obtain ⟨hv₀,hc₀,hγ₀⟩ := hBackground.2 t
    have hSm : (3:ℝ)^(b+2)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
        (zero_le_one.trans hBackground.1)
    have hFields (j : ℕ) (hj : j ≤ m) :
        MemLp (iteratedFDeriv ℝ j (fun x : Space => v (t,x))) 2 volume ∧
        lpNorm (iteratedFDeriv ℝ j (fun x : Space => v (t,x))) 2 volume ≤ N ∧
        MemLp (iteratedFDeriv ℝ j (fun x : Space => γ (t,x))) 2 volume ∧
        lpNorm (iteratedFDeriv ℝ j (fun x : Space => γ (t,x))) 2 volume ≤ N :=
      ⟨(hv₀ j (by dsimp only [m] at hj; omega)).1,(hv₀ j (by dsimp only [m] at hj; omega)).2,
        (hγ₀ j (by dsimp only [m] at hj; omega)).1,(hγ₀ j (by dsimp only [m] at hj; omega)).2.trans hSm⟩
    have h := hCoefficient (a := a) hP (zero_lt_one.trans_le hR) (by omega : 4 ≤ b)
      (show b ≤ m by dsimp only [m]; omega) (t:ℝ) cₜ γ v hD (hRange t) (hc t) (hv t) (hγ t)
      hN hN (fun j hj => (hc₀ j hj).1)
      (fun j hj => (hc₀ j (by omega)).2.trans hSm) (fun j hj => (hc₀ j hj).2.trans hSm)
      (fun j hj => hFields j (by dsimp only [m]; omega)) hFields
    dsimp only at h
    simp only [hGrad] at h
    exact h
  let V (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)
  let Wactual := |a| * (max 1 R⁻¹)^(m+1)*(2:ℝ)^((m+1)^2)
  let Bmass := (V m+(1+U*Jcost*Wactual)+(1+U*C*L*(V m+V b)*N))*N
  have hVmono : V b ≤ V m := by
    dsimp only [V]
    refine mul_le_mul (pow_le_pow_right₀ hP₁ (by dsimp only [m]; omega)) ?_ (by positivity) (by positivity)
    have hbm : (b:ℝ)+1 ≤ (m:ℝ)+1 := by
      have h : b ≤ m := by dsimp only [m]; omega
      have h₂ : (b:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
      exact add_le_add h₂ le_rfl
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbm 3) (by norm_num))
  have hW : Wactual ≤ W := by
    have hRinv : max 1 R⁻¹ = 1 := max_eq_left (by
      simpa only [inv_one] using inv_anti₀ (by norm_num : (0:ℝ)<1) hR)
    dsimp only [Wactual,W]
    rw [hRinv,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hPpow : 1 ≤ P^(4*(m+1)+a₀) := one_le_pow₀ hP₁
  have hBmass : Bmass ≤ K*P^e := by
    let p := P^(4*(m+1)+a₀)
    have hp : 1 ≤ p := hPpow
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hV : V m = E*P^(4*(m+1)) := by dsimp only [V,E]; exact mul_comm _ _
    have hVsum : (V m+V b)*N ≤ (E+E)*p := calc
      _ ≤ (V m+V m)*P^a₀ := mul_le_mul (add_le_add le_rfl hVmono) hLow hN.le
        (by dsimp only [V]; positivity)
      _ = (E+E)*p := by rw [hV]; dsimp only [p]; rw [pow_add]; ring
    have hVcap : V m ≤ E*p := by
      rw [hV]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP₁ (Nat.le_add_right _ _)) hE
    have hUJ : 0 ≤ U*Jcost := by dsimp only [U,Jcost]; positivity
    have hWterm : 1+U*Jcost*Wactual ≤ (1+U*Jcost*W)*p := calc
      _ ≤ 1+U*Jcost*W := add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hUJ)
      _ ≤ _ := le_mul_of_one_le_right (by dsimp only [U,Jcost,W]; positivity) hp
    have hMterm : 1+U*C*L*(V m+V b)*N ≤ (1+U*C*L*(E+E))*p := calc
      _ = 1+(U*C*L)*((V m+V b)*N) := by ring
      _ ≤ p+(U*C*L)*((E+E)*p) := add_le_add hp
        (mul_le_mul_of_nonneg_left hVsum (by dsimp only [U,L]; positivity))
      _ = _ := by ring
    calc
      Bmass ≤ (E*p+(1+U*Jcost*W)*p+(1+U*C*L*(E+E))*p)*P^a₀ :=
        mul_le_mul (add_le_add (add_le_add hVcap hWterm) hMterm) hLow hN.le
          (by dsimp only [U,Jcost,W,L,p]; positivity)
      _ = K*P^e := by
        dsimp only [K,e,p]
        rw [show 4*(m+1)+2*a₀ = (4*(m+1)+a₀)+a₀ by omega,pow_add]
        ring
  refine ⟨fun i t => (hAt t).1 i,?_⟩
  intro i w hw t x
  let D := orderedDerivative (w.map axis) (A i t)
  have hD : ContDiff ℝ ∞ D :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ ((hAt t).1 i).contDiffOn)
  have hInner (l : List (Fin 3)) (hl : l.length ≤ 2) :
      MemLp (Sobolev.coordinateJet D l) 2 (volume : Measure Space) ∧
      lpNorm (Sobolev.coordinateJet D l) 2 volume ≤ Bmass := by
    rw [Sobolev.coordinateJet,← orderedDerivative_append_eq,← List.map_append]
    exact (hAt t).2.2.1 i (l++w) (by simp only [List.length_append]; dsimp only [m]; omega)
  have h := hSup hD (hInner [] (by simp)).1 (fun j => (hInner [j] (by simp)).1)
    (fun j => (hInner [j,j] (by simp)).1) x
  have h₀ : lpNorm D 2 volume ≤ Bmass := (hInner [] (by simp)).2
  calc
    ‖D x‖ ≤ S*∑ j : Fin 3, (lpNorm D 2 volume+2*lpNorm (Sobolev.coordinateJet D [j]) 2 volume+
        lpNorm (Sobolev.coordinateJet D [j,j]) 2 volume) := h
    _ ≤ S*∑ _j : Fin 3, (Bmass+2*Bmass+Bmass) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => add_le_add (add_le_add h₀
        (mul_le_mul_of_nonneg_left (hInner [j] (by simp)).2 (by norm_num))) (hInner [j,j] (by simp)).2) hS.le
    _ = 12*S*Bmass := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    _ ≤ (12*S*K)*P^e := (mul_le_mul_of_nonneg_left hBmass (by positivity)).trans_eq (by ring)
    _ ≤ P^k*P^e := mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) (by positivity)
    _ = _ := (pow_add _ _ _).symm

set_option maxHeartbeats 18000000 in
theorem exists_fixedMaterialMassCoefficient_pointwise_bounds (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ}, 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ ∞ c O →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (B : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ B ≤ P^a₀ →
    let A (i : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ :=
      match i with
      | .inl j => (-((c (t,x))⁻¹)*spatialGradient c (t,x) j : ℝ)
      | .inr false => ((c (t,x))⁻¹-1 : ℝ)
      | .inr true => (⟪v (t,x),conjugatingLogGradient a R x⟫_ℝ+γ (t,x) : ℝ)
    (∀ i t, ContDiff ℝ ∞ (A i t)) ∧
    ∀ i (w : List (Fin 3)), w.length < b →
      ∀ t x, ‖orderedDerivative (w.map axis) (A i t) x‖ ≤ P^d := by
  obtain ⟨d,h⟩ := exists_fixedMaterialMassSliceCoefficient_pointwise_bounds b a₀ hb
  refine ⟨d,?_⟩
  intro T P a R hP hR ha O hO hSlab c γ v I hRange hcJoint hc hv hγ G Γ B hG hΓ hG₀ hΓ₀ hLow
  have hGrad (t : I) (x : Space) : spatialGradient c (t,x) = gradient (fun y : Space => c (t,y)) x :=
    spatialGradient_slice ((hcJoint.contDiffAt (hO.mem_nhds (hSlab ⟨t.property,mem_univ x⟩))).differentiableAt (by simp))
  simpa only [hGrad] using (h (a := a) hP hR ha c γ v hRange hc hv hγ G Γ B hG hΓ hG₀ hΓ₀ hLow)

set_option maxHeartbeats 18000000 in
theorem fixedMaterialMassSliceCoefficient_continuousTrace
    {T P a R : ℝ} {n : ℕ} (hP : 0 < P) (hR : 0 < R)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let I := Icc (0:ℝ) T
    (∀ t : I, ∀ x, P⁻¹ ≤ c (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let g := conjugatingLogGradient a R
    let A (i : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ :=
      match i with
      | .inl j => (-((c (t,x))⁻¹)*(gradient (fun y : Space => c (t,y)) x) j : ℝ)
      | .inr false => ((c (t,x))⁻¹-1 : ℝ)
      | .inr true => (⟪v (t,x),g x⟫_ℝ+γ (t,x) : ℝ)
    ∀ i, HasContinuousBoundedSpatialDerivativesTo n (A i) := by
  intro I hRange hc hv hγ G Γ hG hΓ hG₀ hΓ₀ g A
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let C₀ (t : I) (x : Space) := c (t,x)-1
  let V (t : I) (x : Space) := v (t,x)
  let Γₛ (t : I) (x : Space) := γ (t,x)
  let ρ (t : I) (x : Space) := (c (t,x))⁻¹
  let D (i : Fin 3) : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (axis i)
  let ξ (i : Fin 3) (t : I) := directional (axis i) (C₀ t)
  let N : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hC₀ (t : I) : ContDiff ℝ ∞ (C₀ t) := (hc t).sub contDiff_const
  have hF (t : I) : ContDiff ℝ ∞ (F t) := energyPairMap.contDiff.comp ((hC₀ t).prodMk (hv t))
  have hFJ : HasContinuousBoundedSpatialDerivativesTo (n+1) F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) G F hF hG hG₀
  have hC₀J : HasContinuousBoundedSpatialDerivativesTo (n+1) C₀ :=
    hFJ.map (WithLp.fstL 2 ℝ ℝ Space) hF
  have hF₀ : HasContinuousBoundedSpatialDerivativesTo n F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) G F hF hG hG₀
  have hC₀J₀ : HasContinuousBoundedSpatialDerivativesTo n C₀ :=
    hF₀.map (WithLp.fstL 2 ℝ ℝ Space) hF
  have hCJ : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) (x : Space) => c (t,x)) := by
    simpa only [C₀,sub_add_cancel] using hC₀J₀.add
      (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)) hC₀ (fun _ => contDiff_const)
  have hVJ : HasContinuousBoundedSpatialDerivativesTo n V := hF₀.map (WithLp.sndL 2 ℝ ℝ Space) hF
  have hΓJ : HasContinuousBoundedSpatialDerivativesTo n Γₛ :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ Γₛ hγ hΓ hΓ₀
  have hρ (t : I) : ContDiff ℝ ∞ (ρ t) :=
    (hc t).inv fun x => ((inv_pos.mpr hP).trans_le (hRange t x)).ne'
  have hρJ : HasContinuousBoundedSpatialDerivativesTo n ρ := hCJ.inv (inv_pos.mpr hP) hc hRange
  have hξ (i : Fin 3) (t : I) : ContDiff ℝ ∞ (ξ i t) :=
    (D i).contDiff.comp ((hC₀ t).fderiv_right (by simp))
  have hξJ (i : Fin 3) : HasContinuousBoundedSpatialDerivativesTo n (ξ i) :=
    (hC₀J.fderiv hC₀).map (D i) (fun t => (hC₀ t).fderiv_right (by simp))
  have hξeq (i : Fin 3) (t : I) (x : Space) : ξ i t x = (gradient (fun y : Space => c (t,y)) x) i := by
    change directional (axis i) (fun y => c (t,y)-1) x = _
    rw [directional,fderiv_sub_const,← inner_gradient_left,Newtonian.inner_axis]
  obtain ⟨Q,hQ,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hgJ : HasContinuousBoundedSpatialDerivativesTo (T := T) n (fun _ => g) :=
    HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg (fun l _ => ⟨Q l,hQ l⟩)
  intro i
  cases i with
  | inl i =>
    have hEq : A (.inl i) = fun t x => Complex.ofRealCLM (N (ρ t x*ξ i t x)) := by
      funext t x
      simp only [A,hξeq,ρ,N,neg_apply,id_apply,neg_mul,Complex.ofRealCLM_apply]
    rw [hEq]
    have hProd := hρJ.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hξJ i) hρ (hξ i)
    exact (hProd.map N (fun t => (hρ t).mul (hξ i t))).map Complex.ofRealCLM
      (fun t => N.contDiff.comp ((hρ t).mul (hξ i t)))
  | inr i =>
    cases i
    · exact (hρJ.sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
          hρ (fun _ => contDiff_const)).map Complex.ofRealCLM (fun t => (hρ t).sub contDiff_const)
    · have hInner := hVJ.bilinear (innerSL ℝ (E := Space)) hgJ hv (fun _ => hg)
      exact (hInner.add hΓJ (fun t => (hv t).inner ℝ hg) hγ).map Complex.ofRealCLM
          (fun t => ((hv t).inner ℝ hg).add (hγ t))

set_option maxHeartbeats 18000000 in
theorem fixedMaterialMassCoefficient_continuousTrace
    {T P a R : ℝ} {n : ℕ} (hP : 0 < P) (hR : 0 < R)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let I := Icc (0:ℝ) T
    (∀ t : I, ∀ x, P⁻¹ ≤ c (t,x)) →
    ContDiffOn ℝ ∞ c O →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let g := conjugatingLogGradient a R
    let A (i : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ :=
      match i with
      | .inl j => (-((c (t,x))⁻¹)*spatialGradient c (t,x) j : ℝ)
      | .inr false => ((c (t,x))⁻¹-1 : ℝ)
      | .inr true => (⟪v (t,x),g x⟫_ℝ+γ (t,x) : ℝ)
    ∀ i, HasContinuousBoundedSpatialDerivativesTo n (A i) := by
  intro I hRange hcJoint hc hv hγ G Γ hG hΓ hG₀ hΓ₀
  have hGrad (t : I) (x : Space) : spatialGradient c (t,x) = gradient (fun y : Space => c (t,y)) x :=
    spatialGradient_slice ((hcJoint.contDiffAt (hO.mem_nhds (hSlab ⟨t.property,mem_univ x⟩))).differentiableAt (by simp))
  simpa only [hGrad] using fixedMaterialMassSliceCoefficient_continuousTrace (a := a) (n := n) hP hR
    hRange hc hv hγ G Γ hG hΓ hG₀ hΓ₀

set_option maxHeartbeats 9000000 in
theorem fixedMaterialMassWeight_bounds {T a R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    let I := Icc (0:ℝ) T
    let g := conjugatingLogGradient a R
    let B (i : Fin 3) (_ : I) (x : Space) : ℂ := (-(g x i):ℝ)
    (∀ i t, ContDiff ℝ ∞ (B i t)) ∧
    (∀ i, HasContinuousBoundedSpatialDerivativesTo n (B i)) ∧
    (∀ i t, MemLp (B i t) ⊤ (volume : Measure Space)) ∧
    ∀ i (w : List (Fin 3)), w.length ≤ n → ∀ t x,
      ‖orderedDerivative (w.map axis) (B i t) x‖ ≤ |a| * (2:ℝ)^((n+1)^2) := by
  intro I g B
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR₀
  let L (i : Fin 3) : Space →L[ℝ] ℂ := -(Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ))
  have hEq (i : Fin 3) : B i = fun (_ : I) => L i ∘ g := by
    funext t x
    simp only [B,L,Function.comp_apply,neg_apply,comp_apply,PiLp.proj_apply,Complex.ofRealCLM_apply,Complex.ofReal_neg]
  have hL (i : Fin 3) : ‖L i‖ ≤ 1 := by
    apply (L i).opNorm_le_bound zero_le_one
    intro x
    simpa only [L,neg_apply,norm_neg,comp_apply,PiLp.proj_apply,Complex.ofRealCLM_apply,Complex.norm_real,one_mul]
      using PiLp.norm_apply_le x i
  obtain ⟨D,hD,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR₀
  have hG : HasContinuousBoundedSpatialDerivativesTo (T := T) n (fun _ => g) :=
    HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg (fun l _ => ⟨D l,hD l⟩)
  have hSmooth (i : Fin 3) (t : I) : ContDiff ℝ ∞ (B i t) := by
    rw [hEq]
    exact (L i).contDiff.comp hg
  have hWord (i : Fin 3) (l : List Space) (t : I) (x : Space) :
      ‖orderedDerivative l (B i t) x‖ ≤ ‖orderedDerivative l g x‖ := by
    rw [hEq,orderedDerivative_map isOpen_univ l (L i) hg.contDiffOn (mem_univ x)]
    exact ((L i).le_of_opNorm_le (hL i) _).trans_eq (one_mul _)
  refine ⟨hSmooth,fun i => ?_,fun i t => ?_,?_⟩
  · rw [hEq]
    exact hG.map (L i) (fun _ => hg)
  · exact memLp_top_of_bound (hSmooth i t).continuous.aestronglyMeasurable (D [])
      (Filter.Eventually.of_forall fun x => (hWord i [] t x).trans (hD [] x))
  · intro i w hw t x
    have h := norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR₀ w hw x
    have hRinv : max 1 R⁻¹ = 1 := max_eq_left (by
      simpa only [inv_one] using inv_anti₀ (by norm_num : (0:ℝ)<1) hR)
    exact (hWord i _ t x).trans (by simpa only [hRinv,one_pow,mul_one] using h)

end ChaplyginBlowup.Acoustic
