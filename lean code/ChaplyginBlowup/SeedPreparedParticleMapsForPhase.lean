import ChaplyginBlowup.SeedActualFiniteProfileCone
import ChaplyginBlowup.RayMaterialUniqueness

/-! Recover the particle maps for a previously chosen finite seed. The
transported phase supplied by the flow is identified with the stored phase
using the same velocity, phase datum and material derivative. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxHeartbeats 3500000 in
theorem PreparedFiniteSeedHistory.particle_maps_for_its_phase
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hX₀ : 2 ≤ X₀) (hτ : 0 < τ) (hμ : 0 < μ) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∃ X Y : SpaceTime → Space, ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧ (∀ x, X (0,x) = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (w.v t (X (t,x))) I t) ∧
      (∀ z ∈ S, φ z = ⟪axis 0,Y z⟫_ℝ) ∧ (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) := by
  intro T I S
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨_,_,⟨Z,_,_,read,sp,_,_,density,time,_⟩,sol,iv,ir,_,sφ,_,_,_,_,geo,initial,_⟩ := data
  have components (t : I) (x : Space) : w.v t x = (Z [] t x).snd ∧ (w.ρ t x)⁻¹ = 1+(Z [] t x).fst := by
    have hv := congrArg (fun u : AcousticFibre => u.snd) (read t x)
    have hc := congrArg (fun u : AcousticFibre => u.fst) (read t x)
    change w.v t x = 0+(Z [] t x).snd at hv
    exact ⟨by simpa only [zero_add] using hv,hc⟩
  have odd : Function.Odd (w.v 0) := by
    rw [iv]
    intro x
    simp only [Pi.smul_apply,seedBaseField_odd X₀ x,smul_neg]
  have even : Function.Even (w.ρ 0) := by rw [ir]; exact fun _ => rfl
  have cap (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) : ‖w.v t x‖+(w.ρ t x)⁻¹ ≤ ‖Z []‖+2 := by
    let u : I := ⟨t,Ico_subset_Icc_self ht⟩
    have hv := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (Z [] u x)
    have vlim := hv.trans (((Z [] u).norm_coe_le_norm x).trans ((Z []).norm_coe_le_norm u))
    have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) (density u x).1
    norm_num only [one_div,inv_inv] at c
    exact add_le_add ((components u x).1 ▸ vlim) c
  have sym := sol.odd_even_of_initial (by positivity : 0 ≤ ‖Z []‖+2) cap odd even
  obtain ⟨X,Y,ψ,n,U,sX,sY,sψ,_,_,ini,inv,along,_,eik,_,_,_,_,paths,_⟩ :=
    exists_firstPacketPaths_with_normal_on_preparedBase (μ := μ) hT hX₀ w Z sym components sp
      (fun l => by obtain ⟨F,f,der⟩ := time l; exact ⟨F,f,fun t => der t hT.le⟩)
  have ode (t : ℝ) (ht : t ∈ I) (x : Space) := (paths ⟨t,ht⟩ x).2.2.1
  have same : EqOn φ ψ S := particleMaterial_eqOn_of_sameCauchyProblem hT (X := X)
    (v := fun z => w.v z.1 z.2) (B := fun _ => (0 : ℝ →L[ℝ] ℝ)) (F := fun _ => (0:ℝ))
    (sX.of_le (by simp)) (fun t _ x => ⟨Y (t,x),(inv t x).2⟩) ode continuousOn_const continuousOn_const
    (sφ.differentiableOn (by simp)) (sψ.differentiableOn (by simp))
    (fun z hz => by simpa only [zero_apply,zero_add] using (geo z hz).2.2)
    (fun z hz => by simpa only [zero_apply,zero_add] using (eik z hz).2.2)
    (fun x => by
      have h := along 0 x
      rw [(ini x).1,real_inner_comm,Newtonian.inner_axis] at h
      exact (initial x).trans h.symm)
  refine ⟨X,Y,sX,sY,inv,fun x => (ini x).1,ode,?_,sym⟩
  intro z hz
  have h := along z.1 (Y z)
  change ψ (z.1,X (z.1,Y (z.1,z.2))) = _ at h
  rw [(inv z.1 z.2).2] at h
  exact (same hz).trans h

end ChaplyginBlowup.Seed
