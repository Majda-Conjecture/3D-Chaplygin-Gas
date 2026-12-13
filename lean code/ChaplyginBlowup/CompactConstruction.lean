import ChaplyginBlowup.CompactReferenceData
import ChaplyginBlowup.CompactFlowSupport
import ChaplyginBlowup.AnnulusFinitePropagation
import ChaplyginBlowup.SobolevCompactTrajectory

/-! The actual compact construction from Section 7. A single glued field
has the truncated trace, the Sobolev time regularity, and the original peak. -/

noncomputable section

open Set Metric Filter
open scoped ENNReal ZeroAtInfty Topology

namespace ChaplyginBlowup.Gluing

private theorem hasCompactSupport_of_zero_outside {E : Type*} [Zero E]
    {f : Space → E} {r : ℝ} (hf : ∀ x, r < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  have hK := isCompact_closedBall (0:Space) r
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal (fun x hx => ?_) hK.isClosed
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hf x h)

theorem speed_bound_of_endpoint {u : Flow} {T : ℝ} (hE : EndpointState u T)
    (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) : ‖u.v t x‖+(u.ρ t x)⁻¹ ≤ 3 := by
  obtain ⟨V,P,hU,hRange⟩ := hE
  let a : Icc (0:ℝ) T := ⟨t,ht.1,ht.2.le⟩
  obtain ⟨hv,hp⟩ := hU a ht.2 x
  obtain ⟨hV,hLo,_⟩ := hRange a x
  rw [hv] at hV
  rw [hp,sub_add_cancel] at hLo
  have hHalf : (0:ℝ) < 1/2 := by norm_num
  have hi : (u.ρ t x)⁻¹ ≤ 2 :=
    ((inv_le_inv₀ (hHalf.trans_le hLo) hHalf).2 hLo).trans_eq (by norm_num)
  exact (add_le_add hV hi).trans_eq (by norm_num)

private theorem exists_compactC0Curve {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {K : Set Space} (hK : IsCompact K) {f : ℝ × Space → E}
    (hf : ContinuousOn f (Icc 0 T ×ˢ (univ : Set Space)))
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, f (t,x) = 0) :
    ∃ V : C(Icc (0:ℝ) T, C₀(Space,E)), ∀ t x, V t x = f (t,x) := by
  let W (t : Icc (0:ℝ) T) : C₀(Space,E) :=
    { toFun := fun x => f (t,x)
      continuous_toFun := continuousOn_univ.mp
        (hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ _ => ⟨t.property,mem_univ _⟩))
      zero_at_infty' := by
        apply tendsto_const_nhds.congr'
        filter_upwards [hK.compl_mem_cocompact] with x hx
        exact (hS t t.property x hx).symm }
  have hUC := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨⟨W,?_⟩,fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun a ha => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro x
  change dist (f (a,x)) (f (t,x)) ≤ ε/2
  by_cases hx : x ∈ K
  · change dist (a:ℝ) (t:ℝ) < δ at ha
    have h : dist ((a:ℝ),x) ((t:ℝ),x) < δ := by
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using ha
    exact (hMod _ ⟨a.property,hx⟩ _ ⟨t.property,hx⟩ h).le
  · rw [hS a a.property x hx,hS t t.property x hx,dist_self]
    exact (half_pos hε).le

private theorem exterior_endpoint_of_compact_trace {w : Flow} {S T R : ℝ}
    (hw : SolvesOn w S) (hT : 0 < T) (hTS : T < S)
    (hInit : ∀ x, R < ‖x‖ → w.v 0 x = 0 ∧ w.ρ 0 x = 1)
    (hBound : ∀ t ∈ Ico 0 T, ∀ x, ‖w.v t x‖ ≤ 1 ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2) :
    EndpointState w T := by
  let K := closedBall (0:Space) (R+T)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hI : Icc 0 T ⊆ Ico 0 S := fun _ ht => ⟨ht.1,ht.2.trans_lt hTS⟩
  have hS (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) :
      w.v t x = 0 ∧ w.ρ t x = 1 := by
    have hx' : R+T < ‖x‖ := lt_of_not_ge fun h => hx (by simpa only [K,mem_closedBall,dist_zero_right] using h)
    exact flow_constant_outside_expanding_ball hw hInit t (hI ht) x
      ((add_le_add_right ht.2 R).trans_lt hx')
  have hV := hw.smoothV.continuousOn.mono (prod_mono hI Subset.rfl)
  have hρ : ContinuousOn (fun z : ℝ × Space => w.ρ z.1 z.2-1) (Icc 0 T ×ˢ (univ : Set Space)) :=
    (hw.smoothRho.continuousOn.mono (prod_mono hI Subset.rfl)).sub continuousOn_const
  obtain ⟨V,hVR⟩ := exists_compactC0Curve hK hV (fun t ht x hx => (hS t ht x hx).1)
  obtain ⟨Rρ,hRR⟩ := exists_compactC0Curve hK hρ (fun t ht x hx => by
    change w.ρ t x-1 = 0
    rw [(hS t ht x hx).2,sub_self])
  exact EndpointState.of_left_bounds hT V Rρ (fun t _ x => ⟨hVR t x,hRR t x⟩) hBound

set_option maxHeartbeats 6800000 in
theorem compact_join_of_exterior {u w : Flow} {s T S R : ℝ} {B : ℝ≥0∞}
    (hu : SolvesOn u T) (hw : SolvesOn w S) (hTS : T < S)
    (hEnd : EndpointState u T)
    (hExt : ∀ t ∈ Ico 0 T, ∀ x, ‖w.v t x‖ ≤ 1 ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2)
    (hR : 8*(1+3*T) < R)
    (hTrace : w.trace = compactExteriorData R u.trace)
    (hVortical : curl u.trace.v 0 ≠ 0)
    (hPeak : OriginBlowup u T)
    (hSize : dataSize s (compactReferenceData R u.trace) ≤ B) :
    let U := join u w (R/2)
    U.trace = compactReferenceData R u.trace ∧
      SolvesOn U T ∧ InitialDataConditions U.trace ∧ dataSize s U.trace ≤ B ∧
      U.SobolevRegularity s T ∧ EndpointState U T ∧ OriginBlowup U T := by
  have hT := hu.positiveTime
  have hR₀ : 0 < R := (show 0 < 8*(1+3*T) by positivity).trans hR
  have hI (x : Space) (h₁ : R/4 < ‖x‖) (h₂ : ‖x‖ < R) :
      u.v 0 x = w.v 0 x ∧ u.ρ 0 x = w.ρ 0 x := by
    change u.trace.v x = w.trace.v x ∧ u.trace.ρ x = w.trace.ρ x
    rw [hTrace]
    obtain ⟨hV,hρ⟩ := compactReferenceData_eq_inside hR₀ u.trace h₂.le
    obtain ⟨hV',hρ'⟩ := compactExteriorData_eq_referenceData_on_outer_annulus hR₀ u.trace h₁.le
    exact ⟨hV.symm.trans hV'.symm,hρ.symm.trans hρ'.symm⟩
  have hAnn := annulus_agreement_of_initial hu hw hTS.le (by norm_num : (0:ℝ) ≤ 3) hR
    (speed_bound_of_endpoint hEnd) hI
  have hOutside (x : Space) (hx : 2*R < ‖x‖) : w.v 0 x = 0 ∧ w.ρ 0 x = 1 := by
    change w.trace.v x = 0 ∧ w.trace.ρ x = 1
    rw [hTrace]
    exact compactExteriorData_eq_equilibrium_outside hR₀ u.trace hx.le
  have hwEnd := exterior_endpoint_of_compact_trace hw hT hTS hOutside hExt
  have hSub : Ico 0 T ⊆ Ico 0 S := Ico_subset_Ico_right hTS.le
  have hwT : SolvesOn w T :=
    ⟨hT,hw.smoothV.mono (prod_mono hSub Subset.rfl),hw.smoothRho.mono (prod_mono hSub Subset.rfl),
      fun t ht => hw.positiveRho t (hSub ht),fun t ht => hw.mass t (hSub ht),
      fun t ht => hw.momentum t (hSub ht)⟩
  let U := join u w (R/2)
  have hU : SolvesOn U T := solves_join hu hwT one_pos hAnn
  have hE : EndpointState U T := join_endpointState hu.positiveTime one_pos hAnn hEnd hwEnd
  have hKV : HasCompactSupport w.trace.v :=
    hasCompactSupport_of_zero_outside (fun x hx => (hOutside x hx).1)
  have hKρ : HasCompactSupport (fun x => w.trace.ρ x-1) :=
    hasCompactSupport_of_zero_outside (fun x hx => by rw [show w.trace.ρ x = 1 from (hOutside x hx).2,sub_self])
  have hD := join_initialConditions (half_pos hR₀) hU hE hKV hKρ hVortical
  have hS := join_support_on_common_ball (u := u) (r := R/2) hwT hOutside
  have hSob : U.SobolevRegularity s T := Sobolev.flow_sobolev_of_common_compact hU
    (isCompact_closedBall (0:Space) (max (R/2) (2*R+T))) (fun t ht x hx => hS t ht x
      (lt_of_not_ge fun h => hx (by simpa only [mem_closedBall,dist_zero_right] using h)))
  have hUV : U.trace = compactReferenceData R u.trace := join_trace_eq_compactReferenceData hR₀ hTrace
  have hBlow : OriginBlowup U T := join_originBlowup (half_pos hR₀) hPeak
  exact ⟨hUV,hU,hD,hUV.symm ▸ hSize,hSob,hE,hBlow⟩

/-- The existential form of compact transfer for the same actual join. -/
theorem compact_construction_of_exterior {u w : Flow} {s T S R : ℝ} {B : ℝ≥0∞}
    (hu : SolvesOn u T) (hw : SolvesOn w S) (hTS : T < S)
    (hEnd : EndpointState u T)
    (hExt : ∀ t ∈ Ico 0 T, ∀ x, ‖w.v t x‖ ≤ 1 ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2)
    (hR : 8*(1+3*T) < R)
    (hTrace : w.trace = compactExteriorData R u.trace)
    (hVortical : curl u.trace.v 0 ≠ 0)
    (hPeak : OriginBlowup u T)
    (hSize : dataSize s (compactReferenceData R u.trace) ≤ B) :
    ∃ U : Flow, U.trace = compactReferenceData R u.trace ∧
      SolvesOn U T ∧ InitialDataConditions U.trace ∧ dataSize s U.trace ≤ B ∧
      U.SobolevRegularity s T ∧ EndpointState U T ∧ OriginBlowup U T := by
  exact ⟨join u w (R/2),compact_join_of_exterior hu hw hTS hEnd hExt hR hTrace hVortical hPeak hSize⟩

end ChaplyginBlowup.Gluing
