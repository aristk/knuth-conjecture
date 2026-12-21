import KnuthConjecture.Network.BranchPlan

set_option autoImplicit false

/-! # Realization of a chosen assignment with a variable port list -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {A X Y P U T Z Q B L W : List Nat} {S : Rows} {v w : Values} {c : Int}

theorem Plan.apply (h : Plan σ τ v (places X I) c)
    (ass : Assigned τ.Dom v (places X I) I)
    (hl : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (ha : Atoms σ v X) (hs : Isolates Y I i) (hm : Minor Y I J U Z) (hi : i ∈ U)
    {e : Nat} (hd : I.length + (privateInputs X (I ++ J) P I.flatten).length ≤
      excess ((I ++ J).flatten ++ P) U 2 + e) :
    ∃ ρ T W S B, Sub τ ρ ∧ Step σ ρ v X Y (I ++ J) P T W S B
      ((places X I).length + ((boundary Z I).length : Int) - I.length - c + e) := by
  obtain ⟨w,hg,_,hw,_,he⟩ := hl.prepare hv hm
  obtain ⟨hsplit,fee,priv,_⟩ := temp_split hl hm
  obtain ⟨_,_,_,step⟩ := h hsplit hw (fun i e => (places.mem.mp e).2)
    (fun i e => funext (he _ (places.mem.mp e).2))
  obtain ⟨ρ,T,W,S,Q,hk,hr,hf⟩ := step.many (two_port J.length) (ha.guess he) hsplit (by simp [rest])
    (fun i e => boundary_mult hl.square.cols hs hm hi e _)
  have he' := ass.holds hg hl hm hr.dom hf
  obtain ⟨_,B,hb,hc⟩ := hl.restore_tail hv hm hg he' hk
  have temp_cost := (hl.temporary hm).2
  refine ⟨_,_,_,_,_,hr,hb,hk.toll.mono ?_⟩
  rw [priv] at hd
  unfold fees places
  omega

theorem PaidFront.apply_plan (h : PaidFront σ n a q l)
    (hl : Lin n.X Y (I ++ J) P) (hv : Holds σ.Dom n.v (I ++ J))
    (no : q ∉ (I ++ J).flatten)
    (hs : Isolates Y I i) (hm : Minor Y I J U Z) (hi : i ∈ U)
    (pl : Plan σ τ n.v (places n.X I) c)
    (ass : Assigned τ.Dom n.v (places n.X I) I)
    {e : Nat} (hd : I.length + (privateInputs n.X (I ++ J) P I.flatten).length ≤
      excess ((I ++ J).flatten ++ P) U 2 + e) :
    ∃ ρ T W S B, Sub τ ρ ∧ Step σ ρ n.v n.X Y (I ++ J) P T W S B
      ((places n.X I).length + ((boundary Z I).length : Int) - I.length - c + e) := by
  have hx (u) (hu : u ∈ I.flatten) : u ≠ q := by
    intro eq
    apply no
    rw [List.flatten_append]
    exact List.mem_append_left _ (eq ▸ hu)
  have eq : places (n.X.erase q) I = places n.X I := by
    apply List.filter_congr; intro u hu
    simp [List.mem_erase_of_ne (hx u hu)]
  have ha : Atoms σ n.v (n.X.erase q) := fun j e =>
    atom_iff.mpr (.inr ⟨_,h.primary e,(h.reads _ e).2⟩)
  have he := (hl.external h.input no).1
  have count (u) (hu : u ∈ I.flatten) :
      ((I ++ J).flatten ++ without q P).count u = ((I ++ J).flatten ++ P).count u := by
    rw [List.count_append,List.count_append,without,count_filter_keep (by simpa using hx u hu)]
  have ep : privateInputs (n.X.erase q) (I ++ J) (without q P) I.flatten =
      privateInputs n.X (I ++ J) P I.flatten := by
    apply List.filter_congr
    intro u hu
    rw [count u hu,Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,List.contains_iff_mem,List.mem_erase_of_ne (hx u hu)]
  have deg : excess ((I ++ J).flatten ++ P) U 2 ≤ excess ((I ++ J).flatten ++ without q P) U 2 :=
    excess_mono (fun u hu => Nat.le_of_eq (count _ (hm.2.2.1 u hu)).symm)
  rw [← eq] at pl ass
  obtain ⟨_,_,_,_,_,sub,ht⟩ := pl.apply ass he hv ha hs hm hi (e := e) (by rw [ep];omega)
  obtain ⟨B,hb,_⟩ := ht.external hl h.input no
  rw [eq] at hb
  exact ⟨_,_,_,_,_,sub,hb⟩

namespace BranchFace

variable (h : BranchFace σ n a q l g i t p b I J)
include h

/-- The extra source occurs outside I and J and is put back at the end. -/
theorem apply_plan (hm : Minor n.Y I J U Z) (hi : i ∈ U)
    (pl : Plan σ τ n.v (places n.X I) c)
    (ass : Assigned τ.Dom n.v (places n.X I) I)
    (hp : P.Sublist n.P) (keep : ∀ u ∈ I.flatten, P.count u = n.P.count u) :
    ∃ ρ T W S B, Sub τ ρ ∧ Step σ ρ n.v n.X n.Y n.R P T W S B
      ((places n.X I).length + ((boundary Z I).length : Int) - I.length - c) := by
  have hs := h.rows
  have hr := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm hs.perm
  have no : q ∉ (I ++ J).flatten := fun e => h.external (hs.perm.flatten.mem_iff.mpr e)
  have hl := (hr.lin.fewer_ports hp).1
  have count (u) (hu : u ∈ I.flatten) :
      ((I ++ J).flatten ++ P).count u = n.L.count u := by
    rw [Net.L,List.count_append,List.count_append,hs.perm.flatten.count_eq,keep _ hu]
  have ep : privateInputs n.X (I ++ J) P I.flatten = privateInputs n.X n.R n.P I.flatten := by
    apply List.filter_congr
    intro u hu
    simp only [count u hu,Net.L]
  have deg (u) (hu : u ∈ U) : 3 ≤ ((I ++ J).flatten ++ P).count u := by
    rw [count _ (hm.2.2.1 u hu)]
    exact hs.degree h.basic h.branch (hm.1.mem_iff.mpr (List.mem_append_left _ hu)) (hm.2.2.1 u hu)
  obtain ⟨_,_,_,_,_,sub,ht⟩ := h.toPaidFront.apply_plan hl hr.holds no hs.iso hm hi pl ass
    (e := 0) (by
      rw [ep,h.total.2]
      have := excess_count _ _ 3 deg
      have := excess_count _ _ 2 (fun t e => Nat.le_trans (by decide : 2 ≤ 3) (deg t e))
      have := hm.2.1
      omega)
  simp at ht
  exact ⟨_,_,_,_,_,sub,ht.perm hs.perm.symm⟩

#print axioms apply_plan

end BranchFace
end KnuthNet
