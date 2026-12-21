import KnuthConjecture.Network.TriadGate

set_option autoImplicit false

/-! # Freedom of each cancelling pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {z w : Nat} {c : Bool}
variable {W : List Nat}

namespace Triad
variable (h : Triad σ n a q l g i j r s K x y z)
include h

theorem nd : [x,y,z].Nodup := by simp [h.names]

theorem sub : [x,y,z] ⊆ n.X := by
  intro t ht
  simp at ht
  rcases ht with rfl | rfl | rfl
  · exact h.center
  · exact h.left
  exact h.right

theorem labels : [a x,a y,a z].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨fun e => h.names.1 (h.injective h.cx h.ly e),
    fun e => h.names.2.1 (h.injective h.cx h.swap.ly e)⟩,
    fun e => h.names.2.2 (h.injective h.ly h.swap.ly e)⟩

theorem real : a x ∈ σ.Re ∧ a y ∈ σ.Re ∧ a z ∈ σ.Re :=
  ⟨(h.reads _ h.cx).1,(h.reads _ h.ly).1,(h.reads _ h.swap.ly).1⟩

theorem remainder : ∃ W, σ.Re.Perm (a x::a y::a z::W) := by
  have hn := h.labels
  simp at hn
  have hu := h.real.1
  have hi := (List.mem_erase_of_ne (Ne.symm hn.1.1)).mpr h.real.2.1
  have hj := (List.mem_erase_of_ne (Ne.symm hn.2)).mpr
    ((List.mem_erase_of_ne (Ne.symm hn.1.2)).mpr h.real.2.2)
  exact ⟨_,(List.perm_cons_erase hu).trans
    (((List.perm_cons_erase hi).trans ((List.perm_cons_erase hj).cons _)).cons _)⟩

theorem tail (hw : σ.Re.Perm (a x::a y::a z::W)) (hu : w ∈ omitNames [x,y,z] n.X)
    (nq : w ≠ q) : a w ∈ W ∧ Same σ.Dom (n.port w) (coord (a w)) := by
  obtain ⟨wx,ne⟩ := mem_omit.mp hu
  have he := (List.mem_erase_of_ne nq).mpr wx
  have no : a w ∉ [a x,a y,a z] := by
    intro hm
    simp at hm
    exact ne (by simp; exact hm.imp (h.injective he h.cx) (Or.imp (h.injective he h.ly) (h.injective he h.swap.ly)))
  have ha := h.reads _ he
  exact ⟨(List.mem_append.mp (show a w ∈ [a x,a y,a z] ++ W from hw.mem_iff.mp ha.1)).resolve_left no,ha.2⟩

theorem remove (run : Runs D u n) (hu : ¬Fixed D u) (fi : Fixed D (n.port i))
    (fg : Fixed D (n.port g.dst)) :
    ∃ m, Runs D u m ∧ m.X = omitNames [x,y,z] n.X ∧ m.v = n.v ∧ m.price + 7 ≤ n.price := by
  obtain ⟨_,hr,hx,hv,fee⟩ := h.ends.clear run h.basic hu fi fg h.sub h.nd
    (fun t ht e => (h.unused _ ht e).elim) (fun v hv => h.ends.in_rows run h.basic
      (h.opt.no_pair h.varies h.basic.normal) v hv
      (fun t ht e => (h.unused _ ht (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,hv,e⟩))).elim))
  rw [h.short,h.swap.short] at fee
  simp only [List.length_cons,List.length_nil] at fee
  exact ⟨_,hr,hx,hv,by omega⟩

theorem flip : FlipPair σ (a x) (a y) := by
  obtain ⟨t,p,b,I,J,f⟩ := h.private_face
  obtain ⟨hc,_,pair,canc⟩ := f.comparison h.center h.left h.first
  let τ := cut11 σ t p b
  let P := sect145 σ t p b
  let k := rep145 P (a x)
  have sub := f.cut.sub b
  have ht := h.grant.sub sub
  have hp : phi11 σ - phi11 τ = 8 := hc
  have hd : τ.Fp.length + 1 = σ.Fp.length := f.cut.rank b
  have := h.big
  unfold τ at hp hd
  obtain ⟨m,run,hx,hv,fee⟩ := h.remove ht.run (varies_large ht.inst (by omega))
    (f.cut.fixed b) f.cut.blocked
  have gr := ht.keep run (fun _ e => (mem_omit.mp (hx ▸ e)).1)
    (fun _ _ => by rw [Net.port,hv]; rfl)
  obtain ⟨ks,kr⟩ := (mem_cancel_iff h.inst f.cut.pivot).mp canc
  have no (u) (hu : u ∈ m.X) (he : Same τ.Dom (m.port u) (coord k)) :
      Same τ.Dom (m.port u) l := by
    rw [Net.port,hv] at he ⊢
    obtain ⟨ux,ne⟩ := mem_omit.mp (hx ▸ hu)
    by_cases eq : u = q
    · exact eq.symm ▸ h.value.restrict sub.dom
    have hu' := (List.mem_erase_of_ne eq).mpr ux
    have hc := coord_equal ht.inst (he.symm.trans ((h.reads u hu').2.restrict sub.dom))
    have cl : a u ∈ cls145 P k := (mem_cls145 _ _ _).mpr ⟨h.primary hu',hc⟩
    have alt := (pair.members h.inst f.cut.pivot f.cut.odd b).2.2.2.1 _ cl
    exact (ne (by simp; exact alt.imp (h.injective hu' h.cx) (fun e => .inl (h.injective hu' h.ly e)))).elim
  apply pair.free h.inst f.cut.linear f.cut.pivot f.cut.odd (k := k) (b := b) rfl
  apply Classical.byContradiction
  intro hn
  obtain ⟨ρ,gr',dim,_,_,_,_,phi⟩ := gr.refund ks kr no hn
  have := h.limit gr' (by omega) (by omega)
  unfold bill at this
  omega

#print axioms flip
end Triad
end KnuthNet
