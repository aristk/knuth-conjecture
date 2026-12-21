import KnuthConjecture.Network.Stop

set_option autoImplicit false

/-! # Tracing the unique reader of the blocking gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Chain.no_three_cycle (h : Chain X G o) (hg : g ∈ G) (ha : A ∈ G) (hb : B ∈ G)
    (ag : A.reads g.dst) (ba : B.reads A.dst) (gb : g.reads B.dst) : False := by
  induction G generalizing X with
  | nil => contradiction
  | cons T G ih =>
    have off {K} (hk : K ∈ T::G) (ht : T.reads K.dst) : False :=
      h.sep (ht.mem h.1 h.2.1) (mem_ids.mpr ⟨_,hk,rfl⟩)
    by_cases tg : g = T
    · exact off hb (tg ▸ gb)
    by_cases ta : A = T
    · exact off hg (ta ▸ ag)
    by_cases tb : B = T
    · exact off ha (tb ▸ ba)
    exact ih h.2.2.2 ((List.mem_cons.mp hg).resolve_left tg)
      ((List.mem_cons.mp ha).resolve_left ta) ((List.mem_cons.mp hb).resolve_left tb)

theorem Chain.gates_nd (h : Chain X G o) : G.Nodup := by
  induction G generalizing X with
  | nil => exact .nil
  | cons g G ih =>
    exact List.nodup_cons.mpr ⟨fun e => (List.nodup_cons.mp h.nd).1
      (mem_ids.mpr ⟨_,e,rfl⟩),ih h.2.2.2⟩

theorem Sole.bound (h : Sole G o i g) (hc : Chain X G o)
    (hg : g ∈ G) (hd : g.a ≠ g.b) : (refs G o).count i ≤ 1 := by
  have hn : G.Nodup := hc.gates_nd
  have off : i ∉ refs (G.erase g) o := by
    intro hi
    rcases of_ref hi with e | ⟨A,ha,hr⟩
    · exact h.out e
    exact (hn.mem_erase_iff.mp ha).1 (h.only _ (List.mem_of_mem_erase ha) hr)
  rw [(refs_perm (List.perm_cons_erase hg) o).count_eq,refs,List.count_cons,
    List.count_cons,List.count_eq_zero.mpr off]
  by_cases a : g.a = i
  · subst i;simp [hd.symm]
  simp [a];split <;> decide

namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem after (ha : A ∈ H) (ag : A.reads g.dst) (hb : B ∈ n.G) (ba : B.reads A.dst) : B ∈ H := by
  apply Classical.byContradiction
  intro hn
  rcases h.earlier _ hb hn with rfl | gb
  · exact h.fit.run.chain.no_cycle hb (h.subG ha) ag ba
  exact h.fit.run.chain.no_three_cycle h.gate (h.subG ha) hb ag ba gb

theorem first (hg : FirstAnd n g) (ha : A ∈ n.G) (ne : A ≠ g) : A ∈ H := by
  apply Classical.byContradiction
  intro hn
  have he := (h.earlier _ ha hn).resolve_left ne
  exact h.fit.run.chain.sep (hg.mem he) (mem_ids.mpr ⟨_,ha,rfl⟩)

theorem step (ha : A ∈ H) (ne : f A.dst ≠ some A.dst) :
    (A.reads q ∨ A.reads g.dst) ∧ ∃ c, A.reads c ∧ f c = f A.dst := by
  have st := h.action _ ha
  have kept := h.kept _ ha
  have marked {i} (hi : A.reads i) (ei : f i = none) : A.reads q ∨ A.reads g.dst :=
    (h.marks _ (hi.refs ha _) ei).imp (fun (e : i = q) => e ▸ hi) (fun (e : i = g.dst) => e ▸ hi)
  cases ea : f A.a <;> cases eb : f A.b <;> simp only [Box.step,ea,eb] at st
  · exact (kept st).elim
  · exact ⟨marked (.inl rfl) ea,A.b,.inr rfl,eb.trans (st.resolve_right kept).symm⟩
  · exact ⟨marked (.inr rfl) eb,A.a,.inl rfl,ea.trans (st.resolve_right kept).symm⟩
  exact (ne st).elim

theorem path (hi : i ∈ m.X) (he : e ∈ refs H n.o) (ei : f e = some i) :
    e ∈ n.U ∨ ∃ C ∈ H, C.dst = e ∧ (C.reads q ∨ C.reads g.dst) := by
  rcases List.mem_append.mp (h.chain.cover _ he) with hx | hc0
  · exact .inl ((List.mem_cons.mp hx).resolve_left (fun eq => by rw [eq,h.marked] at ei;contradiction))
  obtain ⟨C,hc,rfl⟩ := mem_ids.mp hc0
  have ne : f C.dst ≠ some C.dst := by
    intro eq
    exact h.fit.run.chain.sep (List.mem_append_left _ (h.inputs hi))
      (mem_ids.mpr ⟨_,h.subG hc,Option.some.inj (eq.symm.trans ei)⟩)
  exact .inr ⟨_,hc,rfl,(h.step hc ne).1⟩

end Stop
end KnuthNet
