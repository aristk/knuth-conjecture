import KnuthConjecture.Network.LaterXor

set_option autoImplicit false

/-! # When a changing bit reaches a conjunction it cannot cancel in a private XOR tree -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


def ReachesAnd (D : Domain) (v : Values) (U : List Nat) (G : Program) (q : Nat) : Prop :=
  ∃ x y, D x ∧ D y ∧ (∀ i ∈ U, i ≠ q → v x i = v y i) ∧ sees G v x y

theorem Chain.no_sees (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ i ∈ U, xor (v x i) (v y i) = z i)
    (hg : ∀ A ∈ G, A.valid z) : ¬sees G v x y := by
  rintro ⟨A,ha,hc,i,hr,ne⟩
  have lab := h.labels hs hx hy hi hg i (h.cover _ (hr.refs ha _))
  have hz : z i = false := by
    rcases hr with rfl | rfl
    · exact ((hg A ha).2 hc).1
    exact ((hg A ha).2 hc).2
  exact ne (by simpa [hz] using lab)

theorem ReachesAnd.tail (h : ReachesAnd D v U (g::G) q) (hc : Chain U (g::G) o)
    (hs : Sound D v (g::G)) (no : ¬g.reads q) :
    ReachesAnd D v (g.dst :: U) G q := by
  obtain ⟨x,y,hx,hy,hi,A,ha,hb,e,he,hn⟩ := h
  have eq (i) (hr : g.reads i) := hi i (hr.mem hc.1 hc.2.1) (fun l => no (l ▸ hr))
  obtain ⟨f,hf⟩ := Box.table hs.head
  refine ⟨x,y,hx,hy,?_,A,(List.mem_cons.mp ha).resolve_left ?_,hb,e,he,hn⟩
  · intro i hm ne
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hf.agree hx hy (by rw [eq _ (.inl rfl),eq _ (.inr rfl)])
    exact hi _ hm ne
  exact fun l => hn (eq _ (l ▸ he))

theorem ReachesAnd.distinct (h : ReachesAnd D v U (g::G) q)
    (hc : Chain U (g::G) o) (hs : Sound D v (g::G)) (hq : q ∈ U)
    (hg : g.conj = false) (hr : g.reads q) (two : (refs (g::G) o).count q = 2) :
    g.a ≠ g.b ∧ (refs G o).count q = 1 := by
  rw [refs,List.count_cons,List.count_cons] at two
  have diff : g.a ≠ g.b := by
    intro eq
    have qa : q = g.a := hr.elim id (fun e => e.trans eq.symm)
    have qb := qa.trans eq
    rw [← qa,← qb] at two
    simp at two
    have off := List.count_eq_zero.mp two
    obtain ⟨x,y,hx,hy,hi,hsee⟩ := h
    let z := fun i => if i = q then xor (v x i) (v y i) else false
    apply hc.no_sees hs hx hy (z := z) _ _ hsee
    · intro i hm
      by_cases hiq : i = q
      · simp [z,hiq]
      simp [z,hiq,hi i hm hiq]
    intro A ha
    have nd : A.dst ≠ q := fun e => hc.sep hq (mem_ids.mpr ⟨_,ha,e⟩)
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [Box.valid,z,hg,nd,eq]
    have hn (i) (hr : A.reads i) : i ≠ q := fun e => off (e ▸ hr.refs ha o)
    simp [Box.valid,z,nd,hn _ (.inl rfl),hn _ (.inr rfl)]
  refine ⟨diff,?_⟩
  rcases hr with rfl | rfl <;> simp [diff,diff.symm] at two <;> omega

theorem ReachesAnd.off (h : ReachesAnd D v U (g::G) q)
    (hc : Chain U (g::G) o) (hs : Sound D v (g::G)) (hq : q ∈ U)
    (hg : g.conj = false) (hr : g.reads q) (hi : g.reads i) (ne : q ≠ i)
    (once : (refs G o).count q = 1) (one : (refs G o).count g.dst = 1)
    (ha : A ∈ G) (hx : A.conj = false) (hg' : A.reads g.dst) : ¬A.reads q := by
  intro aq
  obtain ⟨x,y,hx',hy,hv,hsee⟩ := h
  let z := fun u => if u = q ∨ u = g.dst then xor (v x q) (v y q) else false
  have nc (l) (hl : l ∈ U) : l ≠ g.dst := fun e => hc.2.2.1 (e ▸ hl)
  have qc := nc _ hq
  have ic := nc _ (hi.mem hc.1 hc.2.1)
  apply hc.no_sees hs hx' hy (z := z) _ _ hsee
  · intro l hl
    by_cases le : l = q
    · simp [z,le]
    simp [z,le,nc _ hl,hv _ hl le]
  intro B hb
  have bd : B.dst ≠ q := fun e => hc.sep hq (mem_ids.mpr ⟨_,hb,e⟩)
  rcases List.mem_cons.mp hb with rfl | hb
  · rcases Box.inputs hr hi ne with ⟨c,d⟩ | ⟨c,d⟩ <;>
      simp [Box.valid,z,hg,c,d,ne.symm,ic]
  have bc : B.dst ≠ g.dst := fun e => hc.2.2.2.sep List.mem_cons_self (mem_ids.mpr ⟨_,hb,e⟩)
  by_cases eq : B = A
  · subst B
    rcases Box.inputs aq hg' qc with ⟨c,d⟩ | ⟨c,d⟩ <;>
      simp [Box.valid,z,hx,c,d,bd,bc]
  have zero (l) (hl : B.reads l) : z l = false := by
    have nq : l ≠ q := fun e => eq ((sole_of_count ha aq once).only B hb (e ▸ hl))
    have ng : l ≠ g.dst := fun e => eq ((sole_of_count ha hg' one).only B hb (e ▸ hl))
    simp [z,nq,ng]
  unfold Box.valid
  rw [zero _ (.inl rfl),zero _ (.inr rfl)]
  simp [z,bd,bc]

end KnuthNet
