import KnuthConjecture.Network.GateExpansion

set_option autoImplicit false

/-! # Two controlled outputs can be combined when their joint flip is invisible -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {G H : Program} {U V : List Nat} {o c : Nat} {v u : Values} {x y : Bits} {T : Box}

variable {A B : Box}

/-- Replace a later AND by an XOR and an AND. The earlier AND has
    become constant, so its removal also bypasses one of its readers. -/
theorem Opt.collapse_pair {P : Sig → Prop} (h : Opt D t P n) (ho : ¬Fixed D t)
    (hg : g ∈ n.G) (ht : T ∈ n.G) (ne : g ≠ T) (hb : Before n.G g T)
    (hn : ¬T.reads g.dst) (hq : q ∈ n.U) (ha : g.reads i ∨ T.reads i) (hc : T.reads j)
    (hi : ∀ l ∈ n.U, wire v l = n.port l) (out : Same D t (wire v n.o))
    (hf : Fixed D (wire v g.dst)) (hs : ∀ a ∈ n.G, a ≠ g → a ≠ T → a.ok D v)
    (hl : Op D b (wire v i) (wire v j) l)
    (he : Op D true (wire v q) l (wire v T.dst)) : False := by
  obtain ⟨p,hp⟩ := fresh_bound (n.U ++ ids n.G)
  have fresh : p ∉ n.U ++ ids n.G := fun h => (Nat.lt_irrefl _) (hp _ h)
  let A : Box := ⟨p,i,j,b⟩
  let B : Box := ⟨T.dst,q,p,true⟩
  let w := extend v p l
  have keep (i) (e : i ∈ n.U ++ ids n.G) : wire w i = wire v i := by
    funext x;simp [wire,w,extend,Nat.ne_of_lt (hp _ e)]
  have old (i) (e : i ∈ n.U) : wire w i = n.port i := (keep i (List.mem_append_left _ e)).trans (hi _ e)
  have pl : wire w p = l := by funext x;simp [wire,w,extend]
  have okA : A.ok D w := by
    change Op D b (wire w i) (wire w j) (wire w p)
    have ir := ha.elim (fun h => h.refs hg n.o) (fun h => h.refs ht n.o)
    rw [keep _ (h.run.chain.cover _ ir),keep _ (h.run.chain.cover _ (hc.refs ht _)),pl]
    exact hl
  have okB : B.ok D w := by
    change Op D true (wire w q) (wire w p) (wire w T.dst)
    rw [keep _ (List.mem_append_left _ hq),pl,keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,ht,rfl⟩))]
    exact he
  obtain ⟨H,J,ep,eq,ch⟩ := h.run.chain.expand_before (A := A) (B := B) hb fresh ha hc rfl hq rfl
  have gj := (List.mem_cons.mp (ep.mem_iff.mp hg)).resolve_left ne
  have gh : g ∈ H := eq.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ gj))
  have sub := List.perm_cons_erase gh
  have bad (a) (ha : a ∈ H.erase g) : a ≠ g := by
    intro e
    exact (List.nodup_cons.mp ((sub.map Box.dst).nodup_iff.mp ch.nd)).1
      (List.mem_map.mpr ⟨_,ha,congrArg Box.dst e⟩)
  have sound : Sound D w (H.erase g) := by
    intro a had
    have ne' := bad _ had
    have ha := eq.mem_iff.mp (List.mem_of_mem_erase had)
    rcases List.mem_cons.mp ha with e | ha
    · exact e.symm ▸ okA
    rcases List.mem_cons.mp ha with e | ha
    · exact e.symm ▸ okB
    have orig := ep.mem_iff.mpr (List.mem_cons_of_mem _ ha)
    have ok := hs a orig ne' (h.run.chain.rest ep ha)
    rw [Box.ok,keep _ (h.run.chain.cover _ (box_refs orig _).1),
      keep _ (h.run.chain.cover _ (box_refs orig _).2),
      keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,orig,rfl⟩))]
    exact ok
  have used : g.dst ∈ refs (H.erase g) n.o := by
    have orig := (refs_perm ep n.o).mem_iff.mp (h.live _ hg)
    have jmem : g.dst ∈ refs J n.o :=
      (List.mem_cons.mp ((List.mem_cons.mp orig).resolve_left (not_or.mp hn).1)).resolve_left
        (not_or.mp hn).2
    have em := (refs_perm sub n.o).mem_iff.mp ((refs_perm eq n.o).mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ jmem)))))
    exact (List.mem_cons.mp ((List.mem_cons.mp em).resolve_left
      (not_or.mp (ch.no_self gh)).1)).resolve_left (not_or.mp (ch.no_self gh)).2
  have result : Same D t (wire w n.o) := by rw [keep _ h.run.chain.answer];exact out
  have fixed : Fixed D (wire w g.dst) := by
    rw [keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,hg,rfl⟩))];exact hf
  obtain ⟨K,r,hk,sk,ok,len⟩ := (ch.cut_gate gh).kill_input sound
    (fun e => ho (result.fixed e)) fixed used
  let m := {n with G := K, o := r,v := w}
  have run : Runs D t m := ⟨h.run.lin.program_ports _ _,
    h.run.holds.congr (fun _ e => by rw [old _ (h.run.lin.rows _ e)];exact Same.refl _ _),
    h.run.wide,hk,sk,result.trans ok⟩
  have src : Sources D P m := by
    refine ⟨fun i e => ?_⟩
    change ∃ t, _ ∧ Same D (wire w i) t
    rw [old _ (List.mem_append_left _ e)]
    exact h.src.input _ e
  have := h.low _ run src
  simp only [Net.price,Net.gates,m,ep.length_eq,List.length_cons] at this
  have := sub.length_eq
  have := eq.length_eq
  simp only [List.length_cons] at *
  omega

#print axioms Opt.collapse_pair
end KnuthNet
