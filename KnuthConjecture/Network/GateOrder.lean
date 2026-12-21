import KnuthConjecture.Network.TwoReaders

set_option autoImplicit false

/-! # Replacing a gate using an earlier signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {U : List Nat} {G : Program} {o : Nat}

def Before (G : Program) (g T : Box) : Prop :=
  ∃ L R, G = L ++ g :: R ∧ T ∈ R

theorem before_or (hg : g ∈ G) (ht : T ∈ G) (ne : g ≠ T) :
    Before G g T ∨ Before G T g := by
  induction G with
  | nil => contradiction
  | cons a G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact .inl ⟨[],G,rfl,(List.mem_cons.mp ht).resolve_left ne.symm⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inr ⟨[],G,rfl,by assumption⟩
    rcases ih hg ht with ⟨L,R,e,mem⟩ | ⟨L,R,e,mem⟩
    · exact .inl ⟨a :: L,R,by rw [e];rfl,mem⟩
    exact .inr ⟨a :: L,R,by rw [e];rfl,mem⟩

theorem Chain.forwards (h : Chain U G o) (hb : Before G g T) : ¬g.reads T.dst := by
  obtain ⟨L,R,rfl,ht⟩ := hb
  induction L generalizing U with
  | nil =>
    intro he
    exact h.2.2.2.sep (List.mem_cons_of_mem _ (he.mem h.1 h.2.1)) (mem_ids.mpr ⟨_,ht,rfl⟩)
  | cons b L ih => exact ih h.2.2.2

theorem Chain.retarget_before (h : Chain U G o) (hb : Before G g T) (hr : B.dst = T.dst)
    (ha : B.a ∈ U ∨ B.a = g.dst ∨ T.reads B.a)
    (he : B.b ∈ U ∨ B.b = g.dst ∨ T.reads B.b) :
    ∃ H J, G.Perm (T :: J) ∧ H.Perm (B :: J) ∧ Chain U H o := by
  obtain ⟨L,R,rfl,ht⟩ := hb
  induction L generalizing U with
  | nil =>
    obtain ⟨H,J,ep,eq,hc⟩ := h.2.2.2.retarget ht hr
      (by rw [List.mem_cons];grind) (by rw [List.mem_cons];grind)
    exact ⟨g::H,g::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans (.swap _ _ _),
      h.1,h.2.1,h.2.2.1,hc⟩
  | cons t L ih =>
    obtain ⟨H,J,ep,eq,hc⟩ := ih (ha.imp_left (List.mem_cons_of_mem _))
      (he.imp_left (List.mem_cons_of_mem _)) h.2.2.2
    exact ⟨t::H,t::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans (.swap _ _ _),
      h.1,h.2.1,h.2.2.1,hc⟩

theorem Sound.replace_gate {H J' : Program} {v : Values} {D : Domain}
    (hs : Sound D v G) (hp : G.Perm (T :: J')) (he : H.Perm (B :: J')) (hb : B.ok D v) :
    Sound D v H := by
  intro t ht
  rcases List.mem_cons.mp (he.mem_iff.mp ht) with rfl | ht
  · exact hb
  exact hs t (hp.mem_iff.mpr (List.mem_cons_of_mem _ ht))

theorem OddPair.swap (h : OddPair n q g T w) : OddPair n q T g w :=
  ⟨h.toTwoReaders.swap,⟨h.partial'.input,h.partial'.answer,h.partial'.rows,
    fun _ e hn => h.partial'.valid _ e fun r => hn r.symm⟩,
    h.even,h.second,h.first,h.propagate⟩

theorem OddPair.odd (h : OddPair n q g T w) (hc : g.reads c) (ne : c ≠ q) :
    w c = true := by
  have hw := (h.propagate _ h.gate).symm.trans h.first
  rcases Box.inputs hc h.arg ne with ⟨b,e⟩ | ⟨b,e⟩ <;> simpa [b,e,h.even] using hw

end KnuthNet
