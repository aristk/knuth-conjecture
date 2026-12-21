import KnuthConjecture.Network.CarryReplay

set_option autoImplicit false

/-! # A lifted triangle cannot force a second primary AND reading -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

theorem MainCase.no_second_and (h : MainCase σ n a) (un : ¬Balanced σ)
    (hg : g ∈ n.G) (hq : q ∈ n.Y) (hj : j ∈ n.X)
    (hu : ∀ l ∈ n.U, wire v l = n.port l) (hr : Holds σ.Dom v n.R)
    (out : Same σ.Dom (target σ) (wire v n.o))
    (ok : ∀ C ∈ n.G, C ≠ g → C.ok σ.Dom v)
    (hc : C ∈ n.G) (cc : C.conj = true) (cj : C.reads j) (ne : C ≠ g)
    (op : Op σ.Dom true (wire v q) (wire v j) (wire v g.dst)) : False := by
  let D : Box := ⟨g.dst,q,j,true⟩
  obtain ⟨G,L,hp,he,hc'⟩ := h.fit.run.chain.retarget (r := D) hg rfl
    (.inl (List.mem_append_right _ hq)) (.inl (List.mem_append_left _ hj))
  let k := {n with G := G, v := v}
  have run : Runs σ.Dom (target σ) k := by
    refine ⟨h.fit.run.lin.program_ports _ _,hr,h.fit.run.wide,hc',?_,out⟩
    intro l hl
    rcases List.mem_cons.mp (he.mem_iff.mp hl) with eq | hl
    · subst l;exact op
    have nd := List.nodup_cons.mp (hp.nodup_iff.mp h.fit.run.chain.gates_nd)
    exact ok _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl)) (fun e => nd.1 (e ▸ hl))
  have px : k.price = n.price := by simp [Net.price,Net.gates,k,he.length_eq,hp.length_eq]
  obtain ⟨m,hm,mx,_,mg,_⟩ := h.another un run rfl (fun _ hx => hu _ (List.mem_append_left _ hx)) px
  have pm : m.G.Perm (D::L) := mg ▸ he
  have hd := pm.mem_iff.mpr List.mem_cons_self
  have cl := (List.mem_cons.mp (hp.mem_iff.mp hc)).resolve_left ne
  have cm := pm.mem_iff.mpr (List.mem_cons_of_mem D cl)
  have eq := hm.and_unique (show j ∈ m.X by rw [mx];exact hj) hd rfl (.inr rfl) cm cc cj
  exact ne (h.fit.run.chain.same_box hc hg (show C.dst = D.dst from congrArg Box.dst eq))

namespace CarryCode
variable (h : CarryCode σ τ n a q t p b g H m f u i j A B e c T' P' s δ θ L' R')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b

theorem impossible (unread : Balanced σ → u ∉ n.X.map a) : False := by
  obtain ⟨X,Y,layout,flat⟩ := h.layout
  obtain ⟨d,good⟩ := h.rules layout
  obtain ⟨v,hv,atG,sound,out⟩ := h.rebuild layout good
  have rows : Holds σ.Dom v n.R :=
    h.fit.run.holds.congr (fun _ hl => Same.of_eq (fun _ _ =>
      congrFun (hv _ (h.fit.run.lin.rows _ hl)) _))
  have ok : ∀ C ∈ n.G, C ≠ g → C.ok σ.Dom v :=
    fun C hc ne => sound _ (h.start.rest _ hc ne)
  have hq : Same σ.Dom (wire v q) (fun x => xor (t x) b) := by
    rw [hv _ (List.mem_append_right _ h.aux)]
    exact h.value.const_phase b
  cases d
  · apply h.opt.no_duplicate (nonconstant h.inst (by have := h.big;omega)) h.gate h.arg
      (fun _ he => Same.of_eq (fun _ _ => congrFun (hv _ (List.mem_append_left _ he)) _)) rows out _ ok
    apply Same.trans _ hq.symm
    exact Same.of_phase (b := δ) fun x _ => by simpa [wire,replacement] using atG x
  obtain ⟨hp,hy⟩ := good.1 rfl
  have pair := h.pair hp
  have un : ¬Balanced σ := fun hb => Bool.false_ne_true ((flat hb (unread hb) pair).symm.trans hy)
  obtain ⟨C,hc,cc,_,cj⟩ := pair
  apply h.no_second_and un h.gate h.aux h.right hv rows out ok (h.subG hc) cc cj
    (fun e => h.gone (e ▸ hc))
  obtain ⟨l,hl⟩ := hq.phase
  obtain ⟨r,hr⟩ := h.primary_phase h.right
  refine ⟨l,!r,Same.of_phase (b := δ) fun x hx => ?_⟩
  have eq : wire v j x = xor r (β x) := congrFun (hv _ (List.mem_append_left _ h.right)) x |>.trans (hr x hx)
  change v x g.dst = xor δ (xor l (wire v q x) && xor (!r) (wire v j x))
  rw [atG,hl _ hx,eq]
  simp [replacement]

end CarryCode

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem carry_impossible (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (first : FullStop n g H) (route : Continuation g H f i)
    (unread : Balanced σ → u ∉ n.X.map a) : False := by
  obtain ⟨⟨C,hc,ce,cg,ci⟩,arm⟩ := h.both k first route
  have carry : Carry σ τ n a q t p b g H m f u i j A B e c C :=
    ⟨h,k,first,route,hc,ce,cg,ci,arm⟩
  obtain ⟨_,_,_,_,_,_,code⟩ := carry.code
  exact code.impossible unread

end Inlet

namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem no_triple (first : FullStop n g H) (hm : Mounted τ m a u i j)
    (force : Compelled τ u (a i) (a j)) (unread : Balanced σ → u ∉ n.X.map a) : False := by
  obtain ⟨_,_,_,_,hi,hj⟩ := h.inlets hm
  rcases hi.passes_gate hj first force with route | route
  · exact hi.carry_impossible hj first route unread
  exact hj.carry_impossible hi first route unread

theorem exact (first : ¬Balanced σ → FirstAnd n g) (ha : Aligned τ) (hp : Ports τ m a) :
    Balanced τ := by
  by_cases hb : Balanced σ
  · exact h.balanced_face hb ha hp
  apply ha.balanced h.face.clean
  apply Classical.byContradiction
  intro ht
  obtain ⟨_,_,_,hr⟩ := exists_triple h.face.clean ht
  obtain ⟨_,_,_,hm,_⟩ := hp _ (hr.real _ List.mem_cons_self) hr.not_isolated
  exact h.no_triple (h.full (first hb)) hm (.inl ha) (fun he => (hb he).elim)

end Stop

#print axioms Stop.exact

end KnuthNet
