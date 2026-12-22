import KnuthConjecture.Network.BlockFace

set_option autoImplicit false

/-! # Removing one ordinary operation before restricting its output -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def Net.openAt (n : Net) (g : Box) : Net :=
  {n with X := g.dst :: n.X, G := n.G.erase g}

theorem Runs.openAt (h : Runs D s n) (hg : g ∈ n.G) : Runs D s (n.openAt g) := by
  have fresh : g.dst ∉ n.U := fun e => h.chain.sep e (mem_ids.mpr ⟨_,hg,rfl⟩)
  exact ⟨⟨List.nodup_cons.mpr ⟨fresh,h.lin.names⟩,fun _ e => List.mem_cons_of_mem _ (h.lin.rows _ e),
    fun _ e => (mem_ports.mp e).2,h.lin.square⟩,h.holds,h.wide,h.chain.cut_gate hg,
    fun _ e => h.sound _ (List.mem_of_mem_erase e),h.result⟩

theorem Net.open_price (hg : g ∈ n.G) : (n.openAt g).price = n.price := by
  have := List.length_pos_of_mem hg
  simp only [Net.openAt,Net.price,Net.gates,List.length_cons,List.length_erase_of_mem hg]
  omega

theorem gone_ref (hg : g ∈ G) (hr : g.reads i) (hd : (refs G o).count i ≤ 1) :
    i ∉ refs (G.erase g) o := by
  rw [(refs_perm (List.perm_cons_erase hg) o).count_eq,refs,List.count_cons,List.count_cons] at hd
  apply List.count_eq_zero.mp
  rcases hr with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at hd <;> omega

theorem Runs.drop_row (h : Runs D s n) (hy : i ∈ n.Y) (hr : r ∈ n.R)
    (hu : i ∉ (n.R.erase r).flatten) (hp : i ∉ n.P) :
    Runs D s {n with Y := n.Y.erase i,R := n.R.erase r} := by
  have hl := (Simplifies.refl h.lin h.holds).perm (List.perm_cons_erase hr)
  have lin := (hl.lin.drop_private hy hu hp).1
  exact ⟨lin.program_ports _ _,h.holds.subset (fun _ e => List.mem_of_mem_erase e),
    fun _ e => h.wide _ (List.mem_of_mem_erase e),
    h.chain.narrow (List.erase_sublist.append_left _) lin.ports,h.sound,h.result⟩

theorem Runs.trim (h : Runs D s n) :
    ∃ H, H ⊆ n.G ∧ Runs D s {n with G := H} ∧ Live H n.o ∧ H.length ≤ n.G.length := by
  obtain ⟨H,L,perm,hc,hl⟩ := h.chain.live_part
  have sub : H ⊆ n.G := fun _ e => perm.mem_iff.mpr (List.mem_append_right _ e)
  exact ⟨H,sub,⟨h.lin.program_ports _ _,h.holds,h.wide,hc,fun _ e => h.sound _ (sub e),h.result⟩,
    hl,by rw [perm.length_eq,List.length_append];omega⟩

def PrivateWire (n : Net) (i : Nat) : Prop :=
  (∃ r, PrivateEnd n i r) ∨ (i ∈ ids n.G ∧ (refs n.G n.o).count i ≤ 1)

theorem PrivateWire.once (h : PrivateWire n i) : (refs n.G n.o).count i ≤ 1 := by
  rcases h with ⟨_,he⟩ | he
  · rw [← count_ports (show i ∈ n.U from List.mem_append_right _ he.aux)]
    exact Nat.le_of_eq he.port
  exact he.2

theorem PrivateWire.take (h : PrivateWire n i) (run : Runs D s n)
    (hg : g ∈ n.G) (hi : g.reads i) :
    ∃ m, Runs D s m ∧ m.X = g.dst::n.X ∧ m.v = n.v ∧ m.R ⊆ n.R ∧
      m.G ⊆ n.G.erase g ∧ m.o = n.o ∧ m.price + 1 ≤ n.price := by
  let k := n.openAt g
  have hk := run.openAt hg
  have hp := Net.open_price hg
  have off : i ∉ refs k.G k.o := gone_ref hg hi h.once
  rcases h with ⟨r,pe⟩ | ⟨mem,_⟩
  · let m := {k with Y := k.Y.erase i,R := k.R.erase r}
    have hm : Runs D s m := hk.drop_row pe.aux pe.row pe.outside
      (fun he => off (mem_ports.mp he).1)
    refine ⟨_,hm,rfl,rfl,fun _ e => List.mem_of_mem_erase e,List.Subset.refl _,rfl,?_⟩
    change k.price = n.price at hp
    have := run.wide _ pe.row
    have p := List.perm_cons_erase pe.row
    have e := p.flatten.length_eq
    have l := p.length_eq
    have eq := hm.price
    have eq' : k.price + 2 * n.R.length = k.X.length + n.R.flatten.length + k.G.length := hk.price
    change m.price + 2 * (n.R.erase r).length =
      k.X.length + (n.R.erase r).flatten.length + k.G.length at eq
    rw [List.flatten_cons,List.length_append] at e
    rw [List.length_cons] at l
    omega
  obtain ⟨t,ht,rfl⟩ := mem_ids.mp mem
  have ne : t ≠ g := by rintro rfl; exact run.chain.no_self ht hi
  obtain ⟨H,sub,eq,hc⟩ := hk.chain.dead (fun live => off (live _
    ((List.mem_erase_of_ne ne).mpr ht)))
  refine ⟨{k with G := H},⟨hk.lin.program_ports _ _,hk.holds,hk.wide,hc,
    fun _ e => hk.sound _ (sub.subset e),hk.result⟩,rfl,rfl,List.Subset.refl _,sub.subset,rfl,?_⟩
  rw [← hp]
  change H.length + 1 = k.G.length at eq
  change _ ≤ k.price
  simp only [Net.price,Net.gates]
  omega

end KnuthNet
