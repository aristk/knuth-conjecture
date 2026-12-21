import KnuthConjecture.Network.JoinedPath

set_option autoImplicit false

/-! # The second pair in a four-input obstruction -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e s : Nat} {C E : Box} {l : Net}
namespace GateSlice
variable (h : GateSlice σ τ n m l k a q g p b f)
include h

theorem direct (hm : Mounted τ k a u i j) (ha : A ∈ k.G) (ac : A.conj = true)
    (ai : A.reads i) (aj : A.reads j)
    (ht : t ∈ m.G) (im : t.image f = some A) (ti : t.reads i) (ty : t.reads y) (yf : f y = some j) :
    y = j ∧ ∃ x z, σ.Dom x ∧ σ.Dom z ∧ n.v x g.dst ≠ n.v z g.dst ∧
      ∀ l ∈ σ.Re, l ≠ u → l ≠ a j → x l = z l := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,z,hx,hz,ek,neq,rest⟩ := h.slice.sensitive h.prim.real h.free hm.direct h.long h.sign
  have ne := hm.direct.mobile.distinct.2.2
  have old (l) (hl : l ∈ m.X) (nj : l ≠ j) (ng : l ≠ g.dst) :
      m.v x l = m.v z l := by
    have mem := h.member hl ng
    rw [h.val]
    apply (h.reads _ (h.old mem).1).2.agree hx hz
    exact rest _ (h.read_real (List.mem_map_of_mem (h.old mem).1))
      (fun e => hm.unread (List.mem_map.mpr ⟨_,mem,e⟩)) (fun e => nj
        (h.reads.injective h.opt h.varies (h.old mem).1 (h.old hm.right).1 e))
  have extra (e : y = j) : m.v x g.dst = m.v z g.dst := by
    rw [h.val]
    exact Classical.byContradiction fun ne => no ⟨e,_,_,hx,hz,ne,rest⟩
  have change := fun eh => neq (h.channel hm ha aj ht im ty yf hx hz old extra eh)
  obtain ⟨d,hblock⟩ := Box.blocked_value (h.run.sound _ ht) ((Box.of_image im).2.2.2.trans ac) ti
  have nej : m.v x i ≠ d := by
    intro e
    have oi := (h.old hm.left).2
    have ix := (mem_omit.mp (h.trace.inputs ▸ (h.inputs ▸ hm.left))).1
    exact change (hblock.eq ⟨hx,e⟩ ⟨hz,(old _ ix (fun e => ne (congrArg a e)) oi).symm.trans e⟩)
  apply (h.eq.once hm.left hm.direct hm.unread).2 _ ha ai
  rw [Net.port,h.value,← (Box.of_image im).2.2.1]
  apply hblock.restrict
  rintro v ⟨hv,ev⟩
  refine ⟨h.face.sub.dom _ hv,?_⟩
  have e : x (a i) ≠ v (a i) := by
    intro eh
    have hh := (signBit_eq σ (a i)).mpr eh
    have ev' : signBit σ v (a i) = triple τ u (a i) (a j) := by
      simpa only [signBit,xorDir,h.sign _ hm.direct.rel.pair.left] using ev
    rw [ek,ev'] at hh
    simp at hh
  have e' : m.v x i ≠ m.v v i := by
    rw [h.val]
    exact fun e' => e ((h.reads _ (h.old hm.left).1).2.symm.agree hx (h.face.sub.dom _ hv) e')
  exact (Bool.eq_not_of_ne e'.symm).trans (Bool.eq_not_of_ne nej.symm).symm

theorem pair (hm : Mounted τ k a u i j) :
    ∃ t ∈ n.G, t.conj = true ∧ t.reads i ∧ t.reads j ∧
      ∃ x z, σ.Dom x ∧ σ.Dom z ∧ n.v x g.dst ≠ n.v z g.dst ∧
        ∀ l ∈ σ.Re, l ≠ u → l ≠ a j → x l = z l := by
  obtain ⟨A,ha,ac,ai,aj⟩ := hm.shared
  obtain ⟨t,ht,im⟩ := List.mem_filterMap.mp (h.trace.prog ▸ (h.gates ▸ ha) : A ∈ rewrite f m.G)
  obtain ⟨x,tx,xi⟩ := Box.reads.preimage im ai
  obtain ⟨y,ty,yj⟩ := Box.reads.preimage im aj
  have both : x = i ∧ y = j ∧ ∃ x z, σ.Dom x ∧ σ.Dom z ∧ n.v x g.dst ≠ n.v z g.dst ∧
      ∀ l ∈ σ.Re, l ≠ u → l ≠ a j → x l = z l := by
    by_cases ex : x = i
    · exact ⟨ex,h.direct hm ha ac ai aj ht im (ex ▸ tx) ty yj⟩
    have ey : y = j := by
      apply Classical.byContradiction
      intro ny
      exact hm.direct.mobile.distinct.2.2 (congrArg a (h.unique
        (h.run.chain.cover _ (tx.refs ht _)) xi ex (h.run.chain.cover _ (ty.refs ht _)) yj ny))
    exact (ex (h.direct hm.swap ha ac aj ai ht im (ey ▸ ty) tx xi).1).elim
  exact ⟨_,h.orig ht,(Box.of_image im).2.2.2.trans ac,both.1 ▸ tx,both.2.1 ▸ ty,both.2.2⟩

end GateSlice


namespace JoinedFace
variable (h : JoinedFace σ τ n m l k a q r g p b f)
include h

theorem pair (hm : Mounted τ k a u i j) :
    u = a r ∧ ∃ t ∈ n.G, t.conj = true ∧ t.reads i ∧ t.reads j := by
  obtain ⟨t,ht,tc,ti,tj,x,z,hx,hz,ne,rest⟩ := h.gateSlice.pair hm
  refine ⟨?_,_,ht,tc,ti,tj⟩
  apply Classical.byContradiction
  intro no
  apply ne
  have equal (l) (hl : l ∈ n.X) (t : a l ≠ u) (jn : l ≠ j) : n.v x l = n.v z l :=
    (h.reads _ hl).2.agree hx hz
      (rest _ (h.read_real (List.mem_map_of_mem hl)) t
        (fun e => jn (h.reads.injective h.opt h.varies hl (h.old hm.right).1 e)))
  have eq := equal q h.prim.input (h.face.outside (hm.direct.rel.real _ (by simp : u ∈ [u,a i,a j]))).symm
    (h.old hm.right).2.1.symm
  have er := equal r h.other (fun ee => no ee.symm) (h.old hm.right).2.2.1.symm
  obtain ⟨_,hF⟩ := Box.table (h.fit.run.sound _ h.gate)
  apply hF.agree hx hz
  rcases h.joined.pair with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [← a,← b,eq,er]

theorem participants (hm : Mounted τ k a u i j) :
    IndependentFour σ (a r) (a i) (a j) (a q) := by
  obtain rfl := (h.pair hm).1.symm
  obtain ⟨ha,ports,_⟩ := h.mounted h.eq
  apply h.four ha hm.direct
  intro t ht hn
  apply Classical.byContradiction
  intro no
  obtain ⟨v,x,y,hm',mt⟩ := ports t ht no
  have hv := (h.pair hm').1
  subst v
  obtain ⟨mx,my,_⟩ := hm.direct.group h.eq.inst (by simp : a r ∈ [a r,a i,a j]) hm'.direct.rel
  simp at mt
  rcases mt with e | e | e
  · exact hn (by simp [e])
  · exact hn (e ▸ mx)
  exact hn (e ▸ my)

end JoinedFace
end KnuthNet
