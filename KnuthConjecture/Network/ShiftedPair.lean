import KnuthConjecture.Network.NewSum

set_option autoImplicit false

/-! # Comparing a pair before and after the pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


variable {f : Wiring} {g A B : Box} {u w : Nat} {c e d l : Nat} {s : Row}

structure ShiftedPair (n : Net) (q : Nat) (r : Row) (i j e d : Nat) (g : Box) : Prop where
  left : Correction n q r i e
  right : Correction n q r j d
  gate : g ∈ n.G
  conj : g.conj = true
  first : g.reads e
  second : g.reads d
  ne : e ≠ d
  diff : i ≠ j

namespace ShiftedPair
variable (h : ShiftedPair n q r i j e d g)
include h

theorem swap : ShiftedPair n q r j i d e g :=
  ⟨h.right,h.left,h.gate,h.conj,h.second,h.first,h.ne.symm,h.diff.symm⟩

theorem shift {D : Domain} (hr : Runs D t n) {l : Sig}
    (val : Same D l (fun v => xor (n.v v i) (n.v v j))) :
    Same D (n.port d) (fun v => xor (n.v v e) (l v)) := by
  refine (h.right.signal hr).trans (((h.left.signal hr).xor val).trans
    (Same.of_eq (fun v _ => ?_))).symm
  have eq (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by decide +revert
  exact eq _ _ _

end ShiftedPair

namespace TwinPivot
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem pair_bits (pack : Packed n) (hp : PairedAt k A i j) :
    ∃ b s l w : Bool, (k.d i = 2 → b = true) ∧ (k.d j = 2 → s = true) ∧
      (b = true ∨ s = true) ∧ (b = true → s = true →
        ∃ e d g, ShiftedPair n q r i j e d g ∧ f e = some i ∧ f d = some j ∧ g.image f = some A) ∧
      Same σ.Dom (n.port A.dst) (fun v =>
        xor l (xor (t v && b) (signBit σ v (a i))) &&
        xor w (xor (t v && s) (signBit σ v (a j)))) := by
  obtain ⟨ha,ac,hi,hj,ne,ai,aj⟩ := hp
  obtain ⟨g,hg,im⟩ := h.origin ha
  have gc := (Box.of_image im).2.2.2.trans ac
  obtain ⟨e,ge,ef⟩ := Box.reads.preimage im ai
  obtain ⟨d,gd,df⟩ := Box.reads.preimage im aj
  obtain ⟨b,be,bc,bo,ph⟩ := h.input_phase pack hg gc ge hi ef
  obtain ⟨s,se,sc,so,ph'⟩ := h.input_phase pack hg gc gd hj df
  obtain ⟨l,w,hh⟩ := h.and_code hg im ac ge gd ef df ne ph ph'
  refine ⟨b,s,l,w,fun _ => be (by omega),fun _ => se (by omega),?_,?_,hh⟩
  · cases b <;> cases s <;> simp
    exact (ne (((h.ports (h.balanced pack) _ hg gc _ (h.mem hj).1 (so rfl ▸ gd)).2 _
      (h.mem hi).1 (bo rfl ▸ ge)))).elim
  intro eb es
  exact ⟨e,d,g,⟨bc eb,sc es,hg,gc,ge,gd,fun ed => ne (Option.some.inj
    (ef.symm.trans (ed ▸ df))),ne⟩,ef,df,im⟩

theorem twice_pair (pack : Packed n) (hp : PairedAt k A i j) (hi : k.d i = 2) (hj : k.d j = 2) :
    (∃ e d g, ShiftedPair n q r i j e d g ∧ f e = some i ∧ f d = some j ∧ g.image f = some A) ∧
    ∃ l w, Same σ.Dom (n.port A.dst) (fun v =>
      xor l (xor (t v) (signBit σ v (a i))) && xor w (xor (t v) (signBit σ v (a j)))) := by
  obtain ⟨_,_,l,w,bi,bj,_,both,val⟩ := h.pair_bits pack hp
  exact ⟨both (bi hi) (bj hj),l,w,by simpa [bi hi,bj hj] using val⟩

end TwinPivot
end KnuthNet
