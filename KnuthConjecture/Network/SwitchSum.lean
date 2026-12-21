import KnuthConjecture.Network.PairSwitch

set_option autoImplicit false

/-! # An exclusive shifted pair cannot share its difference -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


namespace PairSwitch
variable {g A B : Box} {u w : Nat} {c e d l : Nat} {s : Row}
variable (h : PairSwitch σ n a q r i j e d g R)
include h

local notation "N" => h.net

theorem retained (l) (hl : l ∈ n.X) (abs : l ∉ n.R.flatten) : l ∉ (N).R.flatten := by
  have ne {i e} (hc : Correction n q r i e) : l ≠ i := by
    obtain ⟨_,hs,eq⟩ := hc.row
    exact fun h => abs (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,eq.mem_iff.mpr (by simp [h])⟩)
  change l ∉ ([d,i,j]::R).flatten
  rw [List.flatten_cons,List.mem_append]
  exact not_or.mpr ⟨by simp [ne h.pair.left,ne h.pair.right,h.fit.run.lin.sep hl h.right_aux],
    fun e => abs (h.clear.retained e)⟩

theorem sum : NewSum σ n a (N) d i j := by
  have rd : Reads σ (N) a := by
    intro l hl
    rw [h.input hl]
    exact h.reads _ hl
  refine ⟨h.toMainCase,h.run,rd,?_,?_,h.right_aux,h.pair.left.input,h.pair.right.input,h.pair.diff,?_⟩
  · intro C hc ac x hx cx
    obtain ⟨one,rest⟩ := h.ports h.balanced C hc ac x hx cx
    have old := (Net.private_reader (n := n) hx one hc cx).1
    refine ⟨?_,rest⟩
    rw [n.degree (List.mem_append_left _ hx),List.count_eq_zero.mpr old] at one
    rw [(N).degree (List.mem_append_left _ hx),List.count_eq_zero.mpr (h.retained x hx old)]
    exact one
  · have size := h.clear.size
    have old := h.fit.run.price
    have new := h.run.price
    have eq := h.clear.lin.square.size.trans h.fit.run.lin.square.size.symm
    change (N).price + 2 * ([d,i,j]::R).length =
      n.X.length + ([d,i,j]::R).flatten.length + n.G.length at new
    simp only [List.length_cons,List.flatten_cons,List.length_append,List.length_nil] at new eq
    omega
  rw [h.val]
  exact Same.of_eq (fun v _ => by rw [show (N).v v i = n.v v i from
    congrFun (h.input h.pair.left.input) v,show (N).v v j = n.v v j from
    congrFun (h.input h.pair.right.input) v])

theorem change (hs : Swings σ n l) (ne : l ≠ d) : Swings σ (N) l := by
  obtain ⟨x,y,hx,hy,hi,hl⟩ := hs
  have eq (z) (l) (he : l ≠ d) : (N).v z l = n.v z l := congrFun (h.old he) z
  exact ⟨x,y,hx,hy,fun i he => by
    rw [eq _ _ (h.fit.run.lin.sep he h.right_aux),eq _ _ (h.fit.run.lin.sep he h.right_aux)]
    exact hi i he,by rw [eq _ _ ne,eq _ _ ne];exact hl⟩

theorem single : (refs n.G n.o).count d ≤ 1 := by
  have le := h.sum.private_sum (h.change h.swings h.pair.ne)
    ⟨g,h.pair.gate,h.pair.conj,h.pair.first⟩
  rw [(N).degree (List.mem_append_right _ h.right_aux)] at le
  have pos := List.count_pos_iff.mpr (h.run.lin.square.det.mem h.right_aux)
  change (N).R.flatten.count d + (refs n.G n.o).count d ≤ 2 at le
  omega

theorem no_partner {α β v z : Nat} (other : ShiftedPair n q r v z α β A)
    (ha : α ∈ n.Y) (hb : β ∈ n.Y) (hs : Swings σ n α)
    (da : d ≠ α) (db : d ≠ β)
    (eq : Same σ.Dom (fun x => xor (n.v x i) (n.v x j))
      (fun x => xor (n.v x v) (n.v x z))) : False := by
  have he : Same σ.Dom ((N).port d) (fun x => xor (n.v x v) (n.v x z)) := by
    rw [h.val];exact eq
  apply h.sum.avoids (h.change hs da.symm) ⟨g,h.pair.gate,h.pair.conj,h.pair.second⟩
    ha hb other.ne da db other.gate other.conj other.first other.second
  change Same σ.Dom ((N).port β) (fun x => xor ((N).port α x) ((N).port d x))
  rw [h.old db.symm,h.old da.symm]
  exact other.shift h.fit.run he

end PairSwitch
#print axioms PairSwitch.no_partner
end KnuthNet
