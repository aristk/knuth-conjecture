import KnuthConjecture.Network.CycleCases

set_option autoImplicit false

/-! # A first AND with a private binary comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {r : Row} {q i j p : Nat} {b : Bool}
    {g : Box} {w e : Nat} {W : List Nat} {D : Domain} {s : Sig} {s₁ : Row} {α : Int} {s₂ : Row}

/-- The empty row records a private primary operand. -/
def ShortMate (n : Net) (e : Nat) (r : Row) : Prop :=
  (r = [] ∧ e ∈ n.X ∧ n.d e = 1) ∨ (PrivateEnd n e r ∧ SmallSaving n e)

structure ClosePair (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (g : Box) (e : Nat) (s : Row) : Prop
    extends RowPair σ n a q i j r p where
  pack : Packed n
  max : MaxInputs σ n
  exit : PrivateEnd n q r
  first : FirstAnd n g
  arg : g.reads q
  other : g.reads e
  apart : q ≠ e
  mate : ShortMate n e s

theorem FirstAnd.live (first : FirstAnd n g) (run : Runs D s n) (live : Live n.G n.o) :
    Live (n.G.erase g) n.o := by
  intro A ha
  have ha' := List.mem_of_mem_erase ha
  have ha₁ : g.a ≠ A.dst := fun he => run.chain.sep first.left
    (mem_ids.mpr ⟨_,ha',he.symm⟩)
  have ha₂ : g.b ≠ A.dst := fun he => run.chain.sep first.right
    (mem_ids.mpr ⟨_,ha',he.symm⟩)
  have he := List.count_pos_iff.mpr (live _ ha')
  rw [(refs_perm (List.perm_cons_erase first.gate) n.o).count_eq,refs,List.count_cons,
    List.count_cons] at he
  simpa [beq_iff_eq,ha₁,ha₂] using he

theorem MainCase.front (h : MainCase σ n a) (first : FirstAnd n g) :
    AfterGate σ n a g (n.G.erase g) [] := by
  refine ⟨h,first.gate,first.conj,List.perm_cons_erase first.gate,
    h.fit.run.chain.cut_gate first.gate,first.live h.fit.run h.basic.live⟩

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem reverse : ClosePair σ n a q j i r p g e s₁ := by
  have row : r.Perm [q,j,i] := h.row.trans ((List.Perm.swap _ _ []).cons q)
  exact ⟨⟨h.toMainCase,h.turn,h.right,h.left,row,h.pivot,h.different.symm⟩,
    h.pack,h.max,h.exit,h.first,h.arg,h.other,h.apart,h.mate⟩

theorem off : e ∉ r := h.private_partner h.exit h.first.gate h.first.conj h.other h.arg h.apart.symm

theorem ie : i ≠ e := fun he => h.off (he ▸ h.ir)

theorem je : j ≠ e := h.reverse.ie

theorem live : Live (n.G.erase g) n.o := (h.front h.first).live

theorem after : g.dst ∈ refs (n.G.erase g) n.o := (h.front h.first).used

theorem value : Same σ.Dom (n.port q) (xor11 (a i) (a j)) :=
  h.exit.xor_reads h.toMainCase h.left h.right h.row

theorem face : AuxFace σ n a q (xor11 (a i) (a j)) p :=
  ⟨h.toMainCase,h.exit.aux,boolLinear_pair114 _ _,h.value,h.pivot,h.odd⟩

theorem once : (refs n.G n.o).count e ≤ 1 := by
  rcases h.mate with ⟨_,hx,hd⟩|⟨pe,_⟩
  · rw [n.degree (List.mem_append_left _ hx)] at hd
    omega
  exact (show PrivateWire n e from .inl ⟨_,pe⟩).once

theorem small : SmallSaving n q := by
  intro I J hs s hm
  by_cases off : q ∈ s
  · rw [h.exit.only (hs.row hm) off]
    have hw := h.exit.weight h.toMainCase
    have := h.sole_count h.exit.row
    have hr : r.length = 3 := h.row.length_eq
    change saving n q r + 1 = r.length + (n.soleInputs r).length at hw
    omega
  exact (h.hidden_pair (hs.pivot h.fit.run hm) off h.left h.right h.ne h.signal).elim

end ClosePair

/-! ## The circuit with the result of the comparison gate exposed -/

structure PairTail (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (g : Box) (e : Nat) (s : Row) (k : Net) : Prop
    extends ClosePair σ n a q i j r p g e s where
  run : Runs σ.Dom (target σ) k
  value' : k.v = n.v
  inputs : k.X = g.dst::n.X.erase e
  rows : k.R ⊆ n.R.erase r
  partition : n.R.flatten.Perm (r ++ s ++ k.R.flatten)
  prog : k.G = n.G.erase g
  output : k.o = n.o
  fee : k.price + 2 + (s.length - 3) = n.price

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem tail : ∃ k, PairTail σ n a q i j r p g e s₁ k := by
  let t := n.openAt g
  let l := {t with Y := n.Y.erase q, R := n.R.erase r}
  have gone := gone_ref h.first.gate h.arg (show PrivateWire n q from .inl ⟨_,h.exit⟩).once
  have run : Runs σ.Dom (target σ) l :=
    (h.fit.run.openAt h.first.gate).drop_row h.exit.aux h.exit.row h.exit.outside
      (fun he => gone (mem_ports.mp he).1)
  have old := Net.open_price h.first.gate
  have pr := List.perm_cons_erase h.exit.row
  have perm := pr.flatten
  rw [List.flatten_cons] at perm
  have price : l.price + 1 = n.price := by
    have a1 : t.price + 2 * n.R.length = t.X.length + n.R.flatten.length + t.G.length :=
      (h.fit.run.openAt h.first.gate).price
    have a2 : l.price + 2 * (n.R.erase r).length =
        t.X.length + (n.R.erase r).flatten.length + t.G.length := run.price
    have a3 := pr.length_eq
    have a4 := perm.length_eq
    rw [List.length_cons] at a3
    rw [List.length_append] at a4
    have len : r.length = 3 := h.row.length_eq
    change t.price = n.price at old
    omega
  have off : e ∉ l.P := fun he => gone_ref h.first.gate h.other h.once (mem_ports.mp he).1
  rcases h.mate with ⟨rfl,hx,he⟩|⟨pe,sm⟩
  · have el : e ∈ l.X := List.mem_cons_of_mem _ hx
    have out : e ∉ n.R.flatten := by
      have := List.count_pos_iff.mpr (h.first.port h.other)
      rw [Net.d,Net.L,List.count_append] at he
      exact List.count_eq_zero.mp (by omega)
    have less : e ∉ l.L := by
      intro he
      obtain ⟨s,hs,es⟩ := List.mem_flatten.mp ((List.mem_append.mp he).resolve_right off)
      exact out (List.mem_flatten.mpr ⟨s,List.mem_of_mem_erase hs,es⟩)
    have ne : g.dst ≠ e := fun eq => h.fit.run.chain.sep (h.first.mem h.other)
      (mem_ids.mpr ⟨_,h.first.gate,eq⟩)
    refine ⟨_,h,run.erase_input el less,rfl,?_,List.Subset.refl _,?_,rfl,rfl,?_⟩
    · change (g.dst::n.X).erase e = _
      simp [ne]
    · simpa only [List.append_nil] using perm
    change _ + 1 = n.price at price
    unfold Net.price at price ⊢
    simp only [List.length_nil,Nat.zero_sub,Nat.add_zero]
    have := List.length_erase_of_mem el
    have := List.length_pos_of_mem el
    change l.gates + (l.X.erase e).length + 2 = n.gates + n.X.length
    omega
  have ne : s₁ ≠ r := fun eq => h.off (eq ▸ pe.mem)
  have hr : s₁ ∈ l.R := (List.mem_erase_of_ne ne).mpr pe.row
  have ey : e ∈ l.Y := (List.mem_erase_of_ne h.apart.symm).mpr pe.aux
  have out : e ∉ (l.R.erase s₁).flatten := by
    intro he
    obtain ⟨s,hs,es⟩ := List.mem_flatten.mp he
    obtain ⟨ne',hs⟩ := run.lin.square.rows.mem_erase_iff.mp hs
    exact ne' (pe.only (List.mem_of_mem_erase hs) es)
  have run' := run.drop_row ey hr out off
  have ps := List.perm_cons_erase hr
  have pts := ps.flatten
  rw [List.flatten_cons] at pts
  refine ⟨_,h,run',rfl,?_,List.erase_subset,?_,rfl,rfl,?_⟩
  · rw [List.erase_of_not_mem (h.fit.run.lin.out pe.aux)];rfl
  · rw [List.append_assoc]; exact perm.trans (pts.append_left r)
  have hh := ps.length_eq
  have hv := pts.length_eq
  rw [List.length_append] at hv
  rw [List.length_cons] at hh
  have := run.price
  have cost := run'.price
  dsimp only at cost
  have := h.basic.normal.wide _ pe.row
  omega

end ClosePair

/-! ## Charging each remaining reader of a blocked comparison -/

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem left_kept : i ∈ n.X.erase e := (List.mem_erase_of_ne h.ie).mpr h.left
theorem right_kept : j ∈ n.X.erase e := (List.mem_erase_of_ne h.je).mpr h.right

theorem fresh (hw : w ∈ n.U) : w ≠ g.dst := fun he =>
  h.fit.run.chain.sep hw (mem_ids.mpr ⟨_,h.first.gate,he.symm⟩)

theorem row_free (hs : s₂ ∈ k.R) : g.dst ∉ s₂ := by
  intro he
  exact h.fresh (h.fit.run.lin.rows _ (List.mem_flatten.mpr
    ⟨_,List.mem_of_mem_erase (h.rows hs),he⟩)) rfl

theorem head_price : k.d g.dst = (refs n.G n.o).count g.dst := by
  have hm : g.dst ∈ k.X := by rw [h.inputs];simp
  have off : g.dst ∉ k.R.flatten := by
    intro he
    obtain ⟨_,hs,hy⟩ := List.mem_flatten.mp he
    exact h.row_free hs hy
  rw [k.degree (List.mem_append_left _ hm),List.count_eq_zero.mpr off,h.prog,h.output,
    (refs_perm (List.perm_cons_erase h.first.gate) n.o).count_eq,refs]
  simp [h.fresh h.first.left,h.fresh h.first.right]

theorem positive : 1 ≤ k.d g.dst := by
  have hm : g.dst ∈ k.X := by rw [h.inputs];simp
  rw [k.degree (List.mem_append_left _ hm),h.prog,h.output]
  have := List.count_pos_iff.mpr h.after
  omega

theorem degree (hw : w ∈ n.X.erase e) : k.d w + r.count w + s₁.count w = n.d w := by
  obtain ⟨we,hx⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hw
  have wq := h.fit.run.lin.sep hx h.exit.aux
  have hX : w ∈ k.X := by rw [h.inputs];exact List.mem_cons_of_mem _ hw
  have paid : (refs n.G n.o).count w = (refs (n.G.erase g) n.o).count w := by
    rw [(refs_perm (List.perm_cons_erase h.first.gate) n.o).count_eq,refs]
    rcases Box.inputs h.arg h.other h.apart with ⟨hq,he⟩|⟨he,hq⟩ <;>
      simp [hq,he,wq.symm,we.symm]
  rw [k.degree (List.mem_append_left _ hX),h.prog,h.output,n.degree (List.mem_append_left _ hx),
    h.partition.count_eq,List.count_append,List.count_append,paid]
  omega

theorem trace (hs : Sub σ τ) (hp : 10 < phi11 τ) (block : Fixed τ.Dom (n.port g.dst))
    (sub : W ⊆ n.X.erase e) (nd : W.Nodup) (fix : ∀ i ∈ W, Fixed τ.Dom (n.port i))
    (wide : ∀ s ∈ k.R, 2 ≤ (omitNames W s).length) :
    ∃ m f, InputTrace τ.Dom (target τ) k m (g.dst::W) f ∧ Fit τ m ∧
      m.v = n.v ∧ m.X = omitNames W (n.X.erase e) ∧
      m.price + 3 + (s₁.length - 3) + k.d g.dst + W.length + (W.map k.d).sum +
        bonus f k.G k.o ≤ n.price := by
  have run := (h.run.restrict hs.dom).target (sub_target h.fit.inst hs)
  have live : Live k.G k.o := by rw [h.prog,h.output];exact h.live
  have mem : g.dst::W ⊆ k.X := by rw [h.inputs];exact List.cons_subset_cons _ sub
  have fresh (i) (hi : i ∈ n.X.erase e) := h.fresh (List.mem_append_left _
    (List.mem_of_mem_erase hi))
  have no : g.dst ∉ W := fun he => fresh _ (sub he) rfl
  have eq {S : List Nat} (hn : g.dst ∉ S) : omitNames (g.dst::W) S = omitNames W S := by
    apply List.filter_congr
    intro i hi
    have ne : g.dst ≠ i := fun e => hn (e.symm ▸ hi)
    simp [ne.symm]
  obtain ⟨m,f,tr⟩ := run.trace_inputs live (varies_large hs.inst hp) mem
    (List.nodup_cons.mpr ⟨no,nd⟩) (by
      intro i hi
      rw [Net.port,h.value']
      rcases List.mem_cons.mp hi with rfl|hi
      · exact block
      exact fix _ hi) (by intro s he;rw [eq (h.row_free he)];exact wide _ he)
  have hx : m.X = omitNames W (n.X.erase e) := by
    rw [tr.inputs,h.inputs,← eq (fun he => fresh _ he rfl)]
    simp [omitNames]
  have hv := tr.val.trans h.value'
  refine ⟨_,_,tr,⟨hs.inst,tr.run,?_⟩,hv,hx,?_⟩
  · rw [hv,hx]
    exact (h.fit.sub hs).atoms.subset (fun _ e => List.mem_of_mem_erase (mem_omit.mp e).1)
  have := h.fee
  have he := tr.price
  rw [List.length_cons,List.map_cons,List.sum_cons] at he
  omega

end PairTail

/-! ## Both phases of a private binary comparison -/

open RowPair

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem single (hs : Sub σ τ) (hp : 10 < phi11 τ) (block : Fixed τ.Dom (n.port g.dst)) :
    ∃ m f, InputTrace τ.Dom (target τ) k m [g.dst] f ∧ Fit τ m ∧
      m.v = n.v ∧ m.X = n.X.erase e ∧
      m.price + 3 + (s₁.length - 3) + k.d g.dst + bonus f k.G k.o ≤ n.price := by
  have h0 (S) : omitNames [] S = S := List.filter_eq_self.mpr (by simp)
  obtain ⟨m,f,tr,fit,hv,hx,hp⟩ := h.trace hs hp block (List.nil_subset _) (by simp) (by simp)
    (by intro s he;rw [h0];have := h.run.wide _ he;omega)
  exact ⟨m,f,tr,fit,hv,by simpa only [h0] using hx,by simpa using hp⟩

theorem block_price (hp : 10 < phi11 (side σ a i j p b))
    (block : Fixed (side σ a i j p b).Dom (n.port g.dst)) :
    ∃ m, Fit (side σ a i j p b) m ∧ m.X = (n.X.erase e).erase j ∧ m.v = n.v ∧
      m.price + 4 + (s₁.length - 3) + k.d g.dst ≤ n.price := by
  obtain ⟨t,f,_,fit,hv,hx,he⟩ := h.single (h.sub b) hp block
  obtain ⟨m,run,mx,mv,fee,_⟩ := fit.run.identify
    (hx.symm ▸ h.left_kept) (hx.symm ▸ h.right_kept) h.ne
    (by rw [Net.port,Net.port,hv];exact (h.clash b).symm) (varies_large fit.inst hp)
  rw [hx] at mx
  rw [hv] at mv
  refine ⟨_,⟨fit.inst,run,?_⟩,mx,mv,by omega⟩
  rw [mx,mv]
  exact (h.fit.sub (h.sub b)).atoms.subset
    (fun _ e => List.mem_of_mem_erase (List.mem_of_mem_erase e))

end PairTail

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem lower_cost (b) : 4 ≤ cost11 σ (xor11 (a i) (a j)) p b := by
  have := h.big
  have := h.exit.degree
  have hc := cost_even11 σ (xor11 (a i) (a j)) p b
  by_cases hp : 14 < phi11 (side σ a i j p b)
  · have := h.low b hp
    omega
  change _ ≤ phi11 σ - phi11 (side σ a i j p b)
  omega

theorem upper_cost (b) : cost11 σ (xor11 (a i) (a j)) p b ≤ 8 := by
  have := h.lower_cost (!b)
  have := cost_avg11 h.fit.inst (xor11 (a i) (a j)) h.pivot b
  omega

theorem high (b) : 14 ≤ phi11 (side σ a i j p b) := by
  have := h.big
  have he : phi11 σ - phi11 (side σ a i j p b) ≤ 8 := h.upper_cost b
  omega

theorem blocking_cost (block : Fixed (side σ a i j p b).Dom (n.port g.dst)) :
    6 ≤ cost11 σ (xor11 (a i) (a j)) p b := by
  have := h.big
  have := h.price
  have := h.rank b
  have hc := cost_even11 σ (xor11 (a i) (a j)) p b
  change (phi11 σ - phi11 (side σ a i j p b)) % 2 = 0 at hc
  change _ ≤ phi11 σ - phi11 (side σ a i j p b)
  by_cases hp : 14 < phi11 (side σ a i j p b)
  · obtain ⟨k,ht⟩ := h.tail
    obtain ⟨m,fit,_,_,fee⟩ := ht.block_price (by omega) block
    have := ht.positive
    have := h.lowerIH.large fit hp (by omega)
    omega
  omega

theorem free_cost (b) :
    ∃ m, Fit (side σ a i j p b) m ∧ (m.price : Int) + 3 ≤ phi11 (side σ a i j p b) := by
  have := h.high b
  have := h.price
  have := h.big
  by_cases block : Fixed (side σ a i j p b).Dom (n.port g.dst)
  · obtain ⟨k,ht⟩ := h.tail
    obtain ⟨m,fit,_,_,fee⟩ := ht.block_price (by omega) block
    have := ht.positive
    have he : phi11 σ - phi11 (side σ a i j p b) ≤ 8 := h.upper_cost b
    exact ⟨_,fit,by omega⟩
  obtain ⟨d,hd⟩ := h.face.blocking h.first.gate h.first.conj h.arg
  have ne : d ≠ b := fun he => block (he ▸ hd)
  rw [Bool.eq_not_of_ne ne] at hd
  have hc := h.blocking_cost hd
  have le := cost_avg11 h.fit.inst (xor11 (a i) (a j)) h.pivot b
  have : phi11 σ - phi11 (side σ a i j p b) ≤ 6 := by
    change cost11 σ (xor11 (a i) (a j)) p b ≤ 6
    omega
  obtain ⟨_,_,_,_,_,fit,_,_,_,fee,_⟩ := h.project b (by omega)
  have := h.exit.degree
  exact ⟨_,fit,by omega⟩

theorem flip : FlipPair σ (a i) (a j) := by
  obtain ⟨b,hm,hn,_⟩ := cancelling_phase h.inst h.pivot h.pair.left h.pair.right
    (h.pair.ne h.pivot h.odd) (h.pair.survives h.inst h.pivot h.odd) (h.pair.equal h.pivot h.odd)
  obtain ⟨m,fit,fee⟩ := h.free_cost b
  have := h.rank b
  have := h.high b
  exact h.pair.free h.inst (boolLinear_pair114 _ _) h.pivot h.odd (b := b) rfl
    (h.lowerIH.free_zero (τ := side σ a i j p b) fit (by omega) (by omega) fee hm hn)

#print axioms flip

end ClosePair

end KnuthNet
