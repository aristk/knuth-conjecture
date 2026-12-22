import KnuthConjecture.Network.SixOpposite
import KnuthConjecture.Network.CubeParity
import KnuthConjecture.Network.ComplementLabels

set_option autoImplicit false

/-! # The odd fourth difference of the equality test

Vary all but one of the primary inputs. Only the starting
point is accepted on this face. Varying the last direction by
complementation pairs each assignment with its opposite. -/

namespace KnuthNet.Agreement

open KnuthMatrix

open KnuthChart KnuthEquality Degree

variable {σ : State145} {n : Net} {a : Nat → Nat} {x y u : Bits} {L : List Nat}
    {s : Sig} {i j : Nat}

def Opposite (σ : State145) (n : Net) (x y : Bits) :=
  Corners σ.Dom (target σ) n.v n.X x y (fun _ => false)

theorem realize (o : Opposite σ n x y) (z : Bits) :
    ∃ u, σ.Dom u ∧ (∀ i ∈ n.X, xor (n.v x i) (n.v u i) = z i) ∧
      (target σ u = target σ x → u = x ∨ u = y) := by
  obtain ⟨v,hv,inp,yes⟩ := o.inputs z rfl
  refine ⟨_,hv,?_,yes⟩
  intro i hi
  rw [inp i hi]
  cases z i
  · exact Bool.xor_self _
  exact o.change i hi

theorem endpoints (o : Opposite σ n x y) (h : Equality σ n a) (hu : σ.Dom u)
    (ans : target σ u = target σ x) : u = x ∨ u = y := by
  obtain ⟨v,hv,inp,yes⟩ := realize o (fun i => xor (n.v x i) (n.v u i))
  have eq := h.separates v hv u hu (fun i hi => Bool.xor_right_inj.mp (inp i hi))
  exact eq ▸ yes (by rw [eq]; exact ans)

def Directions (σ : State145) (n : Net) (a : Nat → Nat) (d : Nat → Bits) : Prop :=
  ∀ i, Shift σ (d i) ∧ ∀ j ∈ n.X, d i (a j) = unitDir i j

theorem units (o : Opposite σ n x y) (h : Equality σ n a) : ∃ d, Directions σ n a d := by
  let d (i : Nat) := xorDir x (realize o (unitDir i)).choose
  refine ⟨d,fun i => ?_⟩
  have e := (realize o (unitDir i)).choose_spec
  have hz : Shift σ (d i) := difference_direction o.left e.1
  refine ⟨hz,fun j m => ?_⟩
  have eq : xorDir x (d i) = (realize o (unitDir i)).choose := by
    funext l
    simp [d,xorDir]
  rw [← h.reads.delta hz o.left _ m,eq]
  exact e.2.1 j m

variable {d : Nat → Bits}

theorem Directions.shifts (v : Directions σ n a d) (L : List Nat) :
    ∀ z ∈ L.map d, Shift σ z := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact (v i).1

theorem Directions.fixed (v : Directions σ n a d) (h : Equality σ n a)
    (hu : σ.Dom u) (mj : j ∈ n.X) (ne : j ≠ i) :
    n.v (xorDir u (d i)) j = n.v u j := by
  apply Eq.symm
  apply bxor_false145
  rw [h.reads.delta (v i).1 hu _ mj,(v i).2 _ mj]
  simp [unitDir,ne]

theorem vanish (v : Directions σ n a d) (h : Equality σ n a) (hu : σ.Dom u)
    (small : ∀ i ∈ L, i ∈ n.X)
    (zero : ∀ w, σ.Dom w → (∀ j ∈ n.X, j ∉ L → n.v w j = n.v u j) → s w = false) :
    test u (L.map d) s = false := by
  induction L generalizing u with
  | nil => exact zero _ hu (fun _ _ _ => rfl)
  | cons i L ih =>
    rw [List.map_cons,split_test hu (v.shifts _)]
    have sub j (m : j ∈ L) := small _ (List.mem_cons_of_mem _ m)
    have hx := dom_translate hu (v i).1
    rw [ih hu sub (fun w hw eq => zero w hw (fun j mj ne => eq j mj
      (fun a => ne (List.mem_cons_of_mem _ a)))),
      ih hx sub (fun w hw eq => zero w hw (fun j mj ne => by
        obtain ⟨off,rest⟩ := (show j ≠ i ∧ j ∉ L by simpa using ne)
        exact (eq j mj rest).trans (v.fixed h hu mj off)))]
    rfl

def accept (σ : State145) (x : Bits) : Sig := fun u => xor (!(target σ x)) (target σ u)

theorem odd (o : Opposite σ n x y) (h : Equality σ n a) (v : Directions σ n a d)
    (nd : L.Nodup) (sub : L ⊆ n.X) (mj : j ∈ n.X) (off : j ∉ L) :
    test x (L.map d) (accept σ x) = true := by
  induction L with
  | nil => simp [test,accept]
  | cons i L ih =>
    obtain ⟨mi,sub⟩ := List.cons_subset.mp sub
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    simp at off
    rw [List.map_cons,split_test o.left (v.shifts _),ih nd sub off.2]
    have hx := dom_translate o.left (v i).1
    have zero := vanish (s := accept σ x) v h hx sub (by
      intro w hw eq
      have diff : target σ w ≠ target σ x := by
        intro ans
        rcases endpoints o h hw ans with rfl|rfl
        · have e := eq i mi ne
          have u := h.reads.delta (v i).1 o.left i mi
          rw [← e,Bool.xor_self,(v i).2 i mi] at u
          simp [unitDir] at u
        have e := (eq j mj off.2).trans (v.fixed h o.left mj off.1)
        have u := o.change j mj
        simp [moves,e] at u
      simp [accept,Bool.eq_not_of_ne diff])
    rw [zero];rfl

theorem labels (o : Opposite σ n x y) (h : Equality σ n a) (hb : Balanced σ)
    (hy : n.Y = []) (size : n.X.length = 5)
    (low : (n.G.filter Box.conj).length ≤ 3) : LA n := by
  obtain ⟨d,v⟩ := units o h
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil n.X (List.ne_nil_of_length_pos (by omega))
  let Z := (n.X.erase i).map d
  have act := (h.ordinary hy).1
  have yes : test x Z (accept σ x) = true :=
    odd o h v (act.nd.erase i) List.erase_subset mi act.nd.not_mem_erase
  have hs : ∀ t ∈ Z, Shift σ t := v.shifts _
  obtain ⟨z,hz,flip⟩ := balanced_flip h.fit.inst hb
  have shifts (t) (ht : t ∈ z :: Z) : Shift σ t :=
    (List.mem_cons.mp ht).elim (fun e => e.symm ▸ hz) (hs t)
  have blind := affine_blind (v := n.v) (U := n.X) o.left shifts (by
    intro u hu i he
    refine ⟨u (a i),fun y hy => ?_⟩
    exact (Bool.xor_comm _ _).trans (h.reads.delta (shifts _ hu) hy i he))
  have pairing (p : Sig) (hp : ∀ y, σ.Dom y → p (xorDir y z) = !p y) :
      focus (test x (z :: Z)) p (accept σ x) = true := by
    apply Eq.trans _ yes
    apply (test_parity o.left hs).congr
    intro u hu
    simp only [delta,hp u hu,accept,← flip_target h.fit.inst hb u flip]
    cases p u <;> simp
  have ans : Same σ.Dom (accept σ x) (wire n.v n.o) :=
    (Same.of_phase (b := !target σ x) (g := target σ) (fun _ _ => rfl)).trans act.result
  have count : (n.G.filter Box.conj).length + 1 < (z :: Z).length := by
    rw [List.length_cons,show Z.length = 4 by
      unfold Z;rw [List.length_map,List.length_erase_of_mem mi,size]]
    omega
  have same := blind.preserve (test_parity o.left shifts) act.chain act.sound ans count
    (t := fun x => xorDir x z) pairing (fun _ hx => dom_translate hx hz)
    (fun i he => ⟨z (a i),fun _ hx => h.reads.delta hz hx i he⟩)
  exact h.labelled hb o.left (dom_translate o.left hz) (fun i m =>
    (h.reads.delta hz o.left i m).trans (flip _ (h.read_real (List.mem_map_of_mem m))))
    (fun g hg hc => same _ hg hc _ o.left)

#print axioms labels

end KnuthNet.Agreement
