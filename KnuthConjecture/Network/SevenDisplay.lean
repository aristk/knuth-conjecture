import KnuthConjecture.Network.SevenTerms

set_option autoImplicit false

/-! # Reading five independent signs in a prescribed order -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

structure Triple where
  phase : Bool
  a : Bool
  b : Bool
  d : Bool

def Triple.val (p : Triple) (a b d : Bool) :=
  xor p.phase (xor (p.a && a) (xor (p.b && b) (p.d && d)))

structure Word where
  u : Bool
  v : Bool
  tail : Triple

def Word.side (p : Word) (u : Bool) : Triple :=
  {p.tail with phase := xor p.tail.phase (p.u && u)}

def Word.val (p : Word) (u v a b d : Bool) :=
  xor (p.v && v) ((p.side u).val a b d)

def Extra.word (p : Extra) (x y a b d : Nat) : Word :=
  ⟨p.has x,p.has y,p.phase,p.has a,p.has b,p.has d⟩

def query (k : Int) (p q : Word) (u v a b d : Bool) :=
  decide ((k + signZ u + signZ v + signZ a + signZ b + signZ d +
    signZ (p.val u v a b d) + signZ (q.val u v a b d)) % 3 = 0)

def test (k : Int) (p q : Word) (w : Quint) :=
  query k p q (Q w) (W w.2) (A w.2) (B w.2) (C w.2)

def Ignores (k : Int) (p q : Word) (e : Bool) :=
  ∀ a b d, query k p q e false a b d = query k p q e true a b d

variable {k : Int} {P R : Extra} {L T S : List Nat} {x y i j a b d : Nat} {e : Bool}

theorem Fits.value (h : Fits P L) (nd : L.Nodup) (pm : L.Perm [x,y,a,b,d]) (w : Bits) :
    P.val w = (P.word x y a b d).val (w x) (w y) (w a) (w b) (w d) := by
  rw [h.expand nd pm]
  have yes (r t : Bool) : (if r then t else false) = (r && t) := by cases r <;> rfl
  simp [parityOver,yes,Word.val,Word.side,Extra.word,Triple.val,Bool.xor_left_comm,Bool.xor_comm]

theorem Problem.display (h : Problem k L P R) (pm : L.Perm [x,y,a,b,d]) :
    Cheap (test k (P.word x y a b d) (R.word x y a b d)) ∧
      (∀ e, Blocks (answer k L P R) x e [a,b,d] →
        Ignores k (P.word x y a b d) (R.word x y a b d) e) := by
  obtain ⟨l,hl⟩ := index_list (pm.nodup_iff.mp h.nd) (V := quint) rfl
  have lab : [l x,l y,l a,l b,l d] = [Q,W ∘ Prod.snd,A ∘ Prod.snd,B ∘ Prod.snd,C ∘ Prod.snd] := hl
  simp only [List.cons.injEq] at lab
  obtain ⟨lx,ly,la,lb,ld,_⟩ := lab
  let row (w : Quint) : Bits := fun i => l i w
  have val (u v t r s) : answer k L P R (row (u,v,t,r,s)) =
      query k (P.word x y a b d) (R.word x y a b d) u v t r s := by
    rw [answer,sum_map_perm_int145 _ pm,h.left.value h.nd pm,h.right.value h.nd pm]
    simp only [row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,lx,ly,la,lb,ld,
      Q,W,A,B,C,X,Y,Z,Function.comp_apply,query]
    rw [Int.add_zero]
    simp only [Int.add_assoc]
  constructor
  · obtain ⟨D,s,v,U,G,o,act,⟨m⟩,le⟩ := h.fast.cheap
    refine ⟨D,s,v,U,G,o,act,⟨m.row ∘ row,fun _ => m.valid _,fun i => m.label i ∘ row,?_,?_,?_⟩,le⟩
    · have eq : pull row (L.map coord) = L.map l := by
        simp [pull,Function.comp_def,row,coord]
      have p := m.perm.map (fun f => f ∘ row)
      change (pull row (L.map coord)).Perm _ at p
      rw [eq,List.map_map] at p
      rw [← hl]
      exact (pm.map l).symm.trans p
    · intro i hi
      obtain ⟨p,hp⟩ := m.read _ hi
      exact ⟨p,fun _ => hp _⟩
    obtain ⟨p,hp⟩ := m.out
    exact ⟨p,fun w => (hp _).trans (congrArg (xor p) (val (Q w) (W w.2) (A w.2) (B w.2) (C w.2)))⟩
  intro e kill t r s
  rw [← val,← val]
  apply kill
  · simp [row,lx,Q]
  · simp [row,lx,Q]
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl <;> simp [row,la,lb,ld] <;> rfl

#print axioms Problem.display

end KnuthNet.Seven
