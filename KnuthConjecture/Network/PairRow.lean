import KnuthConjecture.Network.EarlyXor

set_option autoImplicit false

/-! # Exposing a primary XOR in an equation

A private primary i occurs only in a row [w,q,i]. Removing that
row replaces i by w in the input list. The degree of q drops by one.
-/

namespace KnuthNet

open KnuthMatrix

variable {n m : Net} {D : Domain} {s : Sig} {q i j w : Nat}

def PairRow (n : Net) (q i : Nat) : Prop :=
  ∃ r ∈ n.R, r.length = 3 ∧ q ∈ r ∧ i ∈ r

theorem Contact.row (h : Contact n q i) (hp : Packed n) (hq : q ∈ n.X) (hi : i ∈ n.X)
    (hl : ∀ g ∈ n.G, g.reads q → g.conj = false) (ne : q ≠ i) : PairRow n q i := by
  rcases h with h | ⟨g,hg,hq',hi'⟩
  · exact h
  have hu : q ∈ n.U := List.mem_append_left _ hq
  have hv : i ∈ n.U := List.mem_append_left _ hi
  apply False.elim
  apply Bool.false_ne_true
  refine (hl _ hg hq').symm.trans (hp g hg ?_ ?_)
  all_goals rcases hq' with rfl | rfl <;> rcases hi' with rfl | rfl <;> first | assumption | contradiction

structure ExposedRow (D : Domain) (s : Sig) (n m : Net) (q i w : Nat) : Prop where
  run : Runs D s m
  basic : Basic m
  aux : w ∈ n.Y
  inputs : m.X = w :: n.X.erase i
  values : m.v = n.v
  gates : m.G = n.G
  out : m.o = n.o
  subset : m.U ⊆ n.U
  price : m.price + 1 = n.price
  partner : n.d q = m.d q + 1
  other : ∀ t ∈ n.X, t ≠ q → t ≠ i → m.d t = n.d t
  single : m.d w = 1 → w ∉ m.R.flatten
  keep : ∀ j ∈ n.X, j ≠ q → j ≠ i → PairRow n q j → PairRow m q j
  rows : m.R ⊆ n.R
  signal : Same D (n.port w) (fun x => xor (n.v x q) (n.v x i))
  row : ∃ r ∈ n.R, r.Perm [w,q,i]
  degree : n.d w = m.d w + 1
  auxiliary : m.Y ⊆ n.Y

theorem PairRow.expose (h : PairRow n q i) (hr : Runs D s n) (hb : Basic n)
    (hq : q ∈ n.X) (hi : i ∈ n.X) (ne : q ≠ i) (hd : n.d i = 1) (hm : 2 ≤ n.d q) :
    ∃ m w, ExposedRow D s n m q i w := by
  obtain ⟨r,hmem,len,qr,ir⟩ := h
  let S := n.R.erase r
  have hp : n.R.Perm (r :: S) := List.perm_cons_erase hmem
  obtain ⟨w,hw,wr,run,cnt,perm⟩ := hr.promote hb.normal.distinct hi hd hp ir
  let m := {n with X := w :: n.X.erase i,Y := n.Y.erase w,R := S}
  change Runs D s m at run
  change n.d w = m.d w + 1 at cnt
  have nw := hr.lin.out hw
  have nd : [w,q,i].Nodup := by simp [ne,show w ≠ q from fun e => nw (e.symm ▸ hq),
    show w ≠ i from fun e => nw (e.symm ▸ hi)]
  have he : [w,q,i].Perm r := perm_of_nodup_subset145 _ _ nd
    (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> assumption)
    (by rw [len]; exact Nat.le_refl _)
  have sub : m.R ⊆ n.R := fun _ hu => hp.mem_iff.mpr (List.mem_cons_of_mem _ hu)
  have su : m.U ⊆ n.U := fun _ hu => perm.mem_iff.mpr (List.mem_cons_of_mem _ hu)
  have count (t) (ht : t ∈ m.U) : n.d t = r.count t + m.d t := by
    rw [n.degree (su ht),m.degree ht,hp.flatten.count_eq,List.flatten_cons,List.count_append]
    exact Nat.add_assoc _ _ _
  have partner : n.d q = m.d q + 1 := by
    have hu : q ∈ m.X := List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr hq)
    rw [count q (List.mem_append_left _ hu),count_once (hb.normal.distinct _ hmem) qr,Nat.add_comm]
  have other (t) (ht : t ∈ m.U) (hn : t ≠ w) (hn' : t ≠ q) (hn'' : t ≠ i) :
      m.d t = n.d t := by
    rw [count t ht,List.count_eq_zero.mpr (show t ∉ r by rw [← he.mem_iff]; simp [hn,hn',hn'']),
      Nat.zero_add]
  have old (t) (ht : t ∈ n.X) (hn : t ≠ q) (hn' : t ≠ i) : m.d t = n.d t :=
    other t (List.mem_append_left _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hn').mpr ht)))
      (fun e => nw (e ▸ ht)) hn hn'
  have aux (t) (ht : t ∈ m.Y) : m.d t = n.d t := by
    obtain ⟨hn,ht'⟩ := List.Nodup.mem_erase_iff (List.nodup_append.mp hr.lin.names).2.1 |>.mp ht
    exact other t (List.mem_append_right _ ht) hn (hr.lin.sep hq ht').symm (hr.lin.sep hi ht').symm
  have spill (t) (ht : t ∈ m.Y) : t ∈ n.Y := List.mem_of_mem_erase ht
  have wide (t) (ht : t ∈ m.Y) (hc : 2 ≤ m.R.flatten.count t) : 3 ≤ m.d t := by
    rw [aux t ht]
    apply hb.normal.branch t (spill t ht)
    rw [hp.flatten.count_eq,List.flatten_cons,List.count_append]
    exact Nat.le_add_left_of_le hc
  have used (t) (ht : t ∈ m.X) : t ∈ m.L := by
    apply List.count_pos_iff.mp
    change 0 < m.d t
    rcases List.mem_cons.mp ht with rfl | ht
    · have : 2 ≤ n.d t := hb.normal.paid _ hw
      omega
    obtain ⟨ne',ht⟩ := (List.Nodup.mem_erase_iff hr.lin.inputs).mp ht
    by_cases et : t = q
    · rw [et]; omega
    rw [old t ht et ne']
    exact List.count_pos_iff.mpr (hb.used _ ht)
  have bm : Basic m := ⟨⟨fun _ hu => hb.normal.distinct _ (sub hu),run.wide,
    fun t ht => show 2 ≤ m.d t from (aux t ht).symm ▸ hb.normal.paid t (spill t ht),wide⟩,
    used,hb.live⟩
  refine ⟨m,w,run,bm,hw,rfl,rfl,rfl,rfl,su,?_,partner,old,?_,?_,sub,?_,⟨r,hmem,he.symm⟩,cnt,fun _ e => spill _ e⟩
  · have g1 := hr.gates
    have g2 : m.gates + 2 * S.length = S.flatten.length + n.G.length := run.gates
    rw [hp.length_eq,hp.flatten.length_eq,List.length_cons,List.flatten_cons,List.length_append,len] at g1
    have hlen : m.X.length = n.X.length := by
      have := List.length_pos_of_mem hi
      simp [m,List.length_erase_of_mem hi]
      omega
    rw [Net.price,Net.price,hlen]
    omega
  · intro hm' hrow
    have : 3 ≤ n.d w := hb.normal.branch w hw (by
      rw [hp.flatten.count_eq,List.flatten_cons,List.count_append,
        count_once (hb.normal.distinct _ hmem) wr]
      have : 0 < S.flatten.count w := List.count_pos_iff.mpr hrow
      omega)
    omega
  · rintro j hj hq' hi' ⟨l,hl,len',ql,jl⟩
    refine ⟨l,(List.mem_cons.mp (hp.mem_iff.mp hl)).resolve_left ?_,len',ql,jl⟩
    rintro rfl
    have := he.mem_iff.mpr jl
    simp [hq',hi',show j ≠ w from fun e => nw (e ▸ hj)] at this
  have hold := hr.holds r hmem
  have fixed : Fixed D (par n.v [w,q,i]) := by
    have eq : par n.v [w,q,i] = par n.v r := funext (fun x => par_perm he (n.v x))
    rwa [eq]
  change Fixed D (fun x => xor (n.v x w) (xor (n.v x q) (xor (n.v x i) false))) at fixed
  simp only [Bool.xor_false] at fixed
  exact fixed

#print axioms PairRow.expose

end KnuthNet
