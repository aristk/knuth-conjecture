import KnuthConjecture.Network.EightQuartet

set_option autoImplicit false

/-! # Both parts use three independent inputs -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {w z : Bits} {L U : List Nat}

def stays (w : Bits) (i : Nat) := !w i

structure Part (σ : State145) (a : Nat → Nat) (U L : List Nat) : Prop where
  len : U.length = 3
  eval : ∀ i j k, U.Perm [i,j,k] → ∀ x, σ.Dom x → scoreOn σ L x =
    2 * signZ (major (signBit σ x (a i)) (signBit σ x (a j)) (signBit σ x (a k)))

theorem prepare (h : Fourth σ n a) (sub : U.Sublist n.X) (nd : L.Nodup)
    (incl : U.map a ⊆ L) (never : Never σ L) (len : L.length = 4) :
    U.length ≤ 3 ∧ (U.length = 3 → Part σ a U L) := by
  have hn := (h.reads.nd h.opt h.varies).sublist (sub.map a)
  have free : FreeOn σ (U.map a) := by
    intro w
    obtain ⟨x,hx,e⟩ := h.basis w
    exact ⟨x,hx,fun _ m => e _ ((sub.map a).subset m)⟩
  have lt := never.short hn incl len free
  rw [List.length_map] at lt
  refine ⟨lt,fun size => ⟨size,?_⟩⟩
  obtain ⟨R,pm⟩ := split_subset nd hn incl
  have v := pm.length_eq
  rw [List.length_append,List.length_map] at v
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (by omega : R.length = 1)
  intro i j k hp
  have perm : (U.map a).Perm [a i,a j,a k] := hp.map a
  exact never.major ((pm.trans List.perm_append_comm).trans (perm.cons u))
    (fun w => by
      obtain ⟨x,hx,e⟩ := free w
      exact ⟨_,hx,fun _ m => e _ (perm.mem_iff.mpr m)⟩) (perm.nodup hn)

structure Bad (σ : State145) (n : Net) (a : Nat → Nat) (w : Bits)
    (L R : List Nat) : Prop extends Fourth σ n a where
  balanced : Balanced σ
  fail : ¬LA n
  dim : σ.Fp.length = 6
  labels : Labels n w
  result : w n.o = true
  perm : σ.Re.Perm (L ++ R)
  move : Part σ a (n.X.filter w) L
  stay : Part σ a (n.X.filter (stays w)) R

theorem reverse_output (h : Fourth σ n a) (fail : ¬LA n)
    (hz : Shift σ z) (ne : z ≠ fun _ => false)
    (lab : Labels n w) (inputs : ∀ i ∈ n.X, w i = z (a i)) :
    w n.o = true ∧ Exchange σ z := by
  have e (x) (hx : σ.Dom x) := lab.result h.fit.run hx (dom_translate hx hz)
    (fun i hi => (h.reads.delta hz hx i hi).trans (inputs i hi).symm)
  cases v : w n.o
  · have ans := period_all h.inst (by have := h.index; omega) hz ne
      (fun x hx => bxor_false145 ((e x hx).trans v))
    exact (fail ⟨w,lab,fun i hi => (inputs i hi).trans (ans.2 _ (h.reads i hi).1),v⟩).elim
  exact ⟨rfl,fun x hx => (e x hx).trans v⟩

theorem partition (h : Fourth σ n a) (hb : Balanced σ) (fail : ¬LA n) :
    ∃ w L R, Bad σ n a w L R := by
  obtain ⟨z,hz,ne,w,hw,input⟩ := h.symmetry
  obtain ⟨out,ex⟩ := reverse_output h fail hz ne hw input
  have ha : Anti σ := ⟨_,hz,ex⟩
  have lim := ha.limit h.inst
  have ge := h.big
  have index := h.index
  rw [phi11,h.inst.noAux] at lim ge
  have dim : σ.Fp.length = 6 := by omega
  let L := σ.Re.filter z
  let R := σ.Re.filter (stays z)
  have pm : σ.Re.Perm (L ++ R) := (List.filter_append_perm z _).symm
  obtain ⟨yes,no⟩ := split h.fit.inst hb ex pm (fun _ m => (List.mem_filter.mp m).2)
    (fun _ m => by simpa [stays] using (List.mem_filter.mp m).2)
  have nd : L.Nodup := h.inst.normal.Renodup.filter _
  have md : R.Nodup := h.inst.normal.Renodup.filter _
  have left := yes.four h.inst h.large ha nd hz (fun _ => List.mem_filter)
  obtain ⟨y,hy,flip⟩ := balanced_flip h.fit.inst hb
  have right := no.four h.inst h.large ha md (hz.add hy) (by
    intro i
    simp only [R,List.mem_filter,stays,xorDir]
    exact and_congr_right (fun m => by rw [flip _ m,Bool.xor_true]))
  have vl := pm.length_eq
  rw [List.length_append] at vl
  have eq (i) (mi : i ∈ n.X) : a i ∈ σ.Re :=
    h.toEquality.read_real (List.mem_map_of_mem mi)
  have move : (n.X.filter w).map a ⊆ L := by
    intro j hj
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hj
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨eq _ u,(input i u).symm.trans v⟩
  have stay : (n.X.filter (stays w)).map a ⊆ R := by
    intro j hj
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hj
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨eq _ u,by simpa only [stays,input i u] using v⟩
  obtain ⟨p,hp⟩ := prepare h List.filter_sublist nd move yes (by omega)
  obtain ⟨q,hq⟩ := prepare h List.filter_sublist md stay no (by omega)
  have num : (n.X.filter w ++ n.X.filter (stays w)).Perm n.X := List.filter_append_perm w _
  have := num.length_eq
  rw [List.length_append,h.dimensions.1] at this
  exact ⟨w,L,R,h,hb,fail,dim,hw,out,pm,hp (by omega),hq (by omega)⟩

end KnuthNet.Eight
